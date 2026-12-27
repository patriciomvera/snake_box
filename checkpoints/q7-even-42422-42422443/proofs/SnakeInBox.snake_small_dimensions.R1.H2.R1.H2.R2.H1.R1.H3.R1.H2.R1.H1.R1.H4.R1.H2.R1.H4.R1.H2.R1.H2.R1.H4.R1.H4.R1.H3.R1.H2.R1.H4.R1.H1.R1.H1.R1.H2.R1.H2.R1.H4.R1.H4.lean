import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s27798 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139937992756) (lf 57349) (lf 57349)) (node (lf 7315218445) (lf 9150548929844295155764) (lf 7315218445) (lf 7315218445)) (node (lf 134155184259220) (lf 891787498379329544) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980598971) (lf 990899677409542212) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268778631) (lf 810731499300438040) (lf 10268778631) (lf 10268778631)) (node (lf 11584834533905444192282) (lf 9298140911126400680014) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827035) (lf 909804095912099852) (lf 1827035) (lf 1827035)) (lf 3391773)) (node (node (lf 10268876947) (lf 963856087935942684) (lf 10268876947) (lf 10268876947)) (node (lf 48933166964805) (lf 1004413778718703654) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 801732000385220646) (lf 66528037642281) (lf 66528037642281)) (lf 3162451)) (node (node (lf 10478164982626875818004) (lf 918844280247222312) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 44535388872717) (lf 122609640030288) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 882803390747803698) (lf 2007157) (lf 2007157)) (lf 3408255))) (node (node (node (lf 1597575) (lf 963880282359513160) (lf 1597575) (lf 1597575)) (node (lf 6863008549520194945170) (lf 9150566945342316298294) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553853078) (lf 666609716570521612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599029) (lf 115455969345616) (lf 16980599029) (lf 16980599029))) (node (node (lf 13624369291) (lf 9297969744653746339864) (lf 13624369291) (lf 13624369291)) (node (lf 1482909) (lf 122609640030271) (lf 1482909) (lf 1482909)) (node (lf 1892581) (lf 9002758786880050085908) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 10268893331) (lf 8043681221830785957916) (lf 10268893331) (lf 10268893331)) (node (lf 48933703852041) (lf 1044957720505810986) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742763) (lf 91265371340838) (lf 7315742763) (lf 7315742763)) (lf 3318163)) (node (node (lf 221199) (lf 1135020364117164072) (lf 221199) (lf 221199)) (node (lf 990904631520952460) (lf 1044957723861254236) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712114357) (lf 1098976173398786098) (lf 16712114357) (lf 16712114357)) (lf 927848735823216664))) (node (node (node (lf 565253) (lf 117660831318102) (lf 565253) (lf 565253)) (node (lf 12148170901) (lf 8043708267617806041160) (lf 12148170901) (lf 12148170901)) (node (lf 12765561280206010400794) (lf 765688908372852748) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 137455464202462)) (node (node (lf 1171595) (lf 7896107267041817853976) (lf 1171595) (lf 1171595)) (node (lf 1728707) (lf 1004396184787566604) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 81369229623316) (lf 7315726437) (lf 7315726437)) (lf 3178809)) (node (node (lf 48932092846101) (lf 9150566931048665137180) (lf 48932092846101) (lf 48932092846101)) (node (lf 50033081294923) (lf 122609103093816) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 1044928579018096682) (lf 7584211023) (lf 7584211023)) (lf 3309929)) (node (node (lf 434217) (lf 1116994970222805038) (lf 434217) (lf 434217)) (node (lf 5436465229) (lf 666607515399782408) (lf 5436465229) (lf 5436465229)) (node (lf 16577781943) (lf 127550328799288) (lf 16577781943) (lf 16577781943)) (lf 1116999920441557020))) (node (node (node (lf 11208302727) (lf 8043483061248158040088) (lf 11208302727) (lf 11208302727)) (node (lf 135252212596886) (lf 9150512914241415659596) (lf 135252212596886) (lf 135252212596886)) (node (lf 8389369947) (lf 990868890009927692) (lf 8389369947) (lf 8389369947)) (lf 3211529)) (node (node (lf 14161191059) (lf 8043744270026546003992) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821735768226848834) (lf 122605479067668) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274535) (lf 990873288056700948) (lf 7047274535) (lf 7047274535)) (lf 3162439)) (node (node (lf 3959660571) (lf 981883680853491752) (lf 3959660571) (lf 3959660571)) (node (lf 8634004080183119200394) (lf 1099000917779185732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 1098971775352111146) (lf 7852679219) (lf 7852679219)) (lf 3252619)) (node (node (lf 57728185999399) (lf 8043681235024925491252) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309215443) (lf 801715504221143048) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445145505848) (lf 8560181070686570725444) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 136352529055784)))) (node (node (node (node (lf 90119) (lf 1116991674574110772) (lf 90119) (lf 90119)) (node (lf 11142328850567594852366) (lf 1116991671688364084) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 1044909887320686600) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 909835983628353606) (lf 16846250171) (lf 16846250171))) (node (node (lf 13490135177) (lf 963853888912736280) (lf 13490135177) (lf 13490135177)) (node (lf 12550824107) (lf 981902374027870294) (lf 12550824107) (lf 12550824107)) (node (lf 8657805401) (lf 945832893065330700) (lf 8657805401) (lf 8657805401)) (lf 3522845)) (node (node (lf 10537345173) (lf 1134992876326158364) (lf 10537345173) (lf 10537345173)) (node (lf 57729796874311) (lf 1004423674323501094) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 91264834273318) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293523)) (node (node (lf 86322065875085) (lf 109958679560232) (lf 86322065875085) (lf 86322065875085)) (node (lf 59929625468997) (lf 14966161488) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724918087124272316468) (lf 9002902918560800620594) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 878287699444989976))) (node (node (node (lf 1335443) (lf 1117002671837872200) (lf 1335443) (lf 1335443)) (node (lf 8929061901273685835922) (lf 8043699252721969889338) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401625) (lf 747674507715854348) (lf 5973401625) (lf 5973401625)) (node (lf 1056887) (lf 120953527566416) (lf 1056887) (lf 1056887))) (node (node (lf 5167620109) (lf 7600878297068635340824) (lf 5167620109) (lf 5167620109)) (node (lf 138550948823196) (lf 1004400582565707784) (lf 138550948823196) (lf 138550948823196)) (node (lf 1876131) (lf 765693306419363860) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 12282159251) (lf 7600977378459460927516) (lf 12282159251) (lf 12282159251)) (node (lf 99135754527527676485861384) (lf 1004410480989077554) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846250187) (lf 91266713583654) (lf 16846250187) (lf 16846250187)) (lf 3473761)) (node (node (lf 1269903) (lf 1135024762163740712) (lf 1269903) (lf 1269903)) (node (lf 61028331806795) (lf 1099005867393450088) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298276040563618513076) (lf 107758045659192) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1116982327987077144))) (node (node (node (lf 10000375941) (lf 1117012567442522202) (lf 10000375941) (lf 10000375941)) (node (lf 134152566751380) (lf 8043744296414825070664) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003542139091) (lf 7231925394598193938444) (lf 138003542139091) (lf 138003542139091)) (lf 8658034801)) (node (node (lf 13892706439) (lf 9298059816646293913624) (lf 13892706439) (lf 13892706439)) (node (lf 97926681079912863791333380) (lf 1004411577950584844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 81371108671508) (lf 7852630117) (lf 7852630117)) (lf 3440955)) (node (node (lf 84628054144109948558278664) (lf 98959536537640) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 99740291233316286277107722) (lf 122610311200824) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 882798991359115306) (lf 16040911055) (lf 16040911055)) (lf 3375473)) (node (node (lf 30239724216359) (lf 136347495825454) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843418185) (lf 9002677715489687502856) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528440393833) (lf 115455969345592) (lf 66528440393833) (lf 66528440393833)) (lf 100066497314856))) (node (node (node (lf 11208417415) (lf 83565971046424) (lf 11208417415) (lf 11208417415)) (node (lf 31339772813337) (lf 9150548943038434689100) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241755165) (lf 7305793435686459179020) (lf 6241755165) (lf 6241755165)) (lf 3244301)) (node (node (lf 14161240211) (lf 981868289167409176) (lf 14161240211) (lf 14161240211)) (node (lf 118211393167559) (lf 122605479264276) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 8560280123490093989908) (lf 16577798375) (lf 16577798375)) (lf 3293511)) (node (node (lf 10537361547) (lf 837769590141796392) (lf 10537361547) (lf 10537361547)) (node (lf 44535388921925) (lf 122608834773062) (lf 44535388921925) (lf 44535388921925)) (node (lf 8255332403) (lf 891810587452309554) (lf 8255332403) (lf 8255332403)) (lf 3473785)) (node (node (lf 7046766601) (lf 7600977391653600460852) (lf 7046766601) (lf 7046766601)) (node (lf 14832787653) (lf 882780298319167496) (lf 14832787653) (lf 14832787653)) (node (lf 136905708437736) (lf 909834882774548548) (lf 136905708437736) (lf 136905708437736)) (lf 100066497314862)))) (node (node (node (node (lf 1106053) (lf 963877534855512118) (lf 1106053) (lf 1106053)) (node (lf 30240126951443) (lf 7527172402059630149686) (lf 30240126951443) (lf 30240126951443)) (node (lf 65426915254343) (lf 1044909887589253128) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926889558125) (lf 945864780647383110) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2885804043) (lf 6862999526919656341528) (lf 2885804043) (lf 2885804043)) (node (lf 16845856939) (lf 9298276023513268551766) (lf 16845856939) (lf 16845856939)) (node (lf 1585337443753263136) (lf 76973062357004) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3490079)) (node (node (lf 12147990677) (lf 7896017197248293535772) (lf 12147990677) (lf 12147990677)) (node (lf 57729259986953) (lf 1004400584847409194) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117020816129425608) (lf 1044926379994841126) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490135)) (node (node (lf 14832345237) (lf 963882476215304232) (lf 14832345237) (lf 14832345237)) (node (lf 121509793849541) (lf 1044957723190165586) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712114419) (lf 9002956961756329164850) (lf 16712114419) (lf 16712114419)) (lf 810737553325326360))) (node (node (node (lf 1409359877) (lf 112161125695564) (lf 1409359877) (lf 1409359877)) (node (lf 3557187605) (lf 1116994970223247418) (lf 3557187605) (lf 3557187605)) (node (lf 8120901705) (lf 8560036924712169029644) (lf 8120901705) (lf 8120901705)) (node (lf 974959) (lf 990907372917162066) (lf 974959) (lf 974959))) (node (node (lf 13758472325) (lf 9297978751853001097240) (lf 13758472325) (lf 13758472325)) (node (lf 1597507) (lf 122604673957896) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 7231925398996240449556) (lf 1892515) (lf 1892515)) (lf 3162419)) (node (node (lf 14429905047) (lf 9150503880653881835548) (lf 14429905047) (lf 14429905047)) (node (lf 128106595131529) (lf 1004418177570586674) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 801734195918815274) (lf 68727060930667) (lf 68727060930667)) (lf 3162467)) (node (node (lf 1826959) (lf 136347495825448) (lf 1826959) (lf 1826959)) (node (lf 61028197556239) (lf 6272523563778688778248) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986667575) (lf 108857020432440) (lf 7986667575) (lf 7986667575)) (lf 89620666974236))) (node (node (node (lf 2617319431) (lf 702645107438092312) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407855654) (lf 9150566955237920948296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407790235) (lf 801717705391882252) (lf 138003407790235) (lf 138003407790235)) (lf 3187075)) (node (node (lf 9530605704) (lf 918817894384107544) (lf 9530605704) (lf 9530605704)) (node (lf 13490495621) (lf 122604942458892) (lf 13490495621) (lf 13490495621)) (node (lf 958565) (lf 9002893894868871446548) (lf 958565) (lf 958565)) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 136347495284776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 129207314784459) (lf 1004411581708681284) (lf 129207314784459) (lf 129207314784459)) (node (lf 111225898279995991999184976) (lf 93464394596394) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3482023)) (node (node (lf 126456052375714) (lf 819754095744565300) (lf 126456052375714) (lf 126456052375714)) (node (lf 1728595) (lf 747672310840082440) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 134148203937848) (lf 66528306077753) (lf 66528306077753)) (lf 112161125400616))) (node (node (node (lf 40133852209159) (lf 900803493189976088) (lf 40133852209159) (lf 40133852209159)) (node (lf 66524279136281) (lf 9298140910026889052236) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 882782498684698636) (lf 16980353243) (lf 16980353243)) (lf 3277077)) (node (node (lf 29139004465171) (lf 1134990677303492632) (lf 29139004465171) (lf 29139004465171)) (node (lf 118210990497927) (lf 1044957719029415956) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1098959680724369428) (lf 16040911015) (lf 16040911015)) (lf 3195211)) (node (node (lf 12550627467) (lf 100063074762792) (lf 12550627467) (lf 12550627467)) (node (lf 51132458688581) (lf 1099000917913403462) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662547) (lf 97862440910898) (lf 16443662547) (lf 16443662547)) (lf 3375485)) (node (node (lf 129205167022219) (lf 9150503893848021368884) (lf 129205167022219) (lf 129205167022219)) (node (lf 14161584277) (lf 1044909887320424456) (lf 14161584277) (lf 14161584277)) (node (lf 2056315) (lf 1044942872669454404) (lf 2056315) (lf 2056315)) (lf 113260637044782)))) (node (node (node (node (lf 1597573) (lf 963877535123947578) (lf 1597573) (lf 1597573)) (node (lf 102816619602099) (lf 900819988549009462) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164759) (lf 666609714423037964) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025499227619420) (lf 111057922818122) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 11476770955) (lf 7896017195049270280216) (lf 11476770955) (lf 11476770955)) (node (lf 1532061) (lf 122604673818632) (lf 1532061) (lf 1532061)) (node (lf 876647) (lf 76973062422540) (lf 876647) (lf 876647)) (lf 3260709)) (node (node (lf 3691192343) (lf 9150422815860589019164) (lf 3691192343) (lf 3691192343)) (node (lf 57730333745221) (lf 122606955659306) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080093896) (lf 882796792335859750) (lf 136355080093896) (lf 136355080093896)) (lf 3440987)) (node (node (lf 270359) (lf 1135019264605519912) (lf 270359) (lf 270359)) (node (lf 120960038027460) (lf 127550328864831) (lf 120960038027460) (lf 120960038027460)) (node (lf 16980582645) (lf 1098976173398622258) (lf 16980582645) (lf 16980582645)) (lf 900809545872900120))) (node (node (node (lf 106501) (lf 963883583041880142) (lf 106501) (lf 106501)) (node (lf 7852204085) (lf 918844282663174216) (lf 7852204085) (lf 7852204085)) (node (lf 51133398278219) (lf 7305676342096147333132) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 1099005860212703320) (lf 2056415) (lf 2056415))) (node (node (lf 1171471) (lf 9150422813661565763608) (lf 1171471) (lf 1171471)) (node (lf 680003) (lf 1044957718224109576) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 801722103438393364) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 48932092846103) (lf 8043744272225569259548) (lf 48932092846103) (lf 48932092846103)) (node (lf 1044945627757707400) (lf 122607492759602) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194637) (lf 891806189405798442) (lf 7584194637) (lf 7584194637)) (lf 3342691)) (node (node (lf 270361) (lf 918833285130780718) (lf 270361) (lf 270361)) (node (lf 999912930287337614) (lf 630578719991365640) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130743) (lf 111056043720760) (lf 16712130743) (lf 16712130743)) (lf 878300893853155356))) (node (node (node (lf 4764917767) (lf 6862891440528599253016) (lf 4764917767) (lf 4764917767)) (node (lf 135801968418967) (lf 9298276015816687157320) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029609626) (lf 909804095509299212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293443)) (node (node (lf 5570453523) (lf 8043708241229526974488) (lf 5570453523) (lf 5570453523)) (node (lf 1630279) (lf 1099000914021089292) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 81369766690836) (lf 16443547845) (lf 16443547845)) (lf 3227973)) (node (node (lf 10268885140) (lf 900818886352863272) (lf 10268885140) (lf 10268885140)) (node (lf 129206509461643) (lf 122608700555332) (lf 129206509461643) (lf 129206509461643)) (node (lf 13577380161132323209296) (lf 945849387484594218) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3195253)) (node (node (lf 3825541159) (lf 9150422829054728552500) (lf 3825541159) (lf 3825541159)) (node (lf 12470404365078690807826) (lf 765686707202113544) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445950943320) (lf 134148204101688) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 119857706909736))) (node (node (node (lf 9740205152082650513412) (lf 981868287690604568) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524279021593) (lf 963883577471844430) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353229) (lf 7453376395475658784780) (lf 16980353229) (lf 16980353229)) (lf 3408153)) (node (node (lf 10182836929063844724740) (lf 819740897712603164) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8486466154191170060422) (lf 1004400584578973734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 765703202024013862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457359)) (node (node (lf 1286173) (lf 963872580610506792) (lf 1286173) (lf 1286173)) (node (lf 51132458688525) (lf 1004423676739420234) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 7305793456577180106802) (lf 16846315731) (lf 16846315731)) (lf 3506557)) (node (node (lf 1053944578863022218) (lf 9150512901047276126260) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482261) (lf 882780299124572168) (lf 16443482261) (lf 16443482261)) (node (lf 8255135803) (lf 990899676335767620) (lf 8255135803) (lf 8255135803)) (lf 10939662382))))) (node (node (node (node (node (lf 90117) (lf 918841538447507508) (lf 90117) (lf 90117)) (node (lf 892941) (lf 9298122882434240004148) (lf 892941) (lf 892941)) (node (lf 134154513055892) (lf 891787498916200456) (lf 134154513055892) (lf 134154513055892)) (node (lf 16846315739) (lf 9003002007648207601732) (lf 16846315739) (lf 16846315739))) (node (node (lf 13490004103) (lf 819738698689396760) (lf 13490004103) (lf 13490004103)) (node (lf 11585104751532957909034) (lf 1117005965339525198) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827031) (lf 7748542315054057996300) (lf 1827031) (lf 1827031)) (lf 3440925)) (node (node (lf 10537312403) (lf 981870486713860124) (lf 10537312403) (lf 10537312403)) (node (lf 57729259987013) (lf 122606687223846) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 9002812839971183280166) (lf 62129453998121) (lf 62129453998121)) (lf 3195219)) (node (node (lf 10478164982626875817996) (lf 927851479636181032) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 59929625501773) (lf 14965997648) (lf 59929625501773) (lf 59929625501773)) (node (lf 68727597867061) (lf 9002893911361545863218) (lf 68727597867061) (lf 68727597867061)) (lf 3441023))) (node (node (node (lf 1204363) (lf 963880284506996808) (lf 1204363) (lf 1204363)) (node (lf 8929061901273753084066) (lf 1116992771199991862) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 9002677717688710758412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599005) (lf 127550328864848) (lf 16980599005) (lf 16980599005))) (node (node (lf 13624500363) (lf 6863008534118911098904) (lf 13624500363) (lf 13624500363)) (node (lf 2072757) (lf 127558314950719) (lf 2072757) (lf 2072757)) (node (lf 1925349) (lf 765693304271880212) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 10268893319) (lf 900805694897848348) (lf 10268893319) (lf 10268893319)) (node (lf 57729796874249) (lf 122606955888682) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181262891) (lf 1044926379995037734) (lf 7181262891) (lf 7181262891)) (lf 3375457)) (node (node (lf 516111) (lf 981902372551442472) (lf 516111) (lf 516111)) (node (lf 120960037978252) (lf 122610311331932) (lf 120960037978252) (lf 120960037978252)) (node (lf 16980549861) (lf 891820483057057848) (lf 16980549861) (lf 16980549861)) (lf 963859940656201752))) (node (node (node (lf 9463472261) (lf 1117010366271782998) (lf 9463472261) (lf 9463472261)) (node (lf 16443154611) (lf 927851481917931592) (lf 16443154611) (lf 16443154611)) (node (lf 12765696388745191374874) (lf 8117333081340843999244) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 8658067577)) (node (node (lf 1171591) (lf 8043681219631762702360) (lf 1171591) (lf 1171591)) (node (lf 1613893) (lf 1004400582834143244) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 81369766494228) (lf 7852597349) (lf 7852597349)) (lf 3277113)) (node (node (lf 31338296188937) (lf 1116978477548830748) (lf 31338296188937) (lf 31338296188937)) (node (lf 58829979639883) (lf 14965932088) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 93465736577066) (lf 7584210991) (lf 7584210991)) (lf 3342697)) (node (node (lf 827445) (lf 1117004865827602478) (lf 827445) (lf 827445)) (node (lf 5436465225) (lf 666607517010395144) (lf 5436465225) (lf 5436465225)) (node (lf 16577650871) (lf 7248412728) (lf 16577650871) (lf 16577650871)) (lf 1135014318951071772))) (node (node (node (lf 13355786375) (lf 702645112269930520) (lf 13355786375) (lf 13355786375)) (node (lf 135252212498582) (lf 9298086866831360507980) (lf 135252212498582) (lf 135252212498582)) (node (lf 6241869853) (lf 1044912086343680012) (lf 6241869853) (lf 6241869853)) (lf 3260681)) (node (node (lf 12013723795) (lf 963853890657894424) (lf 12013723795) (lf 12013723795)) (node (lf 98530627489893313900199942) (lf 1004410478975811604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798631) (lf 1044916484390453268) (lf 7986798631) (lf 7986798631)) (lf 3211591)) (node (node (lf 6107144219) (lf 98963563118632) (lf 6107144219) (lf 6107144219)) (node (lf 8634058123378647646346) (lf 1004413780866187334) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896979) (lf 990885383758381098) (lf 7986896979) (lf 7986896979)) (lf 3375481)) (node (node (lf 57727112241161) (lf 900818889037381684) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430134419) (lf 7305712368694143107080) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955257345633878072) (lf 891820485607211076) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 138549404860456)))) (node (node (node (node (lf 155655) (lf 1116999922052169780) (lf 155655) (lf 155655)) (node (lf 11142328850567594819598) (lf 1135006070466281524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 74774039166984) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 108857557385286) (lf 16846119099) (lf 16846119099))) (node (node (lf 900803497552822404) (lf 83570400280600) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550824091) (lf 9150566962934502342742) (lf 12550824091) (lf 12550824091)) (node (lf 6241853473) (lf 76971720179724) (lf 6241853473) (lf 6241853473)) (lf 3359007)) (node (node (lf 10268876933) (lf 918820090991198236) (lf 10268876933) (lf 10268876933)) (node (lf 44535120453641) (lf 1044957720237375526) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751456828358694338600) (lf 945847186716295206) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342675)) (node (node (lf 10537361557) (lf 1117002666804314152) (lf 10537361557) (lf 10537361557)) (node (lf 51132458639373) (lf 134155384815696) (lf 51132458639373) (lf 51132458639373)) (node (lf 13724936101522781798452) (lf 1044932977064804402) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 89620398538776))) (node (node (node (lf 1597587) (lf 927853686511222860) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 9150503897146556252218) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 7305658327697637818380) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056879) (lf 127550597431376) (lf 1056879) (lf 1056879))) (node (node (lf 9887797112474035109892) (lf 7896026202248525037592) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 516155) (lf 122604673761288) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 765693307761541140) (lf 1925351) (lf 1925351)) (lf 3408175)) (node (node (lf 14429642899) (lf 7896125283639350624284) (lf 14429642899) (lf 14429642899)) (node (lf 128106595147973) (lf 1004411580500721714) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 8560280133385698639910) (lf 16846250155) (lf 16846250155)) (lf 3490145)) (node (node (lf 1826971) (lf 119854284357672) (lf 1826971) (lf 1826971)) (node (lf 61028331806791) (lf 134155384815724) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 990899676335603768) (lf 2023543) (lf 2023543)) (lf 1116999920173121560))) (node (node (node (lf 13221601413) (lf 1135026965952036954) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 963880278936961096) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 7305712370893166362636) (lf 138003542139083) (lf 138003542139083)) (lf 1056889)) (node (node (lf 1171597) (lf 7600977376260437671960) (lf 1171597) (lf 1171597)) (node (lf 11953940559313576148996) (lf 1004413776973873164) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 1098959680723943444) (lf 7315693637) (lf 7315693637)) (lf 3473723)) (node (node (lf 84628054252200188107210772) (lf 100059182383144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 120410416455883) (lf 127558314950712) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407344877774) (lf 882798992701292586) (lf 131407344877774) (lf 131407344877774)) (lf 3408241)) (node (node (lf 56628540153895) (lf 1135043453861691438) (lf 56628540153895) (lf 56628540153895)) (node (lf 7583965261) (lf 6272640657369000624136) (lf 7583965261) (lf 7583965261)) (node (lf 66528440295513) (lf 120952453791800) (lf 66528440295513) (lf 66528440295513)) (lf 109962102112296))) (node (node (node (lf 13355901063) (lf 810731499300388888) (lf 13355901063) (lf 13355901063)) (node (lf 66524279136309) (lf 9298122895628379537484) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369885) (lf 7453367388276404027404) (lf 8389369885) (lf 8389369885)) (lf 3326221)) (node (node (lf 14161436819) (lf 9150566928849641881624) (lf 14161436819) (lf 14161436819)) (node (lf 127007486189767) (lf 1004418175557320724) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 9003001981259928535060) (lf 15638257863) (lf 15638257863)) (lf 3342663)) (node (node (lf 14698127515) (lf 900819985864507432) (lf 14698127515) (lf 14698127515)) (node (lf 51132727140427) (lf 1004423676470984774) (lf 51132727140427) (lf 51132727140427)) (node (lf 7718199347) (lf 909824986230226994) (lf 7718199347) (lf 7718199347)) (lf 3506553)) (node (node (lf 57728185999369) (lf 7896125296833490157620) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443482323) (lf 74772159856648) (lf 16443482323) (lf 16443482323)) (node (lf 16712122612) (lf 909834884116725828) (lf 16712122612) (lf 16712122612)) (lf 102265520603182)))) (node (node (node (node (lf 1138821) (lf 1116999922186387510) (lf 1138821) (lf 1138821)) (node (lf 63225610018867) (lf 7600959378354602573878) (lf 63225610018867) (lf 63225610018867)) (node (lf 48934106488855) (lf 1098953083654602760) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329366109) (lf 1044943972181147718) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5033517067) (lf 7379508360984463310872) (lf 5033517067) (lf 5033517067)) (node (lf 16845856923) (lf 1135026961187209306) (lf 16845856923) (lf 16845856923)) (node (lf 1585337443484827680) (lf 1098955282677628940) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3522847)) (node (node (lf 12147925125) (lf 8043591149838238384156) (lf 12147925125) (lf 12147925125)) (node (lf 48933703852101) (lf 122606955462698) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080093924) (lf 91266713321510) (lf 136355080093924) (lf 136355080093924)) (lf 3277145)) (node (node (lf 14832345229) (lf 981896874993221672) (lf 14832345229) (lf 14832345229)) (node (lf 112713566560397) (lf 122609640243282) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905641320629) (lf 990889780731117618) (lf 136905641320629) (lf 136905641320629)) (lf 878300893584719896))) (node (node (node (lf 73733) (lf 112163273179212) (lf 73733) (lf 73733)) (node (lf 7852171315) (lf 9298276008120105762874) (lf 7852171315) (lf 7852171315)) (node (lf 5973286937) (lf 747674511205515276) (lf 5973286937) (lf 5973286937)) (node (lf 14093889000144529899582) (lf 115455969394770) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 13758603405) (lf 7379535382582227583000) (lf 13758603405) (lf 13758603405)) (node (lf 565315) (lf 1004418174752014344) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 7305712375291212873748) (lf 1990891) (lf 1990891)) (lf 3375413)) (node (node (lf 7896026202252887867526) (lf 9298077833243826683932) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127556839325892) (lf 122607492595762) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584194667) (lf 801734197529428010) (lf 7584194667) (lf 7584194667)) (lf 3195235)) (node (node (lf 122056126677134) (lf 138546787516456) (lf 122056126677134) (lf 122056126677134)) (node (lf 12322920481182758551566) (lf 630578718380752904) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712130803) (lf 108857557303352) (lf 16712130803) (lf 16712130803)) (lf 107212853018652))) (node (node (node (lf 4764803079) (lf 702645107840745496) (lf 4764803079) (lf 4764803079)) (node (lf 93696104730989123407855638) (lf 9298140907827865796680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 9002812825677532119052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3219847)) (node (node (lf 1204243) (lf 9150503878454858579992) (lf 1204243) (lf 1204243)) (node (lf 15369609413) (lf 1004423672578670604) (lf 15369609413) (lf 15369609413)) (node (lf 827461) (lf 9002902902068126203924) (lf 827461) (lf 827461)) (lf 3547567)) (node (node (lf 84122774184073) (lf 138546786975784) (lf 84122774184073) (lf 84122774184073)) (node (lf 120410282221707) (lf 1004413780731969604) (lf 120410282221707) (lf 120410282221707)) (node (lf 13577380161132323242088) (lf 1044928579018293290) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506545)) (node (node (lf 126455045701766) (lf 9150404814656219037748) (lf 126455045701766) (lf 126455045701766)) (node (lf 63228026216531) (lf 8117315064743311228936) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528305946681) (lf 1044956066809086008) (lf 66528305946681) (lf 66528305946681)) (lf 113260637044776))) (node (node (node (lf 22541666164741) (lf 918817891967893528) (lf 22541666164741) (lf 22541666164741)) (node (lf 31339638497305) (lf 1117004865827897420) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832853149) (lf 8117450174931155845132) (lf 14832853149) (lf 14832853149)) (lf 3293461)) (node (node (lf 29139004497941) (lf 9298275989428408090648) (lf 29139004497941) (lf 29139004497941)) (node (lf 8486466157489772093634) (lf 122605479493652) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 6567806593440074252326) (lf 16577781959) (lf 16577781959)) (lf 3244363)) (node (node (lf 14698111115) (lf 1116992771199516712) (lf 14698111115) (lf 14698111115)) (node (lf 59928551710789) (lf 122609103142986) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 990889780730855474) (lf 16443662515) (lf 16443662515)) (lf 3391869)) (node (node (lf 102266058326154) (lf 9298077846437966217268) (lf 102266058326154) (lf 102266058326154)) (node (lf 16443400341) (lf 74774038904840) (lf 16443400341) (lf 16443400341)) (node (lf 8389615707) (lf 107759387934788) (lf 8389615707) (lf 8389615707)) (lf 117658683621422)))) (node (node (node (node (lf 1138823) (lf 1116994973108994106) (lf 1138823) (lf 1138823)) (node (lf 100617462112403) (lf 9150485880549023481910) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568553951430) (lf 7305577262904345001996) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227553884) (lf 945866979670638666) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13624254603) (lf 8043591147639215128600) (lf 13624254603) (lf 13624254603)) (node (lf 2072763) (lf 122606687084582) (lf 2072763) (lf 2072763)) (node (lf 942183) (lf 990868891083964428) (lf 942183) (lf 942183)) (lf 3309861)) (node (node (lf 5838675991) (lf 7527172387765978988572) (lf 5838675991) (lf 5838675991)) (node (lf 48933166948361) (lf 1004418177033715754) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355080077512) (lf 8560172046994641551398) (lf 136355080077512) (lf 136355080077512)) (lf 3473755)) (node (node (lf 270351) (lf 963883575726948392) (lf 270351) (lf 270351)) (node (lf 990904631520952460) (lf 127558314950744) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104933028021) (lf 8560280139982768406578) (lf 139104933028021) (lf 139104933028021)) (lf 900827138058944536))) (node (node (node (lf 4630618117) (lf 1117005970372755534) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864341) (lf 9150503904843137646664) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626206978131) (lf 7453250294686092181516) (lf 67626206978131) (lf 67626206978131)) (node (lf 2023663) (lf 134148204101720) (lf 2023663) (lf 2023663))) (node (node (lf 5301723147) (lf 9297996766251510611992) (lf 5301723147) (lf 5301723147)) (node (lf 1614019) (lf 1099000913752653832) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 8560090972305744085012) (lf 1990819) (lf 1990819)) (lf 3473719)) (node (node (lf 48930482233365) (lf 9150548916650155622428) (lf 48930482233365) (lf 48930482233365)) (node (lf 127556839325832) (lf 1099000916571226162) (lf 127556839325832) (lf 127556839325832)) (node (lf 8389501005) (lf 93463857528874) (lf 8389501005) (lf 8389501005)) (lf 3178857)) (node (node (lf 1368227) (lf 963869282075574318) (lf 1368227) (lf 1368227)) (node (lf 1071978770998050958) (lf 630578720528236552) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880279) (lf 111057922768952) (lf 16577880279) (lf 16577880279)) (lf 878301993364799516))) (node (node (node (lf 4765048839) (lf 7379400274593406222360) (lf 4765048839) (lf 4765048839)) (node (lf 135801968320663) (lf 7896134317226884448332) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 76971183112204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326211)) (node (node (lf 10134659219) (lf 927825093638864920) (lf 10134659219) (lf 10134659219)) (node (lf 47834058006599) (lf 1004393986301149204) (lf 47834058006599) (lf 47834058006599)) (node (lf 134155989721284) (lf 1044916484390387732) (lf 134155989721284) (lf 134155989721284)) (lf 3260741)) (node (node (lf 10268885128) (lf 918833285130780712) (lf 10268885128) (lf 10268885128)) (node (lf 129207314768011) (lf 1004423676336767044) (lf 129207314768011) (lf 129207314768011)) (node (lf 13577380161132188991568) (lf 9002956957358282653738) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3277173)) (node (node (lf 2751782921) (lf 7527172400960118521908) (lf 2751782921) (lf 2751782921)) (node (lf 12470512451469747699730) (lf 765686708812726280) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950943288) (lf 7453376426261984362564) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 10939662376))) (node (node (node (lf 79791760605869319544422404) (lf 83570400231448) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11511308765289750364200) (lf 9150548944137946316878) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14832738461) (lf 891789697402585100) (lf 14832738461) (lf 14832738461)) (lf 3424537)) (node (node (lf 10182836931262867980292) (lf 837755296490520604) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8486466157489704943750) (lf 122606687027238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 765703203366191142) (lf 1908841) (lf 1908841)) (lf 3539279)) (node (node (lf 51129505521685) (lf 102262098051112) (lf 51129505521685) (lf 51129505521685)) (node (lf 59928551710733) (lf 1044957722653294666) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 882803388868755506) (lf 16846315699) (lf 16846315699)) (lf 3539325)) (node (node (lf 1053944578863022218) (lf 9298086853637220974644) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443285653) (lf 882780299661443080) (lf 16443285653) (lf 16443285653)) (node (lf 16980599027) (lf 1044942872669519940) (lf 16980599027) (lf 16980599027)) (lf 136350381572142))))) (node (node (node (node (node (lf 155653) (lf 963869287243235380) (lf 155653) (lf 155653)) (node (lf 164933992267788) (lf 981883682330198068) (lf 164933992267788) (lf 164933992267788)) (node (lf 1098999269451923604) (lf 74772696924168) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16846315707) (lf 1044942872938086468) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268778629) (lf 837753097467314200) (lf 10268778629) (lf 10268778629)) (node (lf 11585104751532957909018) (lf 1135020364117442638) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827023) (lf 909804096448970764) (lf 1827023) (lf 1827023)) (lf 3473693)) (node (node (lf 12147925139) (lf 85769423487004) (lf 12147925139) (lf 12147925139)) (node (lf 40136939708425) (lf 1004418176765280294) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 882796790993584166) (lf 66527500509225) (lf 66527500509225)) (lf 3227987)) (node (node (lf 10478164980977407000588) (lf 963880277192015912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 51132727140365) (lf 122610311200848) (lf 51132727140365) (lf 51132727140365)) (node (lf 13724936103172250681444) (lf 7453376416366379712562) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3506559))) (node (node (node (lf 1335435) (lf 981894683016511560) (lf 1335435) (lf 1335435)) (node (lf 8929043885775664726162) (lf 9298276005921082507318) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401673) (lf 6272640659568023879692) (lf 5973401673) (lf 5973401673)) (node (lf 16980549853) (lf 7248478288) (lf 16980549853) (lf 16980549853))) (node (node (lf 7453250302387237781643) (lf 7379517368183718068248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2072733) (lf 1004384089891045384) (lf 2072733) (lf 2072733)) (node (lf 1990885) (lf 7305676346494193844244) (lf 1990885) (lf 1990885)) (lf 3391789)) (node (node (lf 12282175639) (lf 9150485866255372320796) (lf 12282175639) (lf 12282175639)) (node (lf 57730333745161) (lf 1099000916034355242) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 945847188461338662) (lf 16040943819) (lf 16040943819)) (lf 3408225)) (node (node (lf 10551816850932691550222) (lf 117655261069352) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1695823) (lf 1099000919389798492) (lf 1695823) (lf 1695823)) (node (lf 16980549813) (lf 909834881834975288) (lf 16980549813) (lf 16980549813)) (lf 963877532842246168))) (node (node (node (lf 10000343173) (lf 1117010368419266646) (lf 10000343173) (lf 10000343173)) (node (lf 134702322573461) (lf 9150512912042392404040) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765696388745191309338) (lf 8560054939110678544396) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 8658067569)) (node (node (lf 1695887) (lf 900803495874592792) (lf 1695887) (lf 1695887)) (node (lf 11953940561512800755778) (lf 122604942196748) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258181) (lf 990873288056438804) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 48932092846089) (lf 1134992876326748188) (lf 48932092846089) (lf 48932092846089)) (node (lf 50033081278475) (lf 122609640030264) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 1098971775351849002) (lf 7449731119) (lf 7449731119)) (lf 3244397)) (node (node (lf 1315106070263562244) (lf 1117005965339246638) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 7583965263) (lf 8559955857719852957704) (lf 7583965263) (lf 7583965263)) (node (lf 9150697582724241866934) (lf 134148203872312) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 10939121704))) (node (node (node (lf 11208351879) (lf 9150287705672744402968) (lf 11208351879) (lf 11208351879)) (node (lf 1107986125593821334) (lf 8043744298613848326220) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725718605853) (lf 76973062160396) (lf 68725718605853) (lf 68725718605853)) (lf 3293449)) (node (node (lf 14161207443) (lf 9150548914451132366872) (lf 14161207443) (lf 14161207443)) (node (lf 98531217785703672605851654) (lf 1004411578487455764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 81371108933652) (lf 6912794663) (lf 6912794663)) (lf 3227975)) (node (node (lf 6107389979) (lf 1116991671687872552) (lf 6107389979) (lf 6107389979)) (node (lf 8634058124478159274122) (lf 122608834707526) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 1044928579286925354) (lf 7986896947) (lf 7986896947)) (lf 3424633)) (node (node (lf 3825541129) (lf 9150485879449511854132) (lf 3825541129) (lf 3825541129)) (node (lf 16309248211) (lf 801715506368626696) (lf 16309248211) (lf 16309248211)) (node (lf 136905775554793) (lf 909834882237677636) (lf 136905775554793) (lf 136905775554793)) (lf 138551552344104)))) (node (node (node (node (lf 155659) (lf 1135014320561684532) (lf 155659) (lf 155659)) (node (lf 1466419) (lf 9298276004821570879540) (lf 1466419) (lf 1466419)) (node (lf 65426915254355) (lf 1098953083654438920) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298289549712696230074) (lf 1044943972181082182) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1138699) (lf 1116976278525034520) (lf 1138699) (lf 1138699)) (node (lf 16845856947) (lf 9298140915524447191126) (lf 16845856947) (lf 16845856947)) (node (lf 1585337443753328720) (lf 990868890010124300) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3408159)) (node (node (lf 12147957909) (lf 1116978477548290076) (lf 12147957909) (lf 12147957909)) (node (lf 57730333745223) (lf 122606687453222) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835915977) (lf 91265371144230) (lf 136904835915977) (lf 136904835915977)) (lf 3359063)) (node (node (lf 121506572230797) (lf 1135017065582231592) (lf 121506572230797) (lf 121506572230797)) (node (lf 59928551661581) (lf 122609640079442) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936103172250566708) (lf 1098976173398556722) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 89620398587928))) (node (node (node (lf 7158066364012550996100) (lf 963882483530252364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825639475) (lf 9150512904345811009594) (lf 3825639475) (lf 3825639475)) (node (lf 48934106505241) (lf 747674509326467084) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007735) (lf 1099005860212703312) (lf 1007735) (lf 1007735))) (node (node (lf 10537246859) (lf 819738702581776408) (lf 10537246859) (lf 10537246859)) (node (lf 516151) (lf 1004410478170505224) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 9002776801278559600660) (lf 1990887) (lf 1990887)) (lf 3457327)) (node (node (lf 12282159239) (lf 8043699236229295472668) (lf 12282159239) (lf 12282159239)) (node (lf 110514274869385) (lf 1004413779524010034) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 9003001991155533185062) (lf 15772246187) (lf 15772246187)) (lf 3514795)) (node (node (lf 1237135) (lf 1117012562409111592) (lf 1237135) (lf 1237135)) (node (lf 61028197556295) (lf 5460866824533992112136) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147479) (lf 1044942872669356088) (lf 8121147479) (lf 8121147479)) (lf 1134990677303123992))) (node (node (node (lf 13221666949) (lf 138551552344176) (lf 13221666949) (lf 13221666949)) (node (lf 31339772796967) (lf 9150548940839411433544) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 801717704855011340) (lf 121510733373595) (lf 121510733373595)) (lf 1056881)) (node (node (lf 1171593) (lf 7896125281440327368728) (lf 1171593) (lf 1171593)) (node (lf 11953940561512599404548) (lf 122604942393356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 893029) (lf 882786896194338836) (lf 893029) (lf 893029)) (lf 3506491)) (node (node (lf 84628054252196339615170568) (lf 109955994992680) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 129206509478091) (lf 14966161464) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856946281) (lf 891806191956049962) (lf 62129856946281) (lf 62129856946281)) (lf 3441009)) (node (node (lf 10847144912192706764806) (lf 7379517383576880857140) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7583965257) (lf 747672308692598792) (lf 7583965257) (lf 7583965257)) (node (lf 66528440295481) (lf 127550328864824) (lf 66528440295481) (lf 66528440295481)) (lf 109955995164712))) (node (node (node (lf 13356032135) (lf 819738698689347608) (lf 13356032135) (lf 13356032135)) (node (lf 31339772715033) (lf 981896876469731404) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718491165) (lf 882782498147827724) (lf 68725718491165) (lf 68725718491165)) (lf 3195157)) (node (node (lf 7748434236364146507923) (lf 9298140881439586730008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 113812943986823) (lf 122605479329812) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 1044916484659019796) (lf 15638257831) (lf 15638257831)) (lf 3457353)) (node (node (lf 12550627475) (lf 963870381587218472) (lf 12550627475) (lf 12550627475)) (node (lf 59928820162635) (lf 1044957722384859206) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577896691) (lf 97861904039986) (lf 16577896691) (lf 16577896691)) (lf 3187075)) (node (node (lf 1400875) (lf 8043699249423435006004) (lf 1400875) (lf 1400875)) (node (lf 14832787605) (lf 74772696727560) (lf 14832787605) (lf 14832787605)) (node (lf 16712122600) (lf 107758045757508) (lf 16712122600) (lf 16712122600)) (lf 109962102112302)))) (node (node (node (node (lf 1204357) (lf 1135014320695902262) (lf 1204357) (lf 1204357)) (node (lf 11289920813158069854226) (lf 7896107283534492270646) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12618104419557713788950) (lf 6272559594774731063308) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 114852675792889672658419804) (lf 108858899628102) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 9597722763) (lf 7527082313574408159256) (lf 9597722763) (lf 9597722763)) (node (lf 1126002723126591642) (lf 9298276025712291807322) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843877) (lf 945832894810177548) (lf 843877) (lf 843877)) (lf 3178789)) (node (node (lf 6641530511650192507012) (lf 810733702350274588) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 57729796874309) (lf 1004410480452206634) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 1098969576328593446) (lf 128108541542600) (lf 128108541542600)) (lf 3359067)) (node (node (lf 990878240020267148) (lf 112157702848552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121509793849485) (lf 1099000918718709842) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980549875) (lf 1044932977064869938) (lf 16980549875) (lf 16980549875)) (lf 878301993096364056))) (node (node (node (lf 4630585349) (lf 1117004870861127756) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412501) (lf 7600977402648716738632) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901657) (lf 765688906225369100) (lf 8120901657) (lf 8120901657)) (node (lf 2056439) (lf 1044956066809086040) (lf 2056439) (lf 2056439))) (node (node (lf 112710479093893) (lf 7896044216647034552344) (lf 112710479093893) (lf 112710479093893)) (node (lf 581699) (lf 122604674023432) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 801722102901522452) (lf 1925315) (lf 1925315)) (lf 3424565)) (node (node (lf 1253401) (lf 927827292662120476) (lf 1253401) (lf 1253401)) (node (lf 110514207752328) (lf 1004423675128807474) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727060930637) (lf 801734198066298922) (lf 68727060930637) (lf 68727060930637)) (lf 3260771)) (node (node (lf 2214830105) (lf 1135043453861691432) (lf 2214830105) (lf 2214830105)) (node (lf 12322920481182758518798) (lf 7231754255613330292744) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16712130791) (lf 1044943972181000248) (lf 16712130791) (lf 16712130791)) (lf 89620667023388))) (node (node (node (lf 2617368583) (lf 6641530511643681980440) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407757334) (lf 1117002666804641864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 882782497342423052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260675)) (node (node (lf 3422724115) (lf 9298077831044803428376) (lf 3422724115) (lf 3422724115)) (node (lf 13758931077) (lf 1044957718492545036) (lf 13758931077) (lf 13758931077)) (node (lf 16443580645) (lf 909808495837659156) (lf 16443580645) (lf 16443580645)) (lf 3178821)) (node (node (lf 84122707067016) (lf 819754091852234792) (lf 84122707067016) (lf 84122707067016)) (node (lf 129206375243915) (lf 122608700489796) (lf 129206375243915) (lf 129206375243915)) (node (lf 13577312605488510992464) (lf 93465736773674) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539313)) (node (node (lf 1035927981061849222) (lf 9297978767246163886132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 50033618214931) (lf 8560036922513145774088) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926621024345) (lf 120953527566392) (lf 70926621024345) (lf 70926621024345)) (lf 117658683621416))) (node (node (node (lf 40134926082057) (lf 927825091356852248) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524279119913) (lf 1135019264605814860) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766861) (lf 882782500026875916) (lf 139103053766861) (lf 139103053766861)) (lf 3326229)) (node (node (lf 10182728842672787832836) (lf 85764994301980) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7896134315035445444742) (lf 1099000914557960212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 765703199876530214) (lf 16577781927) (lf 16577781927)) (lf 3359055)) (node (node (lf 14698373275) (lf 1135007169977434152) (lf 14698373275) (lf 14698373275)) (node (lf 42336231399437) (lf 1004418179181199434) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 97863783088178) (lf 16577880275) (lf 16577880275)) (lf 3416479)) (node (node (lf 128655344099490) (lf 7896134304032744914996) (lf 128655344099490) (lf 128655344099490)) (node (lf 16443482309) (lf 1098953083654176776) (lf 16443482309) (lf 16443482309)) (node (lf 8389615675) (lf 1098986069003206724) (lf 8389615675) (lf 8389615675)) (lf 117660831105070)))) (node (node (node (node (lf 1204359) (lf 1116999922454822970) (lf 1204359) (lf 1204359)) (node (lf 133602945179827) (lf 927841586313281590) (lf 133602945179827) (lf 133602945179827)) (node (lf 999917328870719638) (lf 666609716033650700) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025498824900700) (lf 111057922883658) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 11476787339) (lf 810731503327019032) (lf 11476787339) (lf 11476787339)) (node (lf 12550840477) (lf 122607492390962) (lf 12550840477) (lf 12550840477)) (node (lf 942187) (lf 1044912086612508684) (lf 942187) (lf 942187)) (lf 3326245)) (node (node (lf 3691175955) (lf 7600959364060951412764) (lf 3691175955) (lf 3691175955)) (node (lf 57729259970569) (lf 122606955724842) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 891803992932794406) (lf 1925227) (lf 1925227)) (lf 3490139)) (node (node (lf 516129) (lf 113257214492712) (lf 516129) (lf 516129)) (node (lf 112713499443340) (lf 14966161496) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712114405) (lf 9003001997752602951730) (lf 16712114405) (lf 16712114405)) (lf 918823944382414872))) (node (node (node (lf 172037) (lf 1135020368882270286) (lf 172037) (lf 172037)) (node (lf 7852171285) (lf 9298077857433082495048) (lf 7852171285) (lf 7852171285)) (node (lf 67626206978123) (lf 765688907835981836) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023647) (lf 1099005860212736104) (lf 2023647) (lf 2023647))) (node (node (lf 5301723143) (lf 7527172385566955733016) (lf 5301723143) (lf 5301723143)) (node (lf 1630403) (lf 1004384090159480844) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 801722104780570644) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506487)) (node (node (lf 31337759285257) (lf 9298122869240100470812) (lf 31337759285257) (lf 31337759285257)) (node (lf 127556839309448) (lf 122608700391480) (lf 127556839309448) (lf 127556839309448)) (node (lf 110016824881924623630630988) (lf 945849385739550762) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3211625)) (node (node (lf 1400995) (lf 1116991671687872558) (lf 1400995) (lf 1400995)) (node (lf 1071978770998018190) (lf 630578721870413832) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880247) (lf 5906235448) (lf 16577880247) (lf 16577880247)) (lf 918841536836894748))) (node (node (node (lf 9597689991) (lf 7526974227183351070744) (lf 9597689991) (lf 9597689991)) (node (lf 100617260679318) (lf 8043708269816829296716) (lf 100617260679318) (lf 100617260679318)) (node (lf 1810525) (lf 945832893065134092) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 10403094675) (lf 9150512885654113337368) (lf 10403094675) (lf 10403094675)) (node (lf 56630687948871) (lf 1004396185324437524) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 81371108868116) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 10268868744) (lf 927840484519739432) (lf 10268868744) (lf 10268868744)) (node (lf 8634058124478226456770) (lf 1044957722250641476) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 1044928579018358826) (lf 1990771) (lf 1990771)) (lf 3309941)) (node (node (lf 7046766631) (lf 7600959377255090946100) (lf 7046766631) (lf 7046766631)) (node (lf 12470512453668770955282) (lf 765686709349597192) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950812216) (lf 891820483728162884) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 136350381572136))) (node (node (node (lf 9740205152083657170950) (lf 1116976278524985368) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11511308765289616048152) (lf 9298122896727891165262) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353181) (lf 891789699281633292) (lf 16980353181) (lf 16980353181)) (lf 3490073)) (node (node (lf 10182836931263069331460) (lf 900805692213231644) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1646665) (lf 1004410480183771174) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 801731996895559718) (lf 66528037642341) (lf 66528037642341)) (lf 3211601)) (node (node (lf 51129237020685) (lf 1116994970222805032) (lf 51129237020685) (lf 51129237020685)) (node (lf 51132727140421) (lf 122609103372362) (lf 51132727140421) (lf 51132727140421)) (node (lf 16309182643) (lf 7748515314347014651954) (lf 16309182643) (lf 16309182643)) (lf 3359103)) (node (node (lf 352269) (lf 8043744285419708792884) (lf 352269) (lf 352269)) (node (lf 134155184259268) (lf 8117450172732132589576) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980599019) (lf 107759388000324) (lf 16980599019) (lf 16980599019)) (lf 136352529055790))))) (node (node (node (node (node (lf 548869) (lf 963877534721294388) (lf 548869) (lf 548869)) (node (lf 11142328850567594852390) (lf 9150566944242804670516) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134155184144532) (lf 74774039101448) (lf 134155184144532) (lf 134155184144532)) (node (lf 16846250203) (lf 1098986069003436100) (lf 16846250203) (lf 16846250203))) (node (node (lf 13490004101) (lf 900803493190025240) (lf 13490004101) (lf 13490004101)) (node (lf 11585104751532957843482) (lf 9298276019115222040654) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241853521) (lf 909804097791148044) (lf 6241853521) (lf 6241853521)) (lf 3490077)) (node (node (lf 86321931657349) (lf 1116978477548240924) (lf 86321931657349) (lf 86321931657349)) (node (lf 48933703852103) (lf 122606687289382) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487820872) (lf 909818389160460326) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277139)) (node (node (lf 10478164982626875768844) (lf 981894675969933352) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 59928820162573) (lf 127558314950736) (lf 59928820162573) (lf 59928820162573)) (node (lf 13724936103172250681396) (lf 7748524321546269409330) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3539327))) (node (node (node (lf 1597579) (lf 1117002669690388552) (lf 1597579) (lf 1597579)) (node (lf 8929061900174174208146) (lf 7527172404258653405242) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120901719) (lf 6567788564747913576460) (lf 8120901719) (lf 8120901719)) (node (lf 139105000128732) (lf 134148203937872) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1155085) (lf 7527091320773662916632) (lf 1155085) (lf 1155085)) (node (lf 16980025501) (lf 1004393985495842824) (lf 16980025501) (lf 16980025501)) (node (lf 1876163) (lf 7748398204264028389396) (lf 1876163) (lf 1876163)) (lf 3457325)) (node (node (lf 14429659287) (lf 9298059818845317169180) (lf 14429659287) (lf 14429659287)) (node (lf 99135754527527676485877768) (lf 122607492333618) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 1044926379995103270) (lf 16040943787) (lf 16040943787)) (lf 3440993)) (node (node (lf 1269911) (lf 1117010363385823272) (lf 1269911) (lf 1269911)) (node (lf 44535523139655) (lf 127558314983528) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443547829) (lf 107757508788280) (lf 16443547829) (lf 16443547829)) (lf 981891931351760920))) (node (node (node (lf 13221568645) (lf 1135024766928781398) (lf 13221568645) (lf 13221568645)) (node (lf 16443154581) (lf 9298086864632337252424) (lf 16443154581) (lf 16443154581)) (node (lf 121510733439179) (lf 801717703244398604) (lf 121510733439179) (lf 121510733439179)) (lf 1056893)) (node (node (lf 13892706443) (lf 9150485864056349065240) (lf 13892706443) (lf 13892706443)) (node (lf 11953832472922519257092) (lf 1004410478438940684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 860261) (lf 1044916484390191124) (lf 860261) (lf 860261)) (lf 3391803)) (node (node (lf 84626873552489231146975240) (lf 9298275991627431346204) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 99740291179273090748661770) (lf 14965997624) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 7305793452179133595690) (lf 16040943823) (lf 16040943823)) (lf 3285391)) (node (node (lf 1368103) (lf 1117010363385823278) (lf 1368103) (lf 1368103)) (node (lf 5436448841) (lf 666607518889443336) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 115454627168312) (lf 2039929) (lf 2039929)) (lf 98966985670696))) (node (node (node (lf 13355835527) (lf 9297861658262689251352) (lf 13355835527) (lf 13355835527)) (node (lf 31339772813353) (lf 963882477960216652) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369933) (lf 1098955282677432332) (lf 8389369933) (lf 8389369933)) (lf 3326217)) (node (node (lf 12013756563) (lf 9298122867041077215256) (lf 12013756563) (lf 12013756563)) (node (lf 98531217821732469624815622) (lf 1004413777510744084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1098959680724205588) (lf 16040927463) (lf 16040927463)) (lf 3260743)) (node (node (lf 10537361555) (lf 1135006070465789992) (lf 10537361555) (lf 10537361555)) (node (lf 1679437) (lf 1004418178912763974) (lf 1679437) (lf 1679437)) (node (lf 8255332435) (lf 882803388063350834) (lf 8255332435) (lf 8255332435)) (lf 3449251)) (node (node (lf 7046897705) (lf 9298059832039456702516) (lf 7046897705) (lf 7046897705)) (node (lf 8929206034056095482002) (lf 801715507710803976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905708437736) (lf 7748542345840383574084) (lf 136905708437736) (lf 136905708437736)) (lf 98966985670702)))) (node (node (node (node (lf 9518817189505810874372) (lf 918841538581725238) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 32439284441139) (lf 9150422830154240180278) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587159) (lf 990866692060708872) (lf 48934106587159) (lf 48934106587159)) (node (lf 2072701) (lf 108858899562566) (lf 2072701) (lf 2072701))) (node (node (lf 5033271307) (lf 6715425574329711493144) (lf 5033271307) (lf 5033271307)) (node (lf 12550758555) (lf 1117010363386036310) (lf 12550758555) (lf 12550758555)) (node (lf 1585337443753328672) (lf 1044912086343876620) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3473695)) (node (node (lf 10537312389) (lf 7527082315773431414812) (lf 10537312389) (lf 10537312389)) (node (lf 48933166964745) (lf 1099000915765919782) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835899593) (lf 990883183661088806) (lf 136904835899593) (lf 136904835899593)) (lf 3424599)) (node (node (lf 10537312397) (lf 927853678659469352) (lf 10537312397) (lf 10537312397)) (node (lf 59929625468941) (lf 1004423677276291154) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104933028083) (lf 945853785531105330) (lf 139104933028083) (lf 139104933028083)) (lf 107212584632344))) (node (node (node (lf 872488965) (lf 981896882039767116) (lf 872488965) (lf 872488965)) (node (lf 31339638579221) (lf 9150548933142830039098) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882073) (lf 7748380185467472363532) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007727) (lf 134148204101712) (lf 1007727) (lf 1007727))) (node (node (lf 13758472331) (lf 9150404799263056248856) (lf 13758472331) (lf 13758472331)) (node (lf 516143) (lf 1004411577682149384) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 801722101290909716) (lf 1892547) (lf 1892547)) (lf 3506479)) (node (node (lf 14429642887) (lf 918820093407363100) (lf 14429642887) (lf 14429642887)) (node (lf 128106595147913) (lf 122607492530226) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764498567338) (lf 1044926380263669798) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3539297)) (node (node (lf 1826967) (lf 1135026961187029032) (lf 1826967) (lf 1826967)) (node (lf 43435743043599) (lf 6124949611188743929864) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147447) (lf 107759387836472) (lf 8121147447) (lf 8121147447)) (lf 1135014318682636312))) (node (node (node (lf 1105927) (lf 1135043458626453624) (lf 1105927) (lf 1105927)) (node (lf 65424633258023) (lf 9298122893429356281928) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 7748434228663000907788) (lf 138003407855819) (lf 138003407855819)) (lf 3162371)) (node (node (lf 1155209) (lf 8043699234030272217112) (lf 1155209) (lf 1155209)) (node (lf 13758963909) (lf 1004418175020449804) (lf 13758963909) (lf 13758963909)) (node (lf 7852564549) (lf 882786896731209748) (lf 7852564549) (lf 7852564549)) (lf 3522875)) (node (node (lf 84628054252200188107210760) (lf 7516569640) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 113813212455051) (lf 134155384815672) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722695761) (lf 9002902914162754109482) (lf 62129722695761) (lf 62129722695761)) (lf 3457393)) (node (node (lf 100066766635142) (lf 7896026217641687826484) (lf 100066766635142) (lf 100066766635142)) (node (lf 12396716465226540220488) (lf 747672310303211528) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 66528306077785) (lf 7248478264) (lf 66528306077785) (lf 66528306077785)) (lf 109964249595944))) (node (node (node (lf 1122313) (lf 837753097467265048) (lf 1122313) (lf 1122313)) (node (lf 66524279136297) (lf 9150566957436944203852) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853197) (lf 7748515293456293724172) (lf 14832853197) (lf 14832853197)) (lf 3227925)) (node (node (lf 1220629) (lf 1116976278525575192) (lf 1220629) (lf 1220629)) (node (lf 127008023060679) (lf 1004423673115541524) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 9003056024455457079316) (lf 16040911047) (lf 16040911047)) (lf 3162443)) (node (node (lf 14698111123) (lf 981884780365135912) (lf 14698111123) (lf 14698111123)) (node (lf 44535388921869) (lf 122608834936902) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846332147) (lf 945853783786061874) (lf 16846332147) (lf 16846332147)) (lf 3219847)) (node (node (lf 3959808043) (lf 918833287546896436) (lf 3959808043) (lf 3959808043)) (node (lf 16443400389) (lf 990866690986672136) (lf 16443400389) (lf 16443400389)) (node (lf 16712106216) (lf 990899676335702084) (lf 16712106216) (lf 16712106216)) (lf 112163272884270)))) (node (node (node (node (lf 1335429) (lf 918841538850160698) (lf 1335429) (lf 1335429)) (node (lf 11289920815357093109778) (lf 8043681236124437119030) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12618104419557713690646) (lf 6567707499954620760076) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 14020102025499227619436) (lf 990902974870585418) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10403029131) (lf 7600869289869380583448) (lf 10403029131) (lf 10403029131)) (node (lf 1532085) (lf 1135043453861691504) (lf 1532085) (lf 1532085)) (node (lf 942181) (lf 9002956940865608237068) (lf 942181) (lf 942181)) (lf 3195173)) (node (node (lf 1237015) (lf 9150395794262824747036) (lf 1237015) (lf 1237015)) (node (lf 44535120437257) (lf 1004411579963850794) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 882796791798988838) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391835)) (node (node (lf 270363) (lf 1117004865827602472) (lf 270363) (lf 270363)) (node (lf 121509793800333) (lf 122610311200856) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028069) (lf 97863783350322) (lf 139104933028069) (lf 139104933028069)) (lf 878304192119652376))) (node (node (node (lf 1409392645) (lf 1135019269370642508) (lf 1409392645) (lf 1409392645)) (node (lf 3825639445) (lf 7896125307828606435400) (lf 3825639445) (lf 3825639445)) (node (lf 12691900403601495359512) (lf 7231889365801174908940) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056431) (lf 127550597431384) (lf 2056431) (lf 2056431))) (node (node (lf 918820095354028164) (lf 837753101091291160) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 614467) (lf 1004423672310235144) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 7748434233061047418900) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 48929945346057) (lf 9150512887853136592924) (lf 48929945346057) (lf 48929945346057)) (node (lf 1044945627757707400) (lf 1044957721042681906) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389533805) (lf 882798990016839722) (lf 8389533805) (lf 8389533805)) (lf 3309923)) (node (node (lf 270365) (lf 900818886352863278) (lf 270365) (lf 270365)) (node (lf 131405532717255) (lf 7305541231908302716936) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 108858899480632) (lf 16712130775) (lf 16712130775)) (lf 107212853067804))) (node (node (node (lf 4764852231) (lf 6715317487938654404632) (lf 4764852231) (lf 4764852231)) (node (lf 100617327796375) (lf 1135017065582559304) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 891789696731381772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3285391)) (node (node (lf 5570207763) (lf 7896134288639582126104) (lf 5570207763) (lf 5570207763)) (node (lf 8412634141899923931268) (lf 122604942622732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 9002920916466635718676) (lf 15638241477) (lf 15638241477)) (lf 3195205)) (node (node (lf 84122707067016) (lf 837768490630152232) (lf 84122707067016) (lf 84122707067016)) (node (lf 120410416439435) (lf 1004418178778546244) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242064) (lf 1098971775352045610) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178869)) (node (node (lf 1035927981061849222) (lf 7896044232040197341236) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026183699) (lf 747672312182259720) (lf 63228026183699) (lf 63228026183699)) (node (lf 66527500640313) (lf 127550597431352) (lf 66527500640313) (lf 66527500640313)) (lf 117660831105064))) (node (node (node (lf 9740205143286557491204) (lf 963853888912687128) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 66524279119897) (lf 9298276018015710412876) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733389981) (lf 9002893890470824935436) (lf 121510733389981) (lf 121510733389981)) (lf 3375385)) (node (node (lf 10182836931263069331474) (lf 810733698323644444) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8486430125394151096454) (lf 1004396186532397094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 7305676356389798494246) (lf 15503777959) (lf 15503777959)) (lf 3440975)) (node (node (lf 8043618171440365453450) (lf 900822184887795752) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 59929625469003) (lf 122609103208522) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880243) (lf 1098976173398360114) (lf 16577880243) (lf 16577880243)) (lf 3441021)) (node (node (lf 128654337392778) (lf 927840486801653812) (lf 128654337392778) (lf 128654337392778)) (node (lf 14832672917) (lf 7305793433487435923464) (lf 14832672917) (lf 14832672917)) (node (lf 8255332443) (lf 945863681135755332) (lf 8255332443) (lf 8255332443)) (lf 119857706909742)))) (node (node (node (node (lf 1335431) (lf 1135014320964337722) (lf 1335431) (lf 1335431)) (node (lf 133603213615283) (lf 9150548930943806783542) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951382) (lf 7748299120674179547148) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245789) (lf 1098989367538319434) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 11476885643) (lf 9150395792063801491480) (lf 11476885643) (lf 11476885643)) (node (lf 16980074653) (lf 122608700391487) (lf 16980074653) (lf 16980074653)) (node (lf 13060808272824844976194) (lf 1098955282677858316) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3162407)) (node (node (lf 5838921751) (lf 7896107269240841109532) (lf 5838921751) (lf 5838921751)) (node (lf 57730333810761) (lf 1004423674591936554) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742795) (lf 909818391442309158) (lf 7315742795) (lf 7315742795)) (lf 3539291)) (node (node (lf 221207) (lf 1117005965339246632) (lf 221207) (lf 221207)) (node (lf 120960038027404) (lf 134155384815704) (lf 120960038027404) (lf 120960038027404)) (node (lf 136905641205941) (lf 9003056040948131495986) (lf 136905641205941) (lf 136905641205941)) (lf 918841536568459288))) (node (node (node (lf 4630683653) (lf 981902379597906006) (lf 4630683653) (lf 4630683653)) (node (lf 11363716797751741530132) (lf 7896134315027861192776) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133398212635) (lf 7748398199865981878284) (lf 51133398212635) (lf 51133398212635)) (lf 1958111)) (node (node (lf 5301985295) (lf 7600959361861928157208) (lf 5301985295) (lf 5301985295)) (node (lf 1663171) (lf 1004393985764278284) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 891794094777892884) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 48929945329673) (lf 981870488190664732) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663051) (lf 122608834625592) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 93464394399786) (lf 1957999) (lf 1957999)) (lf 3260777)) (node (node (lf 1466531) (lf 1116992771199516718) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 6124985639985762959368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781975) (lf 120952453726264) (lf 16577781975) (lf 16577781975)) (lf 963877533110681628))) (node (node (node (lf 10134560903) (lf 7895909108658213191704) (lf 10134560903) (lf 10134560903)) (node (lf 135252212596902) (lf 927853680941187148) (lf 135252212596902) (lf 135252212596902)) (node (lf 6241869901) (lf 76971719983116) (lf 6241869901) (lf 6241869901)) (lf 3178761)) (node (node (lf 12013707411) (lf 9298086838244058185752) (lf 12013707411) (lf 12013707411)) (node (lf 47834057990151) (lf 1004400583371014164) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274567) (lf 1098959680724140052) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 1269787) (lf 963869282075574312) (lf 1269787) (lf 1269787)) (node (lf 8043708269824413548682) (lf 122608700719172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 93465736839210) (lf 7852679251) (lf 7852679251)) (lf 3342709)) (node (node (lf 31338833174537) (lf 7896107282434980642868) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698602707) (lf 765686710691774472) (lf 14698602707) (lf 14698602707)) (node (lf 113643491687329514818043960) (lf 891820484265033796) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 136347495456808))) (node (node (node (lf 9740205152083657170948) (lf 1134990677302902808) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1531963) (lf 9150566958536455831630) (lf 1531963) (lf 1531963)) (node (lf 1135028616763637916) (lf 9002902897670079692812) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3375389)) (node (node (lf 86321931657363) (lf 918820090991149084) (lf 86321931657363) (lf 86321931657363)) (node (lf 44535120453701) (lf 1004411579695415334) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 801731999043043366) (lf 66528037642313) (lf 66528037642313)) (lf 3244369)) (node (node (lf 10477894764999764770828) (lf 1135009369000722472) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 59928820162629) (lf 1099000918181838922) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224480056519836713138) (lf 882803389405626418) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707)) (node (node (lf 892971) (lf 963869283820683316) (lf 892971) (lf 892971)) (node (lf 120960373522580) (lf 882780301003620360) (lf 120960373522580) (lf 120960373522580)) (node (lf 16980599003) (lf 1098986069003272260) (lf 16980599003) (lf 16980599003)) (lf 138549404860462))))))
set_option maxRecDepth 524288 in
private def p27798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf62345c6d30d151b3e36986ce8d7f1b4c35f41a58e5a0692343c72d0d0d1b46396871c8cfb1cb433e400f8da2003a34ec6d10d3919ae368866a8ccf1b4433346598e421962384c7210e111d3e3a8874e8df31d4437c46ed8ea21bb2356c7510d591a9e3a886a68d6b1d9c35a470f8ece1c3a3adc7750ee51b1e3ba86c68d4b1dd435247338efe1cca32dc77f0cb51c563bf87148e1b1dfc38646f58efe1bd2362c77f0d891ade3bf86b68e8f1d1c3ad47138e8e1c4a361c7470d851bfe3b086fe8de71d8437946698ec219a237ec76f0df91a4e3b686928c9f1db432747018eda1c02319c7870c651df63c086328e6f1e1431947358f0618ca399c77d0c65127e39a849e8e631ccc24f46938e62127a348c737093d069634881a48d1f1a3c0d2468b8d26069232dc68b0349003e32d800e8cb3196400746558caa003a327c64f001d1a060db84910e4a1dd4340816103021dcc2fa86190e461dfc362823505090a061558280850b0aac142428785560a1a1a4c2b706910f7615c83dc9e0306f47804e59890239620eac1bb03a93b3e2418ece9dc306f47704ea9857e3aa275ac57d1d6939b61598e6c9d1f0aac7474361857e0d82743c2b51d0d013615d804c9cc70aec7314e9789023a5a1dfc485077d07ce0de81f283ef06f40fb4f1b837a07d216bc2bb05ad114e240845286cb0afc1b2435f857e0d7a1aec2bf06b90ee624283b8877b12141de41d1837607420ebc1bb03ad390e04e8e42844306fc1104225837e08921f3c2c107cd073e0dd81ce85f30af417c44238906108a210c4830841107e241841e845306fc1144223837e088a113c1bf044d07ee0de81fa85f70af417d42f7857a0bda179c2bd05e50bd615e82f486c70afc1b1441b8906106a20ec4830839116e240845a88af120422b44558902115222cc48108b13bee15e8efa83f306f40fc4e69890639a2746c1bf1d193c6626a85a89e2f052c78ac7270cf71d9c33d4f139cd210a45004f119d8e0b2a787c0d71dc93c3626a85131e1712b42d447118e5a1c4235cc7670d713c2603281b29e0b3c142c44f078b120b2c782c6dd0eb93c0e06a8ee49e0302740fb4eff8ce61d7277ec06100da0ce277dc06d09ee0bea165c2b305953be6257802103a53bde2dc812504c13bd60b081809de705cc06081b29de306dc39781810d131b4c3444eef89da145a776c12504b93bae39387658ece1d92774c4ed0a253b9e31a86269dcb0acc01f80f91d8e0b2a771c2c10576100a177c4830b7e0bbc2104ee1857e14b425e4edf835e05520eac06103a91cf627a84f10c81199639086648e73025c05b802d02ee0b0415f85ff08ea114a354c263024a04b40454565837613b40e844e38e7a1aa2127c4e30aca093c24f81cd0cba1ce20fcc52d014607e276ec6430b06186276dc4c50a153b662058436984330840a2813f1831308662f813d18413b5e18e84c505953b565ec8ca3027e34fa769c6350bd929d6536846114e93b4632286189d9f049c20f4ecd80760b3626582cc8dbb1c8436e4ecb834e056a339c7210ce53b2613c85889d8f1b7c33ac6d10ce93b1625584ad0c19379627b8de49d871dcc3ba874a9d83150c29b85569d7f0acc1bf84cb059117ee2fd86409d7b0af4242848305f51ac63b686b09d7703140684eb983ca076c6824eb789a213347034eb581d60f9a129c2ad04a53ace01a82c900ee3ac633086d69d5f00d41644ead9bda0e346454eab83ca076c6844ea981360d7a753c77f0d513a963928ea38eea1a0272ec12702b5391e21a8e5c8bfb19342a083b50ab21cf437a45fb8bfa17ec25e41d38376074a1b0c09b06c137960dd8e46990332046f98e9d1bc93206640837506e63242640ce19071a3202750c4d50b32144a74fc16308893a761bd837318d93a6e2a185589d33150c0e4820a9d2f180c1f284569d2b3a546f9838b19213a561c4838f18d937be6468e29071a37ba395c72d0e553a4e02480db00593a46092815a9d1f17e40b28284809b013416b4e8d8afa03ac1124e8b846a035407d4e89898e0712743c4e500b60b9a742c0791d071a5c330c76f0cc13a061e883fc8c0318043204e7f832602da162c2b3058939f6309858a9cf7080c62f4e7985660b323a2c7610e8939de0ff8d3e9ce339c46e784a9094607fc0fb8d3e9ceb170c09882609ce734fc62f82011b9d1bbe377876d0da939c66e781ff040634fc04c8c5e9cdf054c0d94e6d899e00fc1664e6b81ae03ea734c5c30262107a733c0fb0e2f1a64338c7470ce11a360d287170eea1a32732c5e50c81398e02582d69cc3046c2d6814f0bc2397e33e872d0ed5397615681190b5e095472dc5e10d6e1dfc3b14e598bfe115a72bc2bf0a5a028c1b04e53813207da06ec11501b7037406d81b29c8306fc1228e40800f001c0018e528d47158410a43bb890a0eea32ec65d0d451ba639086e89cab18cc2ac877d0e7b1dfc3a446e18eda1bba328c6510dc11bc637186f08e0f049c0d946578cae1c1a329c6530e791b8e32986e29ca7147c1a34e518c92177234fc76d0d3d393e003800507b53936095812f0059392e09681290059392609181210059391e03681d48347068c0d085f5050e186c722c6c50efe1dc2721c1bb03e5390606f8573044938fe469842914d1369671f8dbb071a369271fc37b06ea36ba163c2b3058d) (q (ReplayFast.packedGroup 6 0x17cc44f414f8372053a7d7cfad149a10d44604fad884e10a44634fab886210944724fa98b5a1772074c4351c7d039607480e503653e9e479842711cd3e9670e8c9906ea37f27d1c3df08353e867d0846708d621727d0c8d508d2219a081c16b06a2116205ac47b016a040c0164f9f94aa0f0c5414f7f8c9a14dc2f984610c353d960fb85471ec93a560638e94850f047c7bf416582ca1b141434def82c217e42318287137b3dc40c1451b859e11e44de446d88da14d432281b707963d2c6f7889e8a331464250851a82170404085802c9f3b01440e64f9b8a5607ea7ccc0f3036a06027cbc5f30c353e5611d823504a53e4e33e86bc9f233dc40c04f8f88d6119c498416782520972081c167020606527c6c20f1d1d3e2e10782849f13037c1104f87826210827c2c48f1f073b0430c41a383de068a44fc647113d3df67be83df0c6a115a7c0c2c1057e11527bfc5b104a53df61ef8455083e0d4c7264f7b8e4612427bcc35302e611627bbc01d02293c4e796817e8def3c4c37b46fb8d161bea7bac16f03653dce50681829e8b11bc7a24f718d0e1b325edc1610bea2f6c0c14def8e5218bc6f7468188d61a027b7c3df1cd13db633586de9ed7194c36b4f69808a3a740164f679d82123a7b2c52d07753d8e1e884029ec30bb41dc4f5f9bca0cea7aec12502b13d6e38787269eb311e41d14f579d560b2a7aac16702d200b27a9c5bb0c813d462a283b29e9f15dc32042098a8a08227a6c50b0ca61a5a7a5c46b0c8e12427a4c1610bea0a1a383c4830e0d3d1e37687289e83041c07f802c9e7307bc1434f37859e0cf2789c70f082d3b36084815c8d4b05ac352410f9e56155a05ac0b5021e0652755c69d0dbd31067258262987b182c22d4bdb8c362836344877a9413080c61e4a0782ca17e41434a019882080c6af49f9859e0cd24f2c2cf07392766092826293a713b44b249bd86960e624b2c06103a5245e32384670a76227e7668490901713b40e948098352034239cc6d10ef1156e50682a50ab51a961a584588ab7245c39c8a0912ca283414d89d90c9a156c4f2850313f211742318a070bfe3ce428d8dc1137a07642a181ef1d36138c103455b92ca28243528a0d053627640db864d02c2202c40489f908ba118c50382cf090217fc79b889f17b6156c3958493085228041ef8f1313a609b46e1455b8ab63d1a5edc5ff1e72120414d81ff0c4e0e8c1cc859503f20d4425e873d019e3aac5ed49f9836e19340b084910e4a1cac7518183040607f47a3473994121a945068917101620241e289f9018a1ce422e8463140e17fc1a58f390776114c2a4854707ca12f239cca0d053627644b28a090d4a245c1e289f90ab60f344f281b70c9a058440588090e7211e47a3872b0d0e123c0c08f41113e05046ea4f478d5e1b343a982870c5e154c4de81dd040d1ce6062891713b2058440481ff0406060c33f86c5050e17c42fc8a0708ea0d2c1dc839f08b20bb4058816f0e713a6608481949d2b0d3c0524a0d94121a945068e950532276474c89bd1e7b17d43bf854303de06863a48ea70d8a06841044e998a6e19144058809079a27944de854303de068c22e84610d22281a0d1c5f50c36068c3b88ea704113a565048a0d0c8a245c74a846b036e124429b8f3c9d2b282474a83cd13c93a5650486a5141a19141548537078a27e40628917101620247a0889f1d323a545038f4586963d0e0ba860b08b13d060448ebb016202bc79fce4902b53a5648b8e951d3306dc23581630be6186c3bc872b0da2123c2228429067e280417483b893e30ba41de863b08411a9674c8f411e7e27c4054829b13b2259450489f10a72279428183c90aaa1d2c35282050ab707bc4de45558ab618ac2aa4f4192ca282474c89e50a0627c41e48a0d0c8a14d42ad87530e961cac3ad8f41122e119c30d85f5053227627a0ca09141a19141e4846d1e6706dc2484e9993e228244b2864d07963a645068f331e7f0a9448b4f33836e11a479984909d330f2c326853508ce3cf4248819b033a06e40db889f122e022414c8e9113b2274c2fa861b0ee23a9c74c89bc9e7b1c94394875b0e9e186c31785569e770b3c1d14f398b46189a79bc089059e0cd419e84eb1d42189a79acea503053cce3928ea3053627640548f3182c2060a797c09b016d3cb675186789e573c9424941a183420a1a794c5410ab13c9e2488f258e561d4a791c54504153c8627681d49e3f195c36d4f1d8be6110a779c1ad02b53b5e2478ecd8c363b063ad87249d6702cc0ca4eaf8e661c8a74ec05d00be06ca348c16b01663a7406881950182030c08781030059196632c86909d3b05ac16780cf0106021c0ca839b02060d4c0164e9588de281a745c1a50e6d39f62678f069cc317cc74f4e538c8e391e235848e9bdf1d3c2ab47878d9e1cba3c2c0eb0afa089a39cc1ab0e711e0e1598eb28f0310bc730477f8c8a3b023bac4c91cf91dce1388e468edf3a546f745fd878a17f23b6c4811de51d9e1c68ecc8ec300d476b41f5837607d2166c2b305991d461598eae8e5b0db474e4721807e3a2a38ec1bd1ca50826157820885c30ad417042e7856a0b9a12ac2ad04a9082e157820a868f0adc1a34251855a0942141c2ab0505081e157820685930acc16446d3807e0b1a1edc2b907b50b8e15a82e285cb0ad417243d98572) (ReplayFast.packedGroup 6 0x2bc45d490a317222b545d38b7b07a60ae41ea840b006e023c28f84c916da0bcc17a84dd009e19621d8c7ad214211ec1b3862b08ba0cdc551863d16ba23645d490a30bce133c2f988ed0c8e109c21288650f560b140b181b70db61d1c1e98589214a2e44201840f081a03bc0c0867f0e2a196c39983b10889429624184811d6a0fb459b823515e10f4e241848107a615845c88eb5166d23665ae87ad21420d9c19b83f907d62bc45c8840b16da424c36988d90da9424e241848505fa0c6c17a8063157123663d690a10906120424288d916f60e5482a8ba715aa12ac1b280a311d3080459048d9890a120c5ae82b3066e12045c39055174e1374265851f0d260f4c46c83c511d13e9e24088ed0682424a476c485214918ae31587ad970e1eb4465c3c1078a23423d6c4850d1f232c1e588da8c57429c5788367174e428422e833715461204242847908f623b43d688df10ce058c0db8fa707ea0fac5ae8b91173600fc16680d70816103c36a90a90cb61a3c39186f921560ed43158490a157121446f83c511e142a605d80bd0c9d3e9e85084790c7a179c2418fa71735429e85084830c7a11e41fc8b9b0bce3e9a852c42711b9428e24083370c7a2e6c2f39092a1432e845cd909f890e2e1a84ec613174d426e0888860a133120c2409076a12f120c240848505e60bd4255801b06c942561c58e78a127109c475509183b61c3277fc0d50ac2134401e80f91dfe162a430c86108c611ac476508f88162db2846c1af0112056a104c0bf0411422e241848114ca118453550818b4a189a585d081161542260db907f0921421e241848108c211ac49c50859d8e03d2841c369170d296e24084851d522b541c68ba6866f0cdc8418483090a2e1c1e283cb14b5420e241848514f2299c1e08b86961712142418a7903622c2a83fcf250ab11df62fc877d1f190cde83f81b1090612145c38337210229e4585c3c31616292a840c1b1090612141e283cd147e2c2e04480d0866f2e1c1b38483090a42045d08397072a2e9c5ae8b7b0996420c1e283cd147e02245858336a107120c2428a7907860e9c5258b6d01122c2e77d8ab9161601443c15081890e2e6a83fc483090a235c47183c5170d41f6199808aa0f703841f35079959e2b0c83bc2c11d6941d611e81c49f7f2b2477d8abe9f67018c17a461d8c8e18722b4c5690bea085a49ac43508ce1774775848e923b24d47df891c90c33ecc43050739ed61422838c319098a41be2eb81e10a151c26339870901f210bc1ed5047811e0de48234bdf83fa2f7a836c4eb05ed41ae31b8452a0d30f6c00582e6a0cf17fc22950658b0a14d428350638b9e141a830c4ab03a5417e1448226a0b3023c28f9058a0bb13847ce505b8646153c284505986f60d1a82bc67501f13ed62e18fb4a0ab0bcc17d806306792ed601c80331769414e78f8e78a0a303642b583dc812304fc03d4055812201540074e6d8dba39b2827c13d063a3b92826cf1f07b5412e00a8023016d41262e88588a08f10e41a450458646014c03c504389be153c18485088de31bc41a3504181ae03e281fc1c51d560b2281ec18f016d40ee32886d5059540e60f580350dbe1b5c333865300f609c476d50378cce01ea80acf1b202a07ca81ac11b1f52397e72f814aa067014c03d5031807a04f40f2876aa05f12cc2d4502d80823d5e7ab81c4a057014c09e807aa053409407488cca04f148c1a350258812109c71f5019898608d480c502385ce40861ed86570dcd3d362638f4d1d11407e22f88eaa03b134411981c4a03702fc0d2471781aa08c438b50198ac2402a80bc03d046e04f438b50158956006c0eb501383ca40460a2807aa01f018c17c500d8126148c1a4500b8b9e1622804c6bd0cfa052a803c0eb0afa08a2802c33105af011c16b50039dfe03e2764cec901f140062b982229fff0c6c1654ffd813207ca7fdc03d0e2f03e438b8e889ff300f407c871703893fde18184df1db53fd60208fc69fe715ac06c83da9fe3050407c4fed9fda07127f7c7470b113fb62c48feb8e8e1a627f4c5610b113f9e08681589fcb01840e74f4f855617d4399457b8af63d3a7f1c5f50c353f86660823d1b893f7e26c8e629fbb16b421585d89ea302fc7a8449f8cae127a368c72b0da212440cb84449f0711842f98647036e3e0c7a54fdb86323b6a741c03303ca134411c876b80f63a0c0e2470d80a200d403d8eb1058d17862d6811b0c9606e40a586770cfa1c343b584170bc20b6427d83369fb305d430584569faf16642f54f858c8e3e127eac0c1018600b27e9c085010200b27e8c1610bea0a127e7c64708c2124270bc45f06820f0470b4fcd8b62047c12a4fcb83de3d223bec6c70ef93f2643f853710f53f1e26982ca9f8b3b0430e49bd82c226f47a44fc38e9e1a12749c099037a3a4a7e0cbf3027e33227cfcf9f079a0f145224935879a0f0c49a4fbf878a248a7d7c431086a109c20d88c09e6b3cd42474def836e37ba7d5c271023216bc12a4e3d9f56375c2e98e3c9f57173c2eb8dd88e233eac7d744158b5a3ea43b5872b0e22124c0cc84149f7b07e40de845b013e05bc0fd84b500593eee27f89b49e5314047944fb99f723eec2138a5108c229627ddc91f08d6293a7dcc431084a2a2c2308a909f5710cc7d54fb78a6e18727dac13108453ece23088669f63))) (q (q (ReplayFast.packedGroup 6 0x8cc2c441d5835e120c31e848110920ff475a8aa3095a09840ea4411890612042428410887b000c5b08b590b9e023c15b8a9f0c7a179c2418481090a2ab4017832516422bf477d8b51067210465228a51149a0ebc1d6848b091210fc21e841308223a2a590cb59064a2d842e784c30906120427081e300a2142c39d873f0d3e193c3a3905d07fa0b0475a8aa31652157410885888de718f41d085e70cd2000c59086f3157317442e78b468de72ae43794b37890612145838efb16d12c860018b2109c2137c49b4b2180062e7c31e85e70de62bc62eb8b4e95ab01840454ab9898a126c27084df126e00ec2418485212a1b6c3a385850c26296e5868efb16dd24de2418485161e3bec5b846f3871600ec26282b3014e12043798b7f173e425436a86e114b61a4c476839b14dd23b62418485068629ec2318429126e04244764aa38906120483d4a5b8906120424e855d208e41ec5ca46f38076131484a86db0e8e1bcc1fe471981be089a379c4c5090612041608eb501c20f9c2ae85850b12184c1198b388cd30e84001848309022de45d284c30cd21bcc5ad8719171e0b0475a8b35172e158418c85cf0e6b08cc783471996f20e840018ba50cd23a04379c003174a130c31e83f1171e179c5cb85cf0de60c941868705956e41545b546f38caa120c242866f08162dac77d905516122adc02881e30a161d04332842900f519be2418481090a2a2c5268a7b059e0d0453446698caa0004002803b005e2d6c55b83f120aa2e3c5cb8b6b0abe102c18690228cab120c24284e109be2c2477d8b6a87430e84315c20315e515a621c9050888b15cc06f8245044d0e861f983fb0406029c1d084830c7a12045be8ba3173a2e4c5af83750872299421385ed14dd000e0018b9a87ab1d9439a43b18906001e1e28a4a8007001c001909f17420fe4578814116950b761ca8ea880ab016c27282e4800f001c5ae805506ce296c8418b7a800f2e1c02a800715aa0e1c5d3400780aa0d9c00184830c7a12042428ea916f60dac5d083e905ba2e6c2f3800717222ae41a0905516da102c221405597360ec402a8b5d000618f42f380e9072e11121d8cba900aa2d7456a83b1173618f42f3800707aa2dec00180e90722111684f8ba081d304d424180e887ab41545b6800307aa2e841f48b91081611141d38b86888b120c2428443886a29ea1eac08f0576120c240843917223ad41f88b3715e208d406a803702fa03ec337866901550ec60d880d0866f195c32a42dd80060fdc5cd813f15e1015602082c300aa0f4416e80ef08050b7616e8003086a2e6a16ecaf1175201542af84cf1cf21b6c3a386d50e02000c2c28589213a2e845d3819117360b74069842907b50b761158003026a0454024820315a901560038ba9099e39e436d87470daa1ac436f80031546120c2408b9105823ad459b856100aa2bc41f68b9b17420b7484e858485bb10d400140558ac219d426782b3046a1c8406a858b0b1206d40b18569042e0854232844302321c6438f86b90d9e1a2c7d580551e91001e00184830c7a12045cd85e7086a10a4545400387aa2dec5d3851f000e2d741b982dd17420cdc5c8843900060ec45d4855f07ba003400283490dde0b321d8c33717220b745d083d516f610e40038b5d174e000c8288b3707622bc4122844480070dcc28f87050cae1bcc36d834900060b32222c3b115e2001c5ae82dd17420cdc5c883d516f610e45d383730a3e010416686d50dc21c041a4905101262cdc590857301be417a1d8c00716ba0cdc5c883d516f62e9c1b9803f01ae0b3436f867501f208dc5a54337974e0f545bd800716ba0dcc241848105823ad459b833715e200fc06a862b05990cde241848105823ad459b82dd17422e9c0038b5d09960f545bd8373076204041f983e717522e6c2ae861321260b1436d87470466162a16ec2dd17220fb482b8af085bb0f545bd82dd0daa2e9c0038b5d0996147c15b8337211e2bc41fc8ba90abe1a4c26e8444a11f03bc1d88337035e120c2428b9b02ae102c5b6806301120bd282bc00716ba00fc16e86df0cea120c24082c11d6a0fac59b908f17511dd60318ebc85bb2e9c0038b5d09960f545bd8373058a424c5cd4007800e2e4482b8ba9174e0f545bd83370c7218f42408b9b0bce0b741fb8ba10c4e10e4309842715290b760038b9107620cdc0d78b9b02ae102c82a8b6c800f2e9c82b8ba909920aec1ea8b7b0a3e0adc1d88337035e120c2408eb507e22cdc578856101aa08d41f48ba102ae0ddc3ba90550eae1d745b686e10d2619cc16e800701f14156241848520a9424e849830116d9428e487846313d9428684c83fca11f035411a80f8a0af0ec419b81af090612141f783fb17222e6c0ab840b16da4156031832d05e919661ba8e7887ab120c2408485081e2c841ea8b910cb22bc407083e709660d9404d8ad504022e9a474c483090212141af835d0046236625983e68cb32e9c32c8ad5081e23a23d6d0570dbd19662418481057e0f545c88eb5166e03542428ea9174e0d9c1c98b5d099600fc73c862b8dbe19d411880f887ab0cdc240848507aa2b54754809b07260d942558445890612145cd9055211d103e2408485081b028c296836487ab080c5d343d38ae6089a1d8cb9b0f5a428419b8483090a0ec415d83f707ea0fa41cb8391059e) (ReplayFast.packedGroup 6 0x400a26ec93709860e2425684ab069213ec26e8767005e0adc7d58aa315ba411c5b182b90d261dd6291871d162d1d9e49b84c3007a08f47df85d103ce3fb232acb1703fe2dba26ec7570986408c26e43899f7e1dd41a484fb098e079c32a901f04720adc49b83fb07f22d445b58b6f00820e2459b85d71741195632a90031f7e1dd431e84fb0ece2d445d482b707f624dc2f485d10482156a3b3c65520063efc0f384c72132411c15c87750082071434d86dd1f4e3eac3b38b6e9f4f010426387750902121473c83671d522d8c1b48b64975319548019099208e3efc01e81e7098e071434d8673166e296e06b8ff08cab1dd457f8061035e18f4106826103ad13768058b368693138426f8ba909f6137427084df0caa2a9c3ba8349056e3efc7d38937088a0a2452d81ff162d0d2627084df0692407e11b8fbe9d7b0f9c201465589c2137c32a8ba9a0063efc11683488cab2ea4192806f069208ac26f84e109ba06bc241863d0902121427d8fbf02b617b40a28fa70bae231c49b85731d7a3bec19c82cf11a60fd480f86549d7b06bc31e8aff04c63af400e8224a007120c24290029f4f08e41a4475f808e2b5237dc1e903891256330866c891300f407c43dd819e3eaa1a4c4e109be0d248238fbf09f63e9c0f382b7005e3eac59b849509363d5c2448fdb0df60fec49b90390eae1d7c380869d038a00141ee843907ee19527abc04106323d5a1a4c4fb1f4e0adc27084df1f7e2cdc2eb849509360fcc1f88937091201041a44fa789c2137c7df8b370bae18f427d85ed035e120c240848501de05040ac87ab1f4e035c06a90471d6a400e5958efb15f13e9e0d780ef02b2137c2708b371f7e050431e84fb0bda175c24188e5084a231c24088eb092a126c2428ee509120b3c8128fa708be1bec32a8ea907ea3eac49b80372006402a823c483090a2c1477d8b66a073125424d9048954f120c2428aaf1df62a9a811c2391f7f120c2428b3f1df62bea7d5c483090a3efa7b5c1dd03d22a9a334cb830cd22da276dc483090a3eca578c1af0c7a098c720476b80a21daa573c48314ff109c21a889891db102c54542b795e63eac00188ed15ce000c2638ae914fe2bc457a8edb056e1cc4329854f0a0e173c5764ae7800623b47b54add8902121404d836494ff147c2908ae7081e2b72476c8ed15c629fc5764f6b80063dac57183f515de2ba42438aec9fb7120424283931d513dae7b58fab95ce103c0ff8adc9ed7131c578804106e60b2436b865315d2153c28481e715c13b6e24184810abe1584575907715bd3a2e2428b9317022dd45b3854f1d030e9c5214e3f861a0c0c5ac4acb9582103c5654a9396fa10e45c9494595262512298c5310a0d2ea627084df166d2e9e7b58eda97430c647ed8f6b05912e6e2af8588805f00bc5c8c40f1645296e241848509c2137c52d48ed91da0c0c5724a9388c62a4a591c20303fa2c8a5c3c0df022901561d3805496bb3dac1654745863a1d421ebc4c50e8907561d3840b11ad00be0ea802f040600e41fc83f700062d7c26383d70dbe1a745ae8b4d000618f45d585e90ba208e42ad4b7b863a40e25b6c2ad0b5e1cca5aec1af0c7a08ac74481e703ba07a457d8aab0482018413081ce8e8b0b2429ec319062a2e0a245c5230d250f5e32c8e7907022dca1a4c3191e0d00be0ea800315ce00bc1a48ae3098a00ec1ba830305921b543708ae9074e41645794349800618f41a483f515ea2bb42f385cf07d219bc2058aea86930c34576402f95ce07540018ae50692122c5718af3090a120c77d8adb20aa2a9402881e3005e0fa4575808f056e2bc4260851f07ae1cec82d8ae887af193c1eb86928917000c57383750076131473c848b0c1e2bcc36c874506ea131428f853d0a9e2ba25a5c39d08fd122e0ea8ae700060dd401d84c51cf2023c36f866b0586029c240839d091611fa476c483090a0bf418e82f500c62a921a4cae5000606bc241863d09022bb41a48ae320aa055c1fa8af50bce173c545842911d50d260018aed011e131401d837506320b2436a86e10692147c57943a1878a2ba20eac0a703560e840ea8aef15ce0654476840695e3120c24284e109be2b6c77d8ae491db0de457a80030c7a2bb42f385cf11da29fc52082cf16d929fe192830d154a41545724a4188c62492476c48309022a2c5378425059e2942334c481090a0c241d38a4083ab0e8433481d511da2bc41bc83f1000618f42f38a7f07e2120c5a5843916ba28841678e3f02122db6231893096bb0c941868ab320aa2d9a5a5c483090229bc54582cf084a288253fc379090212145c6843914de29fc1678a5116430f0c5c14af18742000c55ccab915e22e7a54fc5cf16ed23b64768b769443120c2408a51149a3eb42318109124923b62438b728df7120c24284e109be2c0477d8b628de71bec1d94499893a1264834448b82f202aa244c483090a138426f843d95fa3bec5a841d58cd20e8400184830c7a12142f386f316a62d845ac85cf087a075457e848b087212245ab82fd061a2a8c5a884ad05e5122e57e81af090618f4240884907fa3ad459482651442093459e448989c2173c26182b708722d5c55188ed0aba1cc4329843f83ba142a0eacb6116b2173c26182b7090612042428efb16a2137c0ea843916ae0b0475a8aa3165223b42ae86930eae)) (q (ReplayFast.packedGroup 6 0x153c52540578cde13140218e3f05b213ec01f82cb0dbe19d434e80570ace0ccc02c9099034a035c1a180f11d12079c5a241a5898a00fc16586d70ca603bc02182d91dca06940e08ff6834b42640d7863d0ac5016602182d909f6159c199805705be19bc71f84c5007e0b2c36d87130dbe19d436a81a51dca0694021823100b22cba0d2c0d30276137202cca9d0e02194415a83490906120407a864f1662102c76c82e105ce29241ed85cb2152016424385f70349193e1f58b3502fa033c561456780ae19bc26280431c7e159c1d98b328acf015c33780431c7e131484c8b8d01ae3b9411b8b468ac705647d744dd81ae035459843b381aa13721a1c0fd01ea034c09d8237168904ee241848101d315c41f3405787560b7c02182d90906120427d813500ae15c41f3801500c241f202bc66f008638fc262803f05961b5c329805701d20d24283850904f22d1a074c0571706153c5ce40578852158c337804301de38fc262803f05961b5c329813b0daa19441a482e105ce015c1ff82b50906120427d84350a0e15041e2864d09221c8c39286f50eb60ecc1a18a49149a168407489df08f603cc48f434385b20cca074c58109060d0c1a086930bee03a42cc8ed114d5158e077834588ba0ffa16fc66f008638fc262803f05961b7c34e80ef05be0d1422e83ff090612041608eb508262ad459982310df5104e0a0813f15550d1616f834507d62e5c09f8ab6868b0b7c07781af02ae010c16c84fb067219bc71f84c5007e0b2c36b86530dbe199c36a87010ca2104c09f8ab301ae0d12209c03f00862ad40f4904517050d160dc82d9069218f47d7813f0852141c5598a9905c20f6c2a083c50c9a158c2b387331ef50b7e07781af02ae010c16c84fb067219bc71f84c5007e0b2c36f86670cea1b54241863d0902121446088c3117e0b7c39a8767068a035c5c685ed1f590d1616f82b501ea42a432781b702c60d1420980771569104e209840b15421a342204767807e0b2c36f866707d601dc55b473581de120c240845d08c60ffc07a857101a60f9a337c0431c7e0b640d78483090213ec5ac866f01de1cd4556833902ae04fc46088c308163eb45ab859907d623242308b5a8e6b1cd41018b5e8e6b033c563466f96b213ec15b83f916b6121c5aa46558ae616a22eac03d1cce071224fc1ff15811266144896509563c6a245c237038910f6349851d15b9104636b865320850eae1d58b0687bb183c23f43d9890a0b3c48e43ab808613ec186848b07562bf42088483090a00bc15b8abf07e23f6c5828b0108160f7451f43ab8916010c18683490c7a13ec262804107560adc1ec8b0507da0fcc58485e7087a28821ecc2b508160b2c36a86510e021264349855f0ad62c3c5788af887570104262848b00860c3454d82b50692120c24282cb0daa1b7c36d86d70ca21c0433a87470e26194c32a8b090e6a127c582840b07b60f6451f82e70ac617dc85480590cde069618680f51db217540b181b7034a196c39b87230756124224fc48309020b0475a83eb093d1cd6241848101ae0354582907715f119be2458043061a0d242418485086a141c2148a3f078a2c0a32ac043061a03bc24584830356120422e86551492117c2318a371d66247a32ac043061a1314241848108162c141608eb515f2035421484dd84623b92245c04305b213ec2458332893f2be480c8b0e8917127c5808043061a18f427d848b16120fd42f3843d07d21954337449f80860ad416c834909f6103c57b8735157e00bc26e8b0d0982148419983f507d22c3c58280d70816157c24f83da8e6b3f6c199441180860c340778483035618f424084fb0e6a2c242088b011fb62afc0ca817d123e248421384611482249c2cc85e68e6b010c18684830c7a13ec1fa85e7087a29341f4865588162c12208c04315362c242088655161d1046186863d09f616042e785e7082119561fa84dd9612122e2438b02887b2c3c2e78b0687bb0e9c58140ed806240aa021c043154e07a42638483090213ec07682b707ba411c1608eb507e60fc48018937166e0e241198f5687bb13ec076802f1f56010c5538033098e0d2415c843d126e157c1ee848b0d261a5481186fa8917147456e877516c50f7624184851df610f449b855f057213ec076802f1f56131c1a48b0d09161a4c39d83dc8917147428f8add160110f615c80ed09f60adc21e83fb071110f60218aa703d2131c1a48483090a1d8436b865307ba3bec5b7905b16c90f760218aa703d2131c1a48b0d20b62c0a1c4c483090a10f2076cb3700862a9c1928fbf03d2131c11b9017001640c2021c04301da3eac1c484ab0e3a1952076c04304062dba021c48509063bec82a8afd09f6137415b8edb05fa131401f82cb0dbe19d42458389095e12b424080431d6a0fac1f390031612034c11880fb02fa0f72021c4dd090a120c77d8063071212c425784ab00863eac1018b0c8087010c57b81ff1619010e02181af0356026401681fb051203b226ec4fb01de00bc1ee448b871212c425784ab0692120c24284fb126e130c3b384dd1df641540318edb166e2bf417e85cf162e03bc245900300821cd258bc9370ece120c24082b7080600fc75a8f07046a400a245c2b3005e0adc7d5804501be2b74020802d16020b2c04c86d509162bda3b3c4830902157c2b090471d6a) (ReplayFast.packedGroup 6 0x43f67228fe28bf317e43d250fb88ce11844f649178782245a2eec5830c96177287cc2c11fb2212a87bc5271e3543d602f8132a1e714dc29c89f2a1e306dc0b090950f0e0a02877c3c5117d43b621388aaa03704642d7901aa1d707247e650e989ce1452873c2fb06690ed605f83c30769439625684b30a95397e08c85af1cbd0abe0b082aea1c7098412f812d03a5438632380f308d63b0286cc643036e436286fc2cf080d43760248114a1b706ec0df825e9d8306d424787270e4a19ec7518ec10295436623585830bbb177424750d79e9e17d43b88618a1ab139c28950d39fa205847c850d185d20f82510c54914413c5678a8148a19f006401380b6a19b373c6d4838d18bd400e08c81b904d2400a865c2c1057a106a2bec1bf058215f425e418d831a02da10ec21d04c118a62be84028bc7393421045df8bc618a42ef43e187c2106a316c47508b1177639387250eca1d6c2ee862d1db90c0e7118ded0606382a1dac11f076943262f981630c3228365068180a18f17d414150c588f60e8a7b3cf671fc5430e05988fca12702a484943b585b616c41da50c18d72094a6d8cdc11b620c0c6d349358c86119c21a81b91f0a18b449a4f2d88ce06e485c41479e5a051a72fce5f0bb942fe1448f1aa17b04c413250bb836a190c235843521733d9c30e50b79d4a42927e2c46b1f8a363285ac63b0bcd1df6156877c9de33bc424850b38232046c4b650b18c9626c2857c429134d42b61148248a157323c2e88c92a153018c1dc46f785360a8c11343b58dee0ed22d3c1b90b4d429e08c8b02a14b06dc798509f95060f045394f1381e63c4a84ec5ad082d42563268492891b19342464f13836a3c4c0a5509381e60612847c0411cf1420e06d81328b4f19342a8849289b7169c26d507d85d2152a376c0e703650ca637683289b4b36946328c5506e6316283dc45d073141ce06b83daa0e304c4131506d808207122ecc7650bb1396e72d8fcca0d3338c1188d94a0bf039c815419982c63dcc7cb4197878226520c3c289049106160c28197030d05461f58e68829b05440cc814c9d83067c0c04eb588d636347608eb48d03191c340505d91de10a4547505b80d2075a82cc24320bd415e02f8422a0a32564827c87101e623f2826c5370a7228f2824c4750c4d411e2148a4aa08b05d414a504380da074a81cceb100fd40d629b8539133140c60ba816b055140ae1458226a03f06e421a85af0232192c80f502388de0f7c1fe501f89261c9c80dc67b0d721d94581814b046a177280cc3eb0835405e32185830bb9402e009801b01151ba635086e91d0d3d1e7a384928ed31b5432882e68ddb1bb43b450058326101a801c0f31e2f3c5c2494ff781be0892757c5d11c7517e62fc8eae9fe303941f34fdf806a3f7a7f6c32f00c641b27efc0791d621d42775ceeb09253ede1ca83609f631d943a645518e521d3c2a84faf932a14ec4d94fad8ac239f27d5c06305ed3e9e0fc839c9f0f41cc1644ba1898a2e827bdc4c5209d3dd62179034882b109c20a4f578986412232cc03f0cb13d2e260905a9e1311847d84717807a1c5a783c1eb202d3b4611b90309d6b19147db47a5836e1e9237dc4c70df5122e01e848a9d1700ec32c4e6789c241c2157c2af2035367e26982c4976b01045da410388ee040a6c6c1b71e951a9623b86a48ec30acc3b04745898a1d1265dc04b07263cba601c34f018e0ee25d4c5c31f0d2d8e27384e90c812cde26b9004962f135c7314b0188e62c02581c5af04a52c061ef8af782d6115a17ac06b05e92bc657883170616377a578cc0305fe2fea55fc1a703292a86292836480cf019c0d940c3818606ca54eca9d046208f46c64a9d99be08cc65a4a9b9536367c11e8cba953708cc1188cee95331cf40eb81231e11293624280c503651e96231848e8f471e8c3d284bc8ac7109c2b1423f841e08fa510c547097924e631b83ba925714dc32285569183028422683628eeb02640fd476d8c6e189a3b3c76d1fa61cd62408f748d1b02cc75d466f8b4217ba334c1b70301158e3258fa887b30db41d38a5e86f32dfc2078b2480b31204490846b14a5015e0d5848109f6015c1f780590ac62b445c6802f01de0fd40ca8b9702fa0f641bc8b77081e2c741008b9c86f310e41bc892c87b313ec0178b9702fa0f645c1456380ae0fd402c856315a6172e1018ba28ac7010c186805900ae06ac22e85630816172c1fd81950c9f17dc241848108d2118c53245f789061204495845f1271172e205845d090606ac2fb85cb07f606522fbc40b0906120416784631491172e167891e8ac7016402b83ef07632b3c1018b9280b3015c1f7804309f60fd402c83b10ac5159e23088d48ac73f7c16c80cf06750ec67ed8483090a0ec45c28b8f16f22e8c2a783a7081629e21d8c563059e0c3416c8483090a3a2c2058439147e0ec45b94563861a120c240856308160b3c5244563890e2e0202cc05707ea2e5c7ed8b7707de2e3421c804305b2158c02c8b828ac73f6c5bb82cf0cd101662408485074e0dac52e405789f6015c15b83f3008619bc16c833300b2010a208c40b0ad6036482643438e020f6a16fc40b1fe506961448b1c80b318f427d85ed098a38fc02c8b9d168e01040f38b8308223afa02cc483090a01642eb8a4d1f3e102c5c0405989062d145a68b430816)))) (q (q (q (ReplayFast.packedGroup 6 0x106a8d6c59d0b2212f279ac1b71e6946ae1218e749ee713ac179416f82e605ba57bcf730c3115be2b7857115ed46a6275900e82df05bc016435b87be0f847d1841d0c6a16fc0d38e4d097a0d6c22d50ff86a243fa49cc1a7035a24e422d51a7883a106c0d6863b077930f60ba8c3c950307bc54046038c06181c25e51a5818a0ef237fc4e90b7612f2372c6ff0dc9468e11d8f56a343064c65d519f80c60cb4045519d9e3e0b1204ac09501360eea8cdc1e709153e762b582149eb702040ad4b7b89c2014436a8b7b0d3e3e7220bd0951eb6105a8ccc64d0921165e87b81f90775163e2c785971441465e2dc864089ef01b427b5195847a08cc65844f789ee0bda8c9c5bf08413e6e1488f9a9f2315ec1114a8182c23e447a442db94a60b6c54045758af215d432051918b7619042bc8422a31f13b40eb515f9c8a186236cc6ff0db115b62b7856d0c813c8e05f8f22968f2d1c0d951418b6a16cc25e509d823610bc84e4e9b9e563a6a7eecd710466374203fc5b7084101f603f800100f93ec627986408aaf13fc4b140e9880e03a41ff44e389fe150c7d88fdc8417150c2ab84e304153ec67d88558a11314a41ae40fd8c920f348a0405780ae000a07bc0fd000a03da6dac4eb065e14526d8c64d21111d9e72487669b4736c46d18dad05fe36d27ffc0311ffd08762de821ca14f09c485343e18b760f8237dc0330df541c62e19070a08713dc82141038c0e040a348c4730d211c2606b87088bc3109c2f04f7d9f023df282bc06320ad41fe83f909489e313c48215109a212457a8c6cdcd03ba34326f5c1e703b2349a1b6c38706da3162640cdeb14e51cb6640836f86de0dfc3964d099b820774684518ba31646341bf838718a9463662d838d1b4d462e6e18daf07023192797c64b091d3c560dc8f149bd710d44684d559a1e07746e94c9d802a00740454a09941235540fe8c90990f0e54797472d8e5a0e1c6354c37840607fc61b4bdf97be32721b7cc8706de0e046f54c8798ea0da4643518993120f2c4c04e0d9c1a37741868df09c1b0c641808e0c878f0f341e383c314bd461e00b801f011546161808319062638328c1c4e70a953fae7f5858ca30301848b5503f89a6010481f4197832e45de1e59176a2b745cc8ad831306422fa28acd15722b145d650091749aab28246aa4f9389e20742143c11902963e4c1434f278c9a3c9c2ab50afa15e21f42138876a15f10d485745518c9a1544248517f83fe3502504c1ff141145f68be81e503b22f5a8becbf303b6344a8bdcc6503fa350a8bccc0903ba2f425d8c2031761065e0cb899ca2ef0f144c751759abe07f464c51739b7a2fb41918dcc8d77072435d517193060f144c4516f8c7e231250cca1914713eb62e78faca04f024c8134d1583ca076c68a516d932210a44394bd58f1610a43ea4bcd9a222f340f381d917a92f365e68bf09a2307940f481db1a21381626384cd09a638128b5c4f103a52f360ee8bcca2d307747a651678abe39f28b2cd1303fe33d2742c1db1d09458e2af858a8ddf1bbc1a3515583b645528b0cbed03b63432418c3c7079a20c28afc98b084e2612884c431221145768ae8bcf83ca2f3a8aecd0903b62faa5e7c1d9179d456e6d38beb063a3702521c3c1148545664c5843510e1455e218843310f93596282850314e52ec60ff8bb097bf07f46b24bbd97be2ef2742c0511d0928060ff8a00a2ab014481c51539c6e38941918c0aa0731334742c0331d0a07123a8c751006a40e2376c1bf0dd9454601f8e7ca29f13340e2514d83fe2f628a5c1ff1a6d41fe326907ea29331941b78dbaa28f080c6eb4da39b620c541848da29cbf09c472f410f8c9a043a8a2c6cb0d5a08228a1c017004a02da087c3cb0a72043a8a0d09509fe41fa89fc4ff1c4528d60b184630cd128661e28a34942728641e28a12a27b1234792cf250aa9081e0f782068d77095435d8206a277193408751398e9e154a89bc59b0bd544d605780b11c9544ce0d680d0a2630af415d8334a0fb03ac2014a0d8bea0584506861a9c17382c84f4eeb89de41f235ac6b5047d158e32584271dd6158a897c1a7035a029472446cf855616bc135820f0c661afc367912d9606067c142512b88e2189a894c7851f69449e02d81cc9c8f190c21a8e46a24b10bc077814aa24709dc21a90e0a24337541fc8cc8a1fb43f47a450ef8cea1d0a35dc6ad0d7543462f187109b8b37042e78dc4a05736f471385d11c451bb6376802c9ecf11bc75e4f478c7643445104cd9980a33646de463f879a43ba132c63f0c7609940d986ed2055366e2358f668ddb18fc07186ec99d333a41188d9a864f3d1c19347a9904e10cc3d445f9855617e282ed05d086a109c471511f8ae6089288ec0c50771446e1198cbc9c170f2c1e28a6093cf0f8c20f49e193ce11844f04dff88fe0fa422d4ded9bfe08cc6bf4af195e230146f683051c1544666028ded063a388a66cc13d19b1445e5d48710a22b193476051118236046450a45e3a196178a2bec5730af9208e8888431084e208a889c42512754446422842510513f7e2658fdea21f025c04a81b2a21b149c0fb510b841e0a1a884c425134d441e04f81b2951f441c547842514a9441e21884271495441611c8e3a8313062405b510385820aec1fe51018022006c05b457d8afa100a87fc46f08a5) (ReplayFast.packedGroup 6 0xa8c0eb881d0ba6340c0ec8fee9ab3471c15d8d671b06174c14b82a3103b1eac427881d036a434a5f1c2bb17c60c041838d7a97c70bf415e810d00420aec00c8d790636022c5f148018056006408a91cb100d10ae00c842b04822e1c212880118970224898442b8856356415e8569081635a46c480410ba6459a215cd59057a0afc160842b060236146c38c4b1b12134c2af8f051d15356615d82bd058235f42058d788f273b8c32cc4b90056129c31283f91b0216a432c8225044e0a246ac91c7100e102c15e8d8f18ae306c0a08f5d0f25363e15e81fd040635326a3cc6903fa351a6acc2c11ab230fc0ff8c949ab30b040fe82031ab13606121865985761964624cc490406360232cc5690cb2363c60b82031979363e06b830109a63b940a08c4f988e080c6ba465985760af415f8d851af232cc6258d690082134c32c8ec714b515a61608c4f0406363a1b8c04109a60dc48298568a3d3064408a51df804e12d40fb91df23cf033c8ba506d89a641b28f2c5b904bd3e9608684029c270c0c17f83151c2537a62698e8a990b3e946428de906f631c28f1c2bf058211fc61e82a8990b0dcc1c68c84a3bf0aec15e8af123bd478615d82bf0739349e0ed8d26a3bf44c43e791df17da47840f38c08a3c344c425384af0a29477e89891df0f9e3be48b051df83ca1f3a8eec4030c4a0ffa3f7c5430fdd476e31a85eaa24f139489351d98a86043a8ebc2bd057e44728eac3c51e4d474e33d87271e5d2d2e15d82bf169546d60b180f323693f8e29b8fe29b3b08c46ce51cd8972129c15d82c107fe47341fe51d180560aec00c82c107fe0ff42d0811490971504793846b08c6212a833c2bf0582419a8e7c5412275473608885a881fb10c407e51cb857a0b048e4c1270839471e2db90caa38b1664881476385760af43b18332a38705ac7c051c187a61e140738e58a37f16e4130825f035e04b48b586409d1f05840db864b084e1e9439387230e4a1d943628ea31d1e060411782351f5146f61e585351e4d46ee4a3827910cd46e6435843312b140c6218843511251b6636c83ce852740c41498ec49e6b058423480a91e690c9e32684ff08620c9a8dbc3c5130546d60db84631de11d9e0428766913f11ac0db889e98d700e40208c6aa36702841b2500f89e616dc80751b1889e10127bec46f1ef9053e21a811904e2053a8cacce7046632e2896c5b91fad44a685c887aa1fb191c23590fca05f128c817510781d639a2877c3731b71279e2db89e6a17b18ec2f64359818e0d62757ceaf1c6d42e64d8827712c54296483843510a142264398435132d420e27985b705f541960c790dca0c311fc2238402a05b10d443d5017898a13847c3435986b20eea7f7c4d320593f7e2db85ec9f3b3bec19a4f6d836e118c2484f538a720f2c2348f269e2339c42898dcc9d37140c32683cd08663a6a768c12520b53ab678880f6974f170c85e431d863a2e9c3a24cb185d246925c7cdd9171e319a398c60905291c0e0a290328b0b01442c246e387f232c22c2c1df202114c6051852d03ed137e225908885cf102c26f82b50b9e157c381800b05ce1b9c32886e30e8e1cec39885310b091c0e2af84df0992102c2e783db0e061c04329875720c937d6007870b07b527662dc89d89a970f2c6d8419988ca066264fd1291ce9165e0f980c70b2d31de0b087230e4a1b1475190a504020a0263ac5990c4d2e9625684a50a2d2e8e2418f52972f15ec11449f1851608a2465c0c513e20ba4899833507264472347d0610e391a2e15681190d15082e465868e817f02fc1e2820a8eab1afc3aa4b8f8402351204ec1f3013a441a5c2c5b90bd9124e219849296f312ac259822721c52d265a48c9f18ee0dfc649479f8f3e156c13c895a8f3f09cc13b89968f3b1e7c3ce802c96d70e141c18c7496b703647ce4b4996920e041c68e2e9693381c1c38df4966b18ec8c08262963f420c0d94b099eda02aa1bec37f06f92c0e8ca8d8304623342577cead070e0dfc6384ad38a7214ec54b4ab78956128c2894763895e129c2894705896212a428946ef9752410c83846cf8436097235bc4d709d60cac28b46b3986e352c0fe8c748bb7077438b437d85861dbc1c0837d1935172e241848506563dca29ecaa307f913061d38307081628fa141c2830b962adc29e84c103ca2d2229ec04f00a2015c4058b088983176c5ad84c116f22e8c1b9853d0b963f7c55b44c1881e13022e5c5cb019e2b4a29ec5db16b612145c2853d05fe0c5c0018b6b1fda2ada2edc5db170a2e5c19083070e09176e5c28283090612145d184cd04062b4c0678ab70bb62dac77d8b0900a20fec5778ed11691176e1418ba304062b4c0678fdb16f20e9c2ed83fb15dd176e55b83ef171e2e5c07781af0906121409f840b02ae235a260c4c1163d14261b486ef1b3d0a0e5d2828309a22e8c1018ad3019e2adc5a48033047207948a78b970d32174c7f744c183fe2e8a141c5610abe2cd484c8b8e84a30f2c8cc423f8c8e42e208ec87b120a03cc4b140f584d6083c2fa86430b061adc3b8861701ea1b240ff828281eb160c2fa8643041e09ac35b87710c2e18642d787630bb61304359823f202e00f435c8251214e2c0c0ee84e1023a1b3c2a6846b086203d487785088d6f1adc362912c8d6b1ad43644f8588d606dc7c251af8b6e)) (q (ReplayFast.packedGroup 6 0x59606c800505760b0408483fe81b3001415d82c107fa0594214833723a216648e187af0ad2118432385f30b021e3c14c861901b21e5a0b2c00505820aec1fe85810972129c25a84af0f4610d442291d10b32470c423883f08c2191c2f987f50532186440c80d98ee207bc0b2400583f60af406c8005084a129c25787cf0a2a3be40678bcc866f109c21487aa857b0aec15e8335019e00120fdc2bd000a0aec0fd80cf066907ee1b791cb238e0cdc3cd40d9868607ec06c434383f61efc0db8005014e0af415f884710820d0c237911d107214dc1e2884a8687211c32387bf036e117415f82c1105a11fc29a8c3d17b620620fdc193000903660028479219d02f60d381588177140472a4005817602f4002402785760b043c94021863e3782002d1e101760014106845d0056008401382bb00320b042138429106a1e7477b880f0b620364307859908e21ef4201882f036e03bc0b1883323ae20ac1e2864d1de1036641988370c8e083477b880f055a11743f780d9105e11fc2f981090e663b8c3b885810a6e185206cc45d05760afc1608c3d102e083c86b88030b023e9205ec2bb057a0b0406c80bd03f60dec1a18c6e81b30af416080d90f2a0dd464a840b18f90d0e2058c6883f70aec15e82bf05821da205ec38d06e602f206cc2bb057a0b046fb840b1bc502f615e82bf058231e42058c82817707ec8e391cb017603640158021004e00641a180bd0f390d0e1a1843508f61e221a1c47b0f81036615e90cb057e0b0420e81a70c6a116c0bc80d916950cde21a882885630f142a0855081b3472c0158021004e006406c84790f3903668e38479017b10d441a40bb800a07ec27282bd219618ec15f82c1083a06b41df81a70c6a116c1a182ad022e472c8e3845d05620aec19b81b5086a212441d83c1068231ac05d871b0df21a0205dc1631d3e110431780d91fe61bcc38580bb017a003a19bc2b105760afc3d587a70f42192c0db816307820d047b68c6b0e461c5432d8441017602f406c83371fe5139615e90cb0c760afc160841d035a0efc0d3863508b60d0c15685ab2396471c22e84e50f121eac3d387a10c9611f41e083410f5e17cc36887370a8a1e3a272c435057a432c31d82bf058210740d683bf034e18d422d91c70f82212441d84e507820d0439186f50d033d443fe436f8866472c8e384310f5507ee25c84a7096a12bc0fd8845104610d462587a283f700140fd884708ba12e425384b5057612bc15f87c30f4606e43eb86e3100e3b8c2c086810f7e11ec239882d107e14ec1b78f088d0306e4323845d057e0b0407990c9107e30f42378819105a05842fa8681141a0e1c57b47d78fea0aec16082970542168440c87bf080603bc54047c383f60aec16087c30f26201a3e1c20d1dee204415f82c1041e206461e8299169507ee01384b50c4a0a8c14d880703f608cc1168b8e8f7b1ef423d847d106d1ef63de84790f851e5615e82bf0582386c2058e088f2716847d247699bce102c6ed44e5837211ec23e8835109e0f047e74343857a0b048e591c71f6a1e5421a8812800b0aec160800504560d0c8e391cb0dc61394312840289cb12e425382bb058216a4201442b8b7217aa1a1c005045612e425383430b8e10ac77186250b5110ae00283f906860084257879303ae12e4115802b044a0aec15e82bf058210ac2e98cfd1ace311c6b58d691ade016c27283011bd2102c3b4442b897208ac01582251aee10ac13588108f2708ac00c8191005604541fc84b91002089c37b87930512211c2c18b8f04ea1f5a400cef91dd915a621487a68687001411584b900560afc1608569068608941138c3d0f2621148968b4a8f2712e4115802b044e0a2415e880107f21e4c5f181fd18ae08dc60d4be39a7208dc652479388161e4c1608237183e07f46534801897208ac015822705120b044008be30816325c0fe8d5a97c70af463f81fd1a9d200615e88010472207662b81fd1a71200620582390f270b0462e81fd1a790d0e00282bd05820d0c3c983f9085608e4400442b857a0b046c8840b1b110d0e0028569103a0fe41a1842b0472311a215c7bf05760afc054842a86870d0c629481d9dc6189442385810f7e08ac22e81b70c8e2074237883f0be6058c1a18af6903b18948f145698ad20014115845d0972129c25a84af032211cc23e8ee30b0220743c988470f4620fc3238f5d0be6204430c87710d8a3e3414c8818903b12e40158299044d1e4e15e82c10f2608dc400cd69081635ba2b4c005045612e425381350dc63b8c2c086250b5210a42b44793857a0b0465b840b19651b8e015801923d115a6002822b08ba12e401582bf058215a41128227225a30f4423883f05321efc07981b50cb3191c8644569800a0aec2b48d671b0608dc3714569800a15a43df819108f611cc416883f037211f44238659188e08dc60b465987020e347844569826a08ac015801902f203cc08a8caf04e61f5a1a1c203068510ae1ce882c868735d46d0823707f232f2002c6590f26064421588010482001462982031b41001632c8793032210ac400881d096a12bc08684a709721e8c21a82410576312421984cf0ad2157c2c48e7d0eae00141a1481d8f2619640c8845d08562004086824101de471c5f1881d0f8210d43c4481da38e0af41608fb51ab2313c01084af052e) (ReplayFast.packedGroup 6 0x62604b81888f733f647db8c3c879306dc7a940ff899e16248a8875d079239b2056c0ff01591ede05780d08ecf119c8de46e98dd2449a048c031012113be2778fb0800b00143b347b5800a46b2301c0050c050d6e002835a8dff001437f416f800a05ba3d9c0051ea91ebe00291408f570014620458f800a163a3d3c0051e7d1bb600286ec8f47001489a47a1800a44ba3cec0051e8d1e6e0028a208f2f00147e94795800a3f52085c005021502d600280b48f270014749478f800a3da2348c0050d2117ee00285fa8f1b00147254789800a39223c1c0051c9900b6002802c897b001425e477b94fe156a2bcc57908920f9a3bbc0051cca14ac8d6476984761d1c3388ec8871700ec165838b16111d8e1a586148e6f16dc399c5a10bd51c7e38f8827084e208238fc431084a210a38dc4cb0f05053e0a780cf037606f48be81ff0e36076c0f291648e3706ec0de8bd903b22f2a0a7c1bb037a053c0ff8203186a0764612414f837a053c0dd81bd19f607f4619471581120b5a387c0cf07451be661481dd18c51a060db86808afb12942be44938372124a37ac1b91d35077e0ef8b7a8de717fc8954343884a0d0a371c0e713e118b62ff862c8da3131c8cd46cf82463d6a364c1290d9d1afe04c8f9a86b3151c1ac46899ece101a341c1b71de11a063238d9a8afb12b42be467988ca4322334c26b2035196e3238f2c8cb3191c7e244158c961052319c1b51c8d186e13b901e8c2b03141dd45dd88ca3e622d8c1bf037647922b4c1bf03763bb22a2cdeb231912463c58eed0f910ea62cc85ee86670b3c19942ad9a2607746eb42ab9852076c5d9414f83b245ea0a3c45d1e75041e23d811121bd005e3e282ad0f1a005c3f48119029e041c3f581bb04da0aac0e087e705460a843ff87b50b420ea468a80ef08d6051a155c01709221fa200bc2ad0f1a06fc0dd8ba70fe6046c08387eb005206f400b91e504be09743fd85ab0c7606b421782ab0ffe0a9415187b5022a1f9c0b080f304ee3c4c0fe8ca285571fec0a781070fd617d432187f90a6a0ab43c681070fd60aac3bb87710e1e1ccc84e854105b20ef43f842ad837e06ec1568eed0fd10ab608387eb055a1f9c15187ff05421ed42a28fd1095206ec25881bd0f8a1fe429b917d019e02248bd87ed0a2a09342818d2e8a8b041c3f582ad0fce0a8c3ff85f5029e1b143b887f90a6b191429b861689231fec0de826f0ff21c142808d4103fe375a0a7c491029e0a843da414f829e1ffc15184918fce0ab60e087c4829f041c3f5814f055a1e340da849101de11ac77a86870ef20e343fc44918b02041c3f583a9837e06ec8f282490fd21f9c134820f01e632ba156c60f0b020ab21c6c6451fc50ab608381790552060e0df8182829f16040df87fb0b061f9c0a7878d03070434124414f88d61f140da87fb0c86041c3f581bf037609e40c1814f0fd22e9c3f98249023644920a7c1070fd61fec32181b503060ab40a741838bea058433b86790d8a3a8c3ad8f490306080430d4147836a051c77a42ad895206ec25885131a21041e14b87e705321ed408387f702c60a6c3ff8465071a1e347cc868905590e363f3829b0ffe0a643da81070fee0ea42c085830ff60e3415643a985361ffc14c87b5020e1fdc19b8f8301de057404487f9079a1fb21c6c6bf0d1206fc0dd91e50bd61fa42d585b7052e1fcc3f38a35023e3e52156c1070fee17cc3238463036e1cbc3bd871f092218647308581055a1fec76e82970fcd0ab619f81bf037606f48ed91e50bd60a543f485ab0c7606a4156863307760ea43f8410782ea0e32056c005020e3d047ea80ad01a113e621a85dc834307bc2a181a10aa5139653083c5213d138e26983171d0912e644e8537114110fe27084c7087d110601f8440896b16d427c44af807e035c220d08505950ed65788441076a0c4c1808c00894f11fc0744441876a2fdc1838bf8876b0c3c190831b1bb90e360df81bd0c160a521bac46b0c350dbe73b8dce868715141da42c1a29a2fca15fc5b904c50af6323848e857707042ad428583723c5a0fdc3c5239d05962318e8e81b31924271402b97622ef2013c27304f2156a00cc54301f900168ef802b057600641608005004e472c1fe83ff01b2091c08a40d9800a009c8e382a52399009e0fd816501b2001425c84a705760b0421380270f820ff41ff80ef021a156c2d49067109228d434186b90ffa12e401587e11df20a1440981250dee0972142c26721d5009e0b280d9000a12e401582bb057e0b0414280270f661ee43db8ef913b21eec11282670392343c67e8d071a160dc46824285850a001416082bb07fa16041ff80ef066e118c0b186691d461c9415e81b7109a46641e291d710790cde23181b70cb10af600291c4850b05940028337057a0a14323859921f20aa219bc00522050a1615e859905090af601380d8850b07ec06c800505760afc16083ff066e30f47c08453057a11140af85f108d63bdc406881f102a083c08f85b10fca0a1413390c10d910cde0fd842501b2312c41242bd81de160415f82c1187a3e04229844502be17c477b86690cfe1a1c36287790c32203440f8f8b102907ee0b280d9000a0aec15f82c10f7e0ff41ff858101de043440381b703f61664423846b0c8e432441f8c3d103211148698ef7041e20420fdc7631045))) (q (q (ReplayFast.packedGroup 6 0x247e241910891db18f40d782630bd616841f983fb1261218631e81af04c6120c09a87110bd63f5c2d083f307f63904430892d11da076457f4861890612044f082690852285234ac5d5107611740d78483035618f40ac87111fae1a540a0891f028a2a94067819513b22ba234ac5d508ba06ac31e8483035e05643888fd7090221840ca80b302f5175646c883b16d22c1c4f68b9d15da08dc01e81d909061204266914f0d2a1a6c34f8673224e09345999077171a035c2ea80f902fa200c0678ad093db03bc46c8b0710762da431e81af04c605ec1b381d912662e7c11c84d1102e0b6c5ac492d87e60fec720892c93b30c1c02c49938c7a1cca49ec1b1035e06ac5a3893387f6390449449319c8223b631e81af04c605ec1b3892d16a223b4595492d89060c0457e8b2916ae0934116840b139d24a60bd836716b223b4599491f96d2050457248ed89a608b440b4803836206bc0d5880291b313b44258514919f08dc576484b89aa212a185c84706162ad2427d07716cd2136022811486170c2c5c1484b88ba129426b853c909313b428a4847861e0c1c55848458692418a421c4830902121400d801d108323641b2483f88ba18e43138058907b2924231891e907320e45a8483b890612147b94839860e2d52403cb8306460c24403483794022e72403c807156920d671f8483090a2d645a883251f662ab2419ca4114a120be2308902905b00fc756482b8462205a414cb93104e2dba07dc03f01f63b1c163482788163a1a407c45d0a7a15740bd8367173e159c5ac405980b2118c230892685b718e422e862702f60b3c16d8af307e22e4c5ce840b104e203a16dc17b059e18e422e862705b62bd45cf83f1101e2e54205882788c2120c2408a490866421c08488e085b705ec1678481090a184c4078aed07e2209c16d83d586d63f6c1ea482782f60b3c241848514fa2c84527480f82f60b3c241848110522a342318487101e24f441388e6905305ec1678481084a294c243842908c62324493882782122ba2412c17b08ba172c1cc482389061204596907716e9208656480cf155d207e21a85889033120c2408b3920ee2e4a40bd08f1d5641b240ac45d0801204e1848e80902313fc28189068e8b2aa43a28b28901f10a42198a4e900f3b6c5b44803968e2ad409e8aec900341b42698eab211d1ffe0e38f6a8c9f2cb459783a71655077e001805703be1d122fbc03d22d1159e2678f05211d158e598840b165510ee0f2807a817716b432480ba87ab0f545c8820315250f5656b8acf03fe10e456543a187e60dae5bb843917190676028804282ff2664230899282f70dac31e848102f603bc0ce81790ffe200c1d088010c9e118c5368fd702fe0f54017417f836e18f42408fd714de109c84a87251d4605fc0b0829b14510f568468518874306740bc88030ffe05ec077836b08ba18e424088010c9e118c53688cf0c9a10a41ea9081100e09dc63a8a6e833b0e840ce441596b22ccc5c6837116ed0e861b58481090a10541d08a5d08c20a94531441586d612041528a74874310540bd80ef06d612042a0864d078a0a9484583a1022210a40dc881107aa44ec1399034882b04240bd43d582360a121d0c567119d06761b5863d09021ffc40185f710023f5c4988427170505ee1b5845d0c7206ac240817b032a1ffc4018801074224bc2a0864d0c4e12041b5892d0c9e200c2c085a50b32201c49884270b5a203c20a85631f5210ec0ce83d4901f09d447f480d837209dc2b143a188ba06ac0bd819509020dac3ff8801074205f4566480386d61204409893308c224b21d0c17b0c562af20bdc3a1054a05ec1b584810ffe200457443a182f62bcc1b58481090a29d429b83a114c505ee22e817b101e426440a880309020dac22e817b101e422c53a8487085220340d7815911a92056408848106d6204c40a8461054224b240ac2a11265204e231846b14e120461b5848121f627ca407c6390c4e04ec152904a900708c4599417b82f612042428ea91006121c5bb4803890212147548b7282f7200c1b58481090a10e45368a5d078a05ec538880d8a6e2e220bdc48106d6120c532845d0c72189c2c085a50b3227b453782a5125a05ec2b182751325200e5c988030c72117431382a52102412c403829b07a608c4598480786d61204851480386d612042428a750a6e298c1e28b8090030f14497846314d91ffe1b58481090a297423189288a7b14f420347fd8906120421c88ec871f01440298042870b157c2b08b5706ef4264594436b870a0dac1c1837716e50dae5be836b17110e1624084851d520e3c56b838517110e3e1c1838f15991fee23c85991dcd112e22591b08b2718ec2a485470b2617aa1bac6450a6e0dd22cfc23d2235164e2cf859309791fe622188dd084e235a221c42908851fde51f8429117d1fd623c90288fe7037c83245bb8b7604ac20e47f19f963dc479847ef8bfe41223f6c5b70bd512460a781bf037612422eec1630bb91fae74c810901791fa66b6823119811f9e0a787d08dd3046408d86e88fcb07bc8a28fca88ef11dc0b58eb280cf01ac03347e18a1e143425e47d78c9a3cca3e7c46704a11f16699822d1a751f0e3d981948f83071c39e84ed00ad1ad635a8f8c8f7f032401645bb88362ea42dd82248f7b000400580f88f77302c6fe83171c49) (ReplayFast.packedGroup 6 0x3ec31e85e90006120c55c81df0ab604343888807118d077e07d863d0bd20fc4077802f00062ae40ef823900b2063c56c41df82f606c40d781ab167e2b145a28b4707261ff45a0403181f618f42f4803100062aac55d82390ba2156c0ef810d1dbd077e07d84830c7a17b43888ab480b305ec16780fb0006117431c8b711716189c1848058833b06545a180fb00060c2441f4035846a3c0a018c0fb000600d40f5817b033a0b3c17e8031056e0d240d7863d0066131c0ef822f038e0144131807b1d06199c5b0874320de24ca117c38900ae014c7418b6083bf03ec001803503d6067417e834902f60d9c0ef8761063a1c3436f85d106d500d60bd819d059e0bf407d800306ce2cf43b0803503d2424436f822f1f7d0dae49b822f8cce40ca0cec0fb0062000c15b819d098e03b403781b1035e120c0d5848102b62ae438888eb168e2e7c23082391fd61bea0cec0ed00de03ec00181af090618f402b81c703c6056c1318711127903b607d863d0bd900c607d863d006217b420a403181de0dac208909901f6000c0bd82fd059e00c459e8b27098a0eca018c17b059e0bf4077836b08224264018806f01f6000c1b380ed0cc6199c33886df0e8a035411780f881db07ac018807b01da067220ac0ef06d6104484c81af00de055401880fb000606c424181ab0e222ccc5a380d5045e03e47bd867316b21d741f78b9f0ac23d5a208c1af00de055407d817b06ce120c31e8815168a077c5ab82cf0bda1c445c6436b835e01bc077815501f6000c31e83d1102a015c0f1841108720dac21d85ed082910ee07d800301de0f4440a805703c605ec1b382fd059e10ec3868b3c887703ec00180d71e0d10560d7806f02aa03ec0018483212e1c445b48311173a2e0c2a788c486d703ec0bd8367090618f45a081df16a60b3c2f6871106d510460d780ef02aa120443c43a188d6118448942db8d622d6a0d2c48901a61374121822481f705ec1b381af090618f424282db05fa0b3c46180fb034a0e8477d8fed028e098c0278411082a0fcc2b186570082367c36a86b10cbe2acc554843b154d197e0f290111279195e5ac8389155a07640a2803300f5158e32f86670d621b7c6cf838916522d5c21dc24d045a2d6a20ac3a1028e11740bd82db059e0ff4421882488231174241848111b10e860d280fb118605ec16d82cf05fa0d9c22e81af090618f42408b6916a20e84027841120ee0ff472082630082367c03086df155e199c809441181f605ec16d82cf16a2230c17e8367035e18f41308410874303ec46183a1082a08b4595441582f60b6c16781a508ba06bc241863d090210521d0c0fb02f60b6c16781a508ba06bc241863d09020e845958415a0ee0ff4720880b04c50e8607d817b05b60b3c5a888c305fa0d9c0d7863d041a09841d04411965608b41d0d03f03b2079457f8f21155d069607d88c302f60b6c16782fd06ce1174241848101d20ffc069801d2132051c5a88ae5165608bc2088b68828f120c242869481f7230c0bd82db059e11740d784830c7a12040d2909904c2051c0ac80e9003a03ec1d08ae3165205041178415049a463c57e43a181f6120c0bd82db059e1174240814701d2034c0d2909911860bf41b383a115be08dc20843a1918608b41d044158906223c4c990ed115d10460a0803f0f5a1b4a1d0c0fb090605ec16d82cf08ba12040a380e901a606bc31e81a52132098446182fd06ce134c81f81d903ca05f456d8f21154905f60a08ee481f7120c0bd82db059e1174240814701d2034c0d2909911860bf41b38b5916662bb4117803f01f60b1c0be86df15a219d407c80cf1005051e0a3817b05b60b3c83d4147834a2a8c2598add02f6051c16d41a582f60b6c16782fd06ce10445ac8d9f0daa1b840d2840f163a07fc5ce41a588ba0ff41ff817b06ce10545bb83a1088a40340d2441190960b6c22e817b059e0ffc1fe88c30ac610440dd84ed035e18f421d82610ae612f406f82d9066a06ec0bd82cf08ba0184022802d06aa0e6221dc2db08ba05ec16783ff07fa230c2b1841105fa3904790817b06ce10ec5ab8b31156608b40f2903e887710ec5948aad05be051402981e5006640dc385443b82f60d9c0208d9f0daa1b7c380866705be2aa40a28053087510460bd82cf05fa0d9c0d7863d04c62c1457e8e411b3e104457c456388ba05ec16783fd07fe0b6417e8367035e18f40e382631c82195c74386e7104e158c5ab824d03b2449c35086dd058a132c5c946e788ba05ec16783ff07fa18f40d781c704c6390417e836716b22ccc12686e7058a1b5434f88ec8dcf05ec16786e716b1195e22e83fd07fe05ec1b386510daa195c5ac82c50dcf132c5ce46578ca21b5437386570c7a06bc0e382631c820b640bd8367123e158c5948b31058a0b1c24b8e4e923f1bac32e824d11db076489348d9a0ee39041fe48c385b605ec167907b081e218658981ff16991a5627582fa85b70b6c2eac1ab036206bc5a3848716850b6e31e81af11b2098c2ea869511da218416d85eb0b4224b216dc5d511da218434a80ef0c7a06bc46c826308ba120c388810d125a2e9416d853c90c320ec46c85d50d2a218431e88c31fae1462461c48100b204244618461119123b634a85d50c7a06bc46c82631076120457f81d9123e17ac2d088ed1c822cac1168fd713c1)) (q (ReplayFast.packedGroup 6 0xdc61e08b8a8363129428941ab8852277a0d2c4270ab5055617e8325061e0c84001883b16c901de0d881af090606ac31e8aab034a03bc0aa807705fa2d1c388830f0bda20ec59f4077835e069455581b1035601dc2098b4680ef00cc0698371167a01dc331867106ee41045a2437780620fa41414077806604ec7df805300ed0dc606980310506134c7878b4507d642645a78035164d06960d28ae086d700cc0ed876a834b06bc0ad803105062aac0698483090a0fe41fb81a5167a0bf47f781db1f3a2bea01ac4cf006906960d881af090606ac31e85eb03490d160a2880285ab0cf438842b781a62ab473e8aba847742645884235890612045549077156508be17e821d000620ec557831b16a107ae01981eb1f8d087617e8319106907ae758813a83bf00c41fa828282f70fe4552414780620a0c1fa8b58827700cc02881db00f503b684c8b3a81a7034c5a680d301da07fc58940ed81a604ec5a7823d15c203b4593822b035e18f41448f890e32098c25981f48277034c0768b27045606bc31e85730276015c0e3826304460a24430413b81a603b4593822b00620a0c26a813b0c4a195209dc0d30902120c0768b2720ee2d1402c8ae1035606c40d78b4700620a0c31c863d090a171c1fa8fd7167a00fc09d8fed167e0c047e386d50ca2209c57d87c112c904ee269803105061204555841306363ffc25786db02f21c4c23f8ed906ce42447df40ed8462034c0768ae081f700447bb40ed80620a0c1fc80d304662d3a069c0fb119e03b402c8031050603b41f5814701a6076411b8483090a04ec77d8aeb08162b920a3c0ed01a6099c13981af090618f40a381c704c601640ac88aa828f03b42c080d304e600c414181af0906120424280fb02b2189447088d711ce17cc32386190ee23a9c791888881f70164076c0d304ea099c0d784830c7a120424280fb01de17ac076814714f62a2c50f893b04c628d40e3867f1d4e3c8c4e3414781f6034c018828303d60fb411c81d9172a102c49b40ed8062064414140d3828e03ec0bd8031050603b411c8b0f126e07ac1fb8b6109a6010418082cb0dbe199c3818abb01a61264592417b845a08e459d4147846e120c242863d035e051c1318efb00620a0c1f58581090205ec1fc815915da2bac572840b1352266c4d1887703720cdc2f98901122e11ec4c8417b80621894141414781da015c018828307d606bc241848500b2056409d8efb1e4208dc5768aeb15ca2a94205814510ed04ee11b8ada81db08ac0188283035e18f40e3826301da03ec1f58237045a0adc5768aeb15be15cc11283f5003a2b8c0a384d300822b94180903b104d03ee11b823915e903b631e81af038e098c02c822d045608e459d8f8905122c94069c1ff1755016601883f9050500c60d784830c7a03ec018813b01da016402b81c704c6034c2ea826904e609dc50f84291279034e09d805907f603ec02b800302f60d9c0698b3d098e077440b40d38c7a06bc07d805900ae071c131813b01da000c0f0893d0bae091c2ad405981da00c409a817b08ba120c0ef805901a60ff4167871103d708e45cf40d381f604ec0ef8059045a08ac077802f006204d484c80e120ca2b0a02cc1df08ba034c5a783fd046601620efc0fb00062ae40bd836708ba077c0698b4f167a14f42ae856683bf04ec07680fb00062ae42ad8111098e00c409a834908ba06bc24181df0a7a203c256855d043a1c4417e81eb20de0eac77e81d683d703ec00184c702f60d9c3a0873f0dba1d1c1628f5716c1077e07680fb006204d4001817b090612041678711100e20ca09dc031026a03ec001817b08ba0adc09d814103be205484c8407173e200c86f8b3305aa08ec06a856123461d5c3588215049a2b541d541df806203ec15b813b028218f40d78057038e098c00181e1069205ec1b38481098e122c11b8697102e194c5ac82cf07de201c1ea850b04e2285a09dc0fb056e000c0bd836708ba034c59e84c507fe101c84c8057164e077441540d382f60b3c018813501f606c40d78483035618f42f681a4806303ec0bd81b1035e120c0d5863d01a604ec0778031059e17b40ac81a58e222d1a018c0d301f6000c018805703ba04ec38b8b2701de12042419077068904ee069863d035e03ec0188057038e098c00184c7069205ec1b382b7005e0fec1f98e41158a2cf45a28b270566423c1b8856b0daa10f45a040d38c7a06bc07d803100ae071c131800303ba0d240bd836701a60adc07683fb1c8224a42eb813b0ab608b45948041174104ee01884810b4a043484d40d38c7a06bc07d803100ae071c131800303ba131c24582371ff21a6c0698673027613742b981a4806303ec00184c702f60d9c22e803103d6079c0ef80ef046e1c5c202881706ed077e0f5803101f611742418481056e08bc11c822d03be2cea117c0fb000607ac0f380310c7a17a4263817b06ce120440b8b610ba2156c086811110ca118c47541eb806203ec00184c702f60d9c59e8b4f211e1b6c3a381eb164e08cc2b08ab90b1107ae22e90a083bf41dc1fe419d84821fca02cd099164d00c60bd845d03560b3c018905503be016459f80cf0339016607d81df056e05ec167803120aa000c26381e7046e1b4438b8ff90d361a6406b86730e8e03dc0bc80590ba21634309881883bf05ec167803120aa) (ReplayFast.packedGroup 6 0x140421f804300ae0e9c5d582e501fe002424e8508845f016401b821d0586014c24283a714be033c1ce421d806e01641bf836916fa086601b805907020dfc16e8ad6841b00c41418b9f07d62e320efc0370b0206bc0698b6900ee2d9c84c8b2b0ac200d421a9150835f00dc02c8053090612140d7414780b200dc0298483090a051c0d7c2fd05fe0c4c7d98b6882f715cc82c4147846a00da03bc03701de0b0c7b14059970601dc02c840b170201dc02c80370602034c018828307d60fb484c8b8b165e2ba42b08035085e454203bc0770006010c01b8319006e034c0ee8fee80ef014c2428fed16c9016603b805916e6103c16e8acd03fa2c6203bc0d3090618f424289f50e66120c24280d313ea06bc7f3814680b300dc18080310506120c24083af075a01640ef821d00ee40a43fa847b0562191c0bd8d8d0e461cbc36282b711ca23842f9822f035e120c31e8261041a08647e888b4856f06dc0d784830c7a120421a8a8b02c61a2c50f8261041a08647e88a2e85632a4421a88e6845f2db44554077806e0c0403b821d80a6034c241855b13be022453f41df806e0c0402c80d300620a0c241863d132627ac23d84791222280c2f585811d6a27fa03bc1af1fcd016601b80d3035e120c2408373068229244fe8059151601dc7f388e080ef120c24080d313fa00c431e81b90b42179c27d82b115110166241848100a610d404488e0806f01dc018828303be0e5c1ea807700620a0c02981af090600dc19883f700b20564388405980b218f42f541e18bd6146201bc1e1006e077c03b80590c7a121400185e70b9e0b3c7cf41e183c200dc03b80310506077c1c8805320aa0164241848516e22eac5bf830708160e9c51f83310006153c53c41e180ee00c414183e900ee00c414181df072e0ec207cc203159d00de03b81df00b22e2c5c48b83099200dc1bb8b80806f016403b8b8b0abe00c41418397159a014c82a8b6508160fdc57480d7006e03e41ed41df80ee014c82a8059090618f459b80030bce077c0f08b8b16ca2e2410e8b81061a173c261840b05ce29a210ec37700ed07860ef807700a62cdc02c863d0bce000c24281e10a9e2eac2e78e0a83c3077c03b8053166e016431e85e700064154241848520ba427c2e78b7117560f645bf8fdb11d22c2c2058b9483bf01dc0298b37000641542428b69173a2e0c2a783d916ee103c7ed8b1d04022b420aac2971e3501de5ac8077090a120c02982fd1f6620e203bc059090618f403b81550bd61c420eac4ad094a14520aac05916c207540aa4157884e277a0aac05901a606bc31e85eb03c101de02c863d0bd6014c06981af090a01dc7f68b5116aa055c0aa81df084e07867f3855a83bf01645b08483090a29ec0eac5d3167905561d38b53081e0b740aa415796aa00c41418483028e0f041d3902916a60e540ab4155958e2c541008b5e828f120c24287f880ef01645b0838501a6120c24280030986173c2c487590ca6211484680770886237203bc3c516a9016603b814703be2cf40188283090605541fc8ae302820164001805703c242ba02cc1df00b22b1c16e8b5300620a0c1f58b5700a6120c2428fed16a207545aa41558b42077c02c8ac705ba2d4c018828307d62d5c02980d3090618f42428ae70ab617b47f68b51081627d41d38b5480b300c414183eb03be2d5c02980d3090612141fc814715c601dc0aa80590b423fb45a88b3d0816050444c417b90be10d449d4155828e00c414183eb03be2d5c242805302aa3fb45a8840b090601dc5aa83f915c6029c59e814111ae0e9c5a9815796be103c61b41558906051c03b871105fa077c018828307f22b8c069800300ae0d2459e85d70bed01de018828307f206bc0ac405983be2d64001821d0692015c06985c70bed014e018828300a601641178aac80b3014c55a807700620a0c16180591576174c0aa83ed02ad0166020805300ee2ad402c80d300620a0c1f58ab31f8e1b7c33a8a5b02f508be1fa8053156a01641178aba846b034c7f7415580a62aec02c8ab30abe08d202cc2fd00a606bc241863d02b62ad438882b70bd9014e18583450c7a01dc02c85eb035e056c0f280d3090605140aa87111fde014c1678b60868b18f403b80590bd606bc0ad81e501a600c41418483090a0c2c0a2815520523fbc0298b6107ee0eac1b888d680a701dc0f280d31fde00c414184d11d060dac005838f00a63fe400183890b960fdc572430b80b201dc0f2803301a600c41418b9f061613447f781c516b21a6c1fb8673068a2bb43de8e8280b30164018828306160fd403b81e501a63fbc5ac805980620a0c1f5807703ca00cc069815500b20fd47f780d316ae104457186630ce2296a208c5850e060e2216ec0310506120424282dc880b0e9c1e743d595a2080c5ce430b85fa0c2c403800286170bf441d830b16d10ade17e83d4846b2ab402082b682af16040ab822f155a0104552840307a208d42b08035086a0ada117c4d101a600c414183f707d22a94559803d0abe035c07c83db08162abc55385cb00060d242e787ff1e9903e606b855f01a61c2c38086750eae207c07c415780620a0c0d784830c7a0bf41178aad07ee055c38885e707ab20ec4238aae845f0b0c180822e8757034c018828307d20fd45ca8af501ae102c019813f01f224dc33686610275))))) (q (q (q (ReplayFast.packedGroup 6 0x42a2111c3d3044604a41d743d98f1205621ebd0310ab50f560b78456871f0f341c743af857e098c2748510871f0f0c50e433f89a200f483a43318dfe106a0abc1570ab500be3da802e859716bc19f42b9809e26142198876809f10942148870800b0cc47f68005009e01841d783f507d20fdc59b83970722017c16583d508de007400d847b02ee0f5c1ec83dd071e0ae463e84c119210e3e66a8d1f1c32387c1c78e0885730f6c04782b90982102c66e8e2f0072035c2af8df487bb3fb41988e1b1c42384418383a701021fda1ecc3d903fe080c1478c3e87b30f640ff8203051e30ea1ecc3d909820f6e14783ac87b30a3c50443d7851e45d21eac07700090ece64582031c490ec60728224875f00141d7807686e30dc41e18371079a27da1d7c4d7066214542558005019e006c59b839f06ca114407c43ad875a31f40fe8d4c875b07fc1018c38875714a41b2438f860e102c06b855f2042209a0abc43102ad0e263ca802d07ce02bc1a3c16f06a60292002c331068e146400284e90bd50e160e0910883c3465411e82311b3100160f0834709da139c2588331008e022c7f68b3707f60fd40ac80050f110de63f48237045a32d21b9c35308a9001605784b1073e00141b9917486ef08c411b8d7086e7282417f8373060e20740ec8cf71a3a0804615437383820dc64f183c513b9078619881e10b4214620f0c331068e13a40f0436b88d61184490434982e205b401643478662135c28a434589ae0cc487491a48597464c03f82ca868302841b143039c1a0c0a19fc1c904de396a185c79501a1081e092803682eb150c1034005819a028c2068005011601dc0ba81f885ff0bfc1e691a5236d0bfe4c483c3234a2672173c6ff0bc50b961ef90fe85bb0f7c2378fd8859b058c32284651f2e1ce478e42cb89ae0cc428b42c7824e056215bc06900ca00da159c4d307650ac602280dc850716e42f4423b8bea3e1211ad04d147214ec52b422f806e1ecc06e40678c7613cc30a82f68007000c033421d800613ba10cc0030eed085e0018f9081bb000c06e421580062c7a04ec003013908360018b9683bf000c8c841cb8006443a0d9c0030ae906be001856c82fb000c8cb4147800639ba07fc0031531030e00180c281f3000c5b140ed80061802072c0030af5036e001879281ab000c07240d380061e3a03bc0031d390166001873c80af000c2fd405380063992021c00301b500fe0018640806f000c0d94035957e0562018c0030aea3fc2017c7af0bd5003600185270eed00262e98e7c8007000c004862b0012080c0d78b9d006e01640048381040600ec2698e790daa1944018828307da12140298003001200bc7f6882913a62c32004c009019e014a004cad7006e010426980310506000c55e83ed159e016416180d309020dfc16686db03fe1d1c56083f90322103c56c839d07ba458a001c003081e0b74591849f15ad000e01b805900060dfc1b48b7c800700dc00681af007e034c16386df0cea000c5bb8a5b1681000e0698037007e00340d782c70dbe19d4242805300063fb401a8a5b167e00dc006803f035e0b1c36a87010dc2194402c840b074e00248394035806e00fc0d782c70daa1944001848500a63fb402c8b6900aa274c583400d806a121402980031fda06bc01b803f00b2034c0188283008601dc2658ebf0daa1b8406a805707d62d9c5ba83a70a3e0d1c006820d02fa2d1202bc0d5006e00fc0d7805900ee3afc36a803500862dfc5ca805701d9035603b8035067e0b7410e82dd00ee00c414183eb01f101de01a803105062eac1f58b9280af035402c8035090a014c0018fed16e20e9c0d780d30ca21ac4370805500122c3c02b82148013127424d800880af092c790404380b200dc018828306fe0da410c8bab07d62dd201ac059006e015c021837f06d2086401a882280af160403b40438086206401ac037099e06bc01f82cb0db61d1c36f86750daa1ac40698561006a0354390821722a2162c21a8680808700dc26781af007e0b2c36a86e1090a014c0018fed0906120410180570086148407f814705ba41e20a3c0590906120441190270c9e0e9c42740ff806e133c0d7803f05961b6c3a386d50d62000c27d81470566034c2b0803501aa1a8c8a8858b0d26190c0e587728087080c01b84cf035e00fc16586db0e8e1b7c33a86d50d62034c01880430ac200d406a8721042e162c0da89bc8087015c01b84cf035e00fc16586db0e8e1b543708651090a014c0018fed00b2034c021840f1046147c07f858b0936077c1d38009868e002417240ff80ae080c01b84cf035e00fc16580430dae1bf429b848500a6000c7f681af00b201bc2078823080a208202bc037099e06bc01f82cb0db61d1c36f86750daa1c0400184fb028e014c03780d301ae157c73591631e1e1da48399151036a18443c0404384762c6a001c1470006077402182dd067e015c07f8bab043b2b64100837881ff000c02b804305ba103c03b80ff0b9e20da07fc059006e00fc001821d07ae1b5c32984c5069206bc069850701fe153c2b088188087016401b803f000608741eb86d70ca613141a481af00862df42a78507046a015c1174235800607740a3422f953e2dfa021c003028e08bc0ee8042845f08bc02c8037007e000c10e83d70dae194c36a86510692051c0d780d30a9e) (q (ReplayFast.packedGroup 6 0x17bc31388390bd605f42db88350aca1ff4419917d0a6e12e42168a02907317bc2ae91db0c4e17ac0be85b70aca0ae4139826722fa20de4568537116120d64e6889304da2562419c43310d520ae81a8fae90531c448ac83d70dde1fe601382750ff10ec61d88e8d01be1002413d159104b07041eb44478806111c20348239b2608c46704821a18a0ac210ec21d05f1207e31f80f312391dbe67282311b2d0df63b7837d16d638041c38c728b3f2d241bf859e903b323c1018e2a90330f1444b46bb8a861aea10ecec504390816054820485d70bac1a684bc902f0ee48d285471181205605b873f2009204631080f88a0f02dc04a8196888302dc2208506901f1684203416781ce059a403c4a11e1511ce2ad84730ab62554138886a8f6f039c016461f8c3e03e20cac79f10e505ae0b5819488e709e43db419588e60652401c95904ee21c23ffc4290cb221423fec89d085227fa0d5c1ab1125039e07380e3006d155e2ad855712b214044f145578a0a155a227c44f1aca265427f899686c7115c1b147f984ce22ba3fbc02704d225ca3d4c5ef0aba1ea2292d0e5035d115e29284568c7f45bc31f83c311b50536079814c8feb46048d247f3878e28623f4c9e9078a27ba3eac95d078a258a1e0c3c113ed1f4e35180048f8310a44af47bd82fa12ba3ddc87710de442c43647b981be41f23dbc26f111d1ece3d79136847726344bb823b11f91eb625584a30a291eae12486298c521a223ccc79920b91ea619791a48f4f14c41ce41b1895a06c22bfc7af0afd159e2b085668f330f143fc47979022250c28289048f2709bc13c88571156228c45884270d011e3e3cd83bc889f260451d850114710e6e22784490735181e762805881230c6c048457d81821eda1b9c4b30af90d160db8e5285cb181c1724005868a00120b9c17306e51e3619791a88f0304ac4f34343868643423bbc6491e510c9e1e683268ee7009c85c476b88d2352a20ac36708291da65778dfd19320e04712436986d20dfc87743699b760da46e140939a52387470a8e250126357a3aec249200e100a3acc403080e11cc1f3448989123f82330c66107391d5e1ce836508de0e8a371c6e30491114e379847107e6114a130c261037609723a2d0db0f550d0e3d4843508621e6200bc5751cba0d0c00b41df83be1c421a1c7cb0f921f4c1a187d48b77276c51d8a27147a03d450840e98b7600fa06ac3ff01aa03a22bcc579080d18e631c84250866233231cc6391179127624e803e8e7f012481e473d814214ba1afc0a106bd1ce615b81d28e6745e40f48d268e5f02cc068409780960e5c04b416d82da1e5a390c0af0ae91c2e0ee8d128e073ae45f446fd87c60f84016835509791bc66e681e917d91b9e821833a8dcb07940ec8bd08dc301640e84529843a1322225c4b50f6906ce01f81b3089614a21b5c36b124e118c52946db931a11ac47e46d9834e02943c6445f88be11a4481434182de0d0236bc1e91ba5030e3238ed6816b02cc899880901a2030c05a44ef90123aec27746d3935210a443f440b80ee102a368c33b222d0c0e3d1913280430c0c0108e131bbe0c246fd4021a30a0c1c01046b1946e109c51d41df83be464c25e46a3808e467a1f1c12b07c51a8668281dd1b591a5e14a82a88d17131c742467f805a19d602180d5080519ce79b908883ef07dc04f870720150d861c9836087bb010427083dc8ce307fc1018c4487bb07741ee466d8a6245d2330c365089a0e8a32fc0a102de0d9232bc309075915d62ba87a68ca70dfc36c8ebe8c9f0b3c81445238f061e342dd43cf80aa0e9c1e740938a46024c1d386f100a919060f28239207118f60ff8d3a8a5314a43064639885228da315c14f0f9518463c4802d00860562026c04d07ee0e7a304c52b1e3518162e081e5005518060f28c0a86db0db48a445fb840636ba2fbcc5b0bd3080c6e145e783e6110404e45d590e210a44c245cb8512014c12445c592ce21fc13b89b48b8345ec10181ff186916f673d8dce8af315e420145bb89d21712244c2370472337a130c48104c1121624484848b1703cc2ad458981f214521f1c3e3083916161958cbb223915ee30486050fc115d6024815c8adb06bc0d98402831301240c4456b813614ba05ac0c101690b3629b82cc8ac725142358461127d157631d85ea88230c6c208453da20e39d2290c4eb2325147e082802c86271eec28f8bff0626301a28fc31b064237ca288c31b0642369a21ec43d01390a4629582908a17038c1d845098c164112283c1cb016d110600d844089df000c17d429185223c6a26ec34f0775133e08c90088993000c17c44c3856e073a16ec2dd1349110e2218cc88983412c86e44af80b2075a24fce8d0b7512765d185bf097912660c68bc70282302a245ce3d1d5d12266108bad02822eea242cc211765120e62f85cf18c512062e085bd09791196259822888af14a401f445587ea17ba228cf150925110e1188d74851f0a3c0bb443b8876318a220c023026510f614780368877316c18a8c54887334dc6a083151a7510be8558c5a882b395c396418d828a04f46724097812e0632209c5d11ac1024609f8fff08821b7c00586670121104609f86d31d6201f2207c0990a5a07e43dc8364879f1b941e7440b826600da202c0df07610f762628f8687b7032c01b43af80ba) (ReplayFast.packedGroup 6 0x6ac05d807908ba03b4111885f0bde13ec2ae91db04d205f42d38971054a252c47c824f8a860f346d84223835617bc07680bb0382212c0f287ad0c02080c0ff8bbb0e3a2f720d5c0ed017601e414981ab237211744b183cd091a1ca43a7877f0c4a259a0d5c0bb01da06ac14980790446093c43d8581079a2394312887e849f18944554223852620920d5c1ab01da02ec36d88cc81db02ec1098b850b7203b42f54213906a21141338273114903b605d80ed12b221c4134822312d503b60768903017503b605d80ed23b615742f5817d0b6e20d441f85d481db02ec03c80ed03561754438826902a305444b541ab852602ea076c83502a206aa05dc0bb01da45cc05d8e7101da0c0c8ed858881db02ec73885c70c5603b44ac87cd10e2070c0dc824f0bde42f46e6867d170a17b421f84e112d61ebc39d851d0425093e73890e911da476c0a1cdd11fba05f411e80e5044a037c66140ed9ce2458442486f0817703b405d885f01da01e418183f522b502ee07680bb23b615740e088e901fb16dc01f40bb81da01e41818bcd038202ec47440ed81da17542db85eb01da17542db8fd7131a1e044ac80790b220fac1fc8e69044a17c44c440ed81da070442740ed80f2142c5e681c1035602ee1f5841c80f301e405d829f064a209c481807081b30a248ba40718b0201c42ad886b0aae258c32583cd0372124c07e87270c621762038c58100e2036443e826b0dde21b206cc58104ee1dcc3fb85c320e22ea429e8e75079a06e427883d3212a1c94394875b0e9e236407685c480e301c443e887b10ee0f3406c886880e309dc3b987df134e0f340dc864d0236425439187250e523a9c3ad874f11b21714152890701e61144038829b12a2050c4be8543099a14cc0f781750ab243c41278311082d0c9614f832500f2209c8b9429f80f20a7c30dc803004e231c13a8892853f02ec03c88271b9622d414f44f590e206e44c5864b12b239c42c08f75209e0ddc1528654853f25644c58e710b021a4c4c289591316160427a896b1ede14f473a89870caa0f4c231829f11f913d643881b90c961f2c30d84f51cbd1a4e43881b90c961f2c4068f7509eb462405a904e883b39a46f2841b083a13d482d432580f22e9405d8f1909aa204428b41db97de076c68742138d26084c6b88e41042e330c14c904e80f323ac19288c30b8e02ec4888bed0de2373443881b900f219f668689591da642f42f6817d0b6e25ac4c291111f9a1ef435e801d0cfa447c1bb814a80f300cc21f80510e82199403c491191d60c944888fdf0ba92446475832503823f7c0d548eb864a230c05d850b89aa1454276850b11d603e4290c521040607fc0ed82ab0d7e33d2290c2c104061afc5d9450b89aa145427584ed21d223b42ea89591312148483891af0a1616641f9898d0be314dc22143258176230c18191730176230c18185f1064a0c846e045f197e20c7c5f5430391da17c40e0830291db1354874805311af373c10181ff18be1afc69f463d8c7a370a2f8c4d521d2014c27d85f10866160446b48c381760a4c46148e9884a10cc44c430391d223aa149c90311da1b840a784d50bca43a40ea851511d600fc27684eb0c420a4414982350c0a032c1ed80af01621e3c8ae83030f0620fc1b849038dca07940f38c0909aa2122476c1c111d21b84475c4d50a2a13b48be48e98866166425c46e1979a3b4c5c286e091b3236449548cf8a6e1552461c0bb11862564438826912d62e14111c5b909aa43a40ea8515007e13b411148c3918602ec467886b12c606e41e690950e521d3c3bf88dd8b32259a3bfc9630efe2522467c8c30176160446688dd10f60f3446788e590f63ad442888e1853221bc79e886891bb1664455c26903722e1441d89711156252a46cc62f0a6923362c084fb09aa1794874803f0be2233446bc87b079a0a34467c59910fd0a3629b85351d861552111d1e5051a088a466c4d521d2145427582ff076a0fec66c48c381761b6e36d91b90baa21c413486ef12d51b6e36d8825886610947ef88768db746e426a85e521d21454275803f0c421b6c0a2830f064221ec43f85371c1d1b6e17f83b5046e0fec5e140bb8db602ec4578825116b39c43788eef22c1209636d80bb104a22be8ac8dcf22b214646de8dcd22e6153c4c4414384ee050c3b9895111570f34430c543227520a611c8c0c81771b6c28c882910c2009c0e0855b08e6155c449889d09162e641e684b90dde220431388990a8617c405d48618db62184401c8031315218636d8519105221842ad886b12c606e400cc0191291218643085c50eda3b9c152803f0bfe228c43e887b10a221e427f84631c69228e13b8773120e26b432683cd23692186419887d10f614dc24548338ee614dc88246db90661b6c2f791db1ce2162242fc433084a1fb443b46db8db6212c427c7ed0355212e21984250fda226236dc83303821b6a423c4eb0a291b6e8ed8627108e17544c689890a6e375423086db1602261a423d1db0c4e10cc43f887b0a6e10946ea887708c211ac43c8b0110a12116438826912d5210e134896c907f09cc13388a5084a22aa419d1db1066189c2d3c55d0bde13ec8ed883f02fa20d42b286e512ce258c4358949079a14dc2a185a6907f15748ed910502fa070441dc83904d23f2241cc9710a6e25d2419d1db0aba))) (q (q (ReplayFast.packedGroup 6 0xce8ed855d02fa258c43585c705fa259c29b8e3b181612642688033038a1a643a38e3b09a23fbc7f48dfd1b2e0fdc1d8402b80e2003405f80c10b32006405f800d00e203042c084fb04a621ec43f853700560f1411b822d10ea33946cb819d1d75094e2f2822321b6047c11b822d0431047e2f290db0a1a18dc8df85730fc2149c8ba80cb023e09940ce87a31056126210cc50d00a608642bd825303fe32a42228d3484a712642228d96844720ec24c822d1c82365a06ccd97088a067406c40c1a3b615740be80c10536085c0a8c22d04723662060c83b220901c600680bf17da00cc03880c10b8e374426881c50d321d1c0a8860f0b1905464b18967028714dc6e7407180e2030646b8dcf00a6080c0ff8c5f1a7e02648864071a3b615740a1400d80e20064286850f017e00343e3886b12c610a40a2895f0b6e00bc3c08fd709661bbc4b380c112aa089429b8be7049a2f5a006c0710032143c27d80bf001a0a942cc91db0aba17ac0be85b30b6e2f5409b87af0ff621ec42881ab0445003603880190a1a143c27d80bf04a61604006887b10fe054401583cb078a21cc4658874805714dc14686590bea0c42006c50d028a10a401586ef001a2692015c83b093239041168be6801b05145ea86d30a6e126411687b517ce00340ce802a84a7476c2ae85eb02fa16cc2db8bd50da61ebc09b887b0356233c3a9874b0e561d6c6c68f7f10a221e414c810310de21cc233838c826f09a4214896c80e3006405f82fd026e01c443589630b32259c29b8bf31fde04fc6d783fb199101c609b8599003202fc038887b026e143428784fb0b8e0bf443f853717e6054420486ef0182344c09d86630e2610da0a8c5370f16160443b85910f6a06ac14687ff0bea0a644374071826e166421481370032143405f80710fb626942c887b50f021bbc00682250b82419476a81ff088501c609b80190a1e160428680bf00e21bbc0a887e312ea1ed400682c1027e094c029879d13420f1431e42538fc61434287857b0c0625fc35a89ae82a314dc5f9813f19920fe46ea84871b8501c65ea86d30f6a14dc0068bf30b8204fc6648049031e01c406e41378032143c27d80bf23b615742f5817d0b6616dc5ea87af026e21ac43d81ab02a221fc15287fb10a2088e43984690fae14e479241ab87960f144398875069a04620a8c8cf0e9a1d4c35c872b0f76363418141378bd616dc05f87c10bd602fc2db84fb026e0a943fd916d085226944808539079611a42aa8fc3212504de2ae91db02fa054409f81370032143c2f580bf0b6e2f543d785b30b5613ec3698429134a25b429b8223078a06ac4cd4223919e1d343a986b90e56094c6c6820f12020a644bc41ab86b2046475d834d0e7e332205fc6e1017e006411186e50aca02fc00c82230dca14340d542238a1a45842b281ab8856047e2dc811e82a32fd4119823d17c210145e041198f36185205fc6e1035616640e08119003214340d580bf02a209b40e489d1018216644ea853722f902fe0e081ab0bca0064286850f0b621bbc3fe82550c9a16442cc802f097245f40e3822300a61e6c44b80bf1101088e2d8857b0445095608c8141028a00640d585b1053e18dc8df85730fc2149c015905f033a09540ec8bbe853f16c42f2850d0a1e014c2bd802f001a00ac0658b790446059a12ac2b71015088e405801d16f106ae27d811923b615742f5817d0b6e06ac3fe81c904460a9442a81b70ff6225429c846907963c94128422382fa054625c8150839309b421489ce835705f41338273115a06ac15288571106150c1e487fb114d06ae133817d04e622b4458853702a315948be41198232166437081c102a212e408c80190a1e45f425c8591113a1e4403890431b861e3c40c4151823216643708429037204642c081c10032143c28681510dde03048be814f0356282c323853b005e00344f782e505821704502813f016619e448a41aba2fa43cc29b88cb22ba0f144fd41518bca1ff44028a03005e003429b84570582170409f8cc907f20fec0c783990981047e40590e3056e15cc82f41198382476c2ae85ef09f617ac0be85ab0b6e1ff408c888f1132047c0a8829b110206ac44841518c9a12e40a88880823317bc2f585b70ffa16ac8ed855d02fa13ec21489cf02320724501829b137606ac4eb41c982321934214853702a226ea0d5c1ef0d7505462a181c90aa61d5412a40c19bca416c03f40bb9ebe2f3203cc3fb067901c606580c10b8244341488052803302ec0a8807110d606e44ac855b0032258a038c0bb0356186c0a8915900e2146403c887d10f613fc11c8e3880f306ac05d87730c3605448ac807100f2441441985390b8a1e7c1528475114506ae05d88af02a302ec0e083d7116a156c30d850507ae1464076c1e5181101c605d807901da45640a8807112b1054605d80ed22b201e40a8807180e239c48b98ba51e32187c28b4151a2b2117430d898b10e2192c0dc84f51e5e2614393866902a103b605d80ed03820f5c48140ed817601e445a871107d6107428c8bcc817701e407681ab0bde13ec11180bb2372258c22e83cd227a14dc29c8967052711e44ad40bb844606ac2f784fb0aba476c07680bb00f2117442f829302fa0a7a188c86f06070a64428429f90da21ec1e6848d227a20ec14d82a510de21441078c768527) (ReplayFast.packedGroup 6 0x437a0cec4730dde1dea0a1c00d027a156c01581c3113a140400c81431e6e22541e58dc0828700ac00681eb001a2adc09e81c3113a00ac00c82fd0ef6083c0a1819d042d050e44e87910286085e0818894841f227478684b9114237648be84d1083a3ba41e883df09ae226c6d78461059a375441683ed1991070e006813d0ab600ac01384351ce2070c37841eb9ce2070e7749160833b0b3c465847907fe01c41cc83df015e0d920a1c2cf119611e403880b5073202bc05880fb0cbe3df41b2413d838200aa06cc3f106560cc2038c2cf1eb100ce29b8cc88057003400c802b006644a403880d902860a9447b886b05fa3fbc2ad864b0536189431089571e6a1e7c1678bfb1bf237f409e8463040607fc667896118e235241f984530a36103a0b2c29b12ad050e15288f710d60bf47f7855b0c960a6c4ab8f350f3e11e41678df908c61bcc4b040d990d644a42e2855b00f223dc29b81b905fa0a644ab85f51fde030c233879f059e37f203cc5370372192c23586332176030c39485d10c5e44e2038c00d006606ac015801900e221f403c82a501b21bbc11b885110fa21dc0a1829b0c4a08b44378cb902ca470443c41438b2a168c1fd819d045a050a0cec0df0ded050e17e8be51afe07ac67f8ee9067903661528237045a08e414d8d99041e339a03cc5c50a6e160c71d8237045a03646724071806608b400c800d005601c403c8277054a241c07981430536189422291c119c2063623189ac8287241c65c80fb07e60fe414d86211b26365c231820303fe26b46288d3500923ef203cc2a50c9a08e413b8907053625f479a879f08f20b3c1fe8785045a3662038c5c50a6e20cc605818d1e1a01e2019c02b001a0064019896305fa3fbc6d482cf12b614e46e740339ce22fb417e803310fa192c03882a510a20a6c4378f3510e60b3c6d4870d1a1a3ba479b407190f6050c43f4033806601c44d8864b033a0a94482811d1d8211a4231899513560b3c7b785e1134906764d881b91ce226cc86c858309f224146e8845d08c216a42b789aa80e300cc0ce86ef054a070c10b858100e2373410c80f312022034111c54f1b9d086603c8cc2842f0a946e88fdd047a0a6c661820f8e322e1c0d882d10679070e32689a7120e046c079911508d2118c1428997135a0f1428d899e833b01c46e681c31ba23f7411e8cc3033a16f20e1c64d1ce240bc32a8dcf04c20ddc2a78117050900ce0dc8033136225c432581c3054a086408e85811cbd070e4d881b900e226cc111833d126a03d616789948067070c17e864d01ea102401982a50432085c1268581037235c41bb8cc31cbe0fe41f983fb11f2372c6e38da908d246747f940338c9a06e47388033041e088e2c18233047a25d426790a681eb19340dc80f5054a085c10c858104460ddc126c29b2001088e7ba8e5f12d908666e88fdd047a0a6c7c48cc2842f19344b9890701e6400c88a83cb078a118c4cb899f0a3626b207ac64d037239c401980f5041f374432a8dcf06ee397c41c40f58b0608cc11e8975050e26a2038ce710a26235c07c4033828626d2015c00d215e04dc107800d215e1bbc0158071001a42bc00c80c100660a9407a88511e6e42241e4853f0a8232c443a40f5801a03040388137003210d448380f31e6e422429c8469224100ce00680c1005601c409b90af003200cc43e887f10da03d4437829910a211b43394033886a26d429b8dd717e604fc66483f907e60fec6ea841d1b5e119c68984e1063900ae038800d026e42bc00c80c10c9a00ac1528033086a21b442885af053621bc71e86f30a7221e484484630efa11e42a68dd2806721f448381b91e6e422423483cb23323a94849402b818200ac4da8537006602fc2598eeb07c101c60068137215e01c4107c6ef035506be11c8e2e835706ac43e826b10d906ae13b87f6826f156c21a886a80e300640068070817f376411e823319923fdc6ba407180e202fc08fc8111d4102fe03882a5017e422406081038a7203861e58dc2818340b44d840bf88f20b3c31383fd21be038483281150b82004c7cd407183623c3401589b1136a14dc6ec8233047a35d466480df044e0a2402bc19d0b8100ae21a887b10fe160c0154033936226d429b8dd9046608f46ba8405199100ae29b8dd8801b00ac00680bf0066258c43585ef0bda16d446e853703721f1c2c0823f0cb611ac230895b11ee258408187b4806700342f78599006600ac00685ef0b0202fc00c8b85044621ec43f88e507963cdc4394033805600342f780bf003216640198dce8057003405f802b10d610a47ef895e805702fc00685ef0b3200ac2ce85ef0b32160485e8b851fbe17b40d7883b17aa04dc36988770f5e21ec0d588e10ffd00ae00685ef0b3a00aa019cf37105500ae00685ef0b0242f405f8b851fbe17b40d78bd50da61ebc015887b10da21dc0d585370ffe0a6410b886f041e35d2015c00d0bde3f7c05f86d3170a10a44d285371bae2fcc09f8cc91c820fcc1fd8d751b9236bc7f98f1f0ec1003605f801909f6143c286800d00e200ac3e3886b12c606e401985e50182015c29f858f0faa41fa060c03310d6258c4b38537181604f424c87c70b8e0304125811f04f60fcc10c86c105b638ca060c9551c82365c12685651a5100ce8ed89630c9a00cc15288f70c4e0a6c4ab8f350525)) (q (ReplayFast.packedGroup 6 0xd9c10c914b0636060210ccdd91aea159c6d7420f8e7e0254288863f046a370a0f4c50f0a1a083c0f441db801a091c8ed824103b5024600680910065060646285371191050e00682470aba476c01982a7226e05f42db809100921fec22040918b8203dc039c21922f9000e019800d000601cc0c080e080e700cc00180e1001a10cc3378bcd086a08ac123824101ee02445698253028607fc03940f7852e01d6148901521ee390c01f825b0879000e006800300ea2adc14b80f680eb0034001807481fb05f4060c0e7045101d60608203090a07fc76a85a1030e3ff2035c2d1059e39fc0cd400380d600cc00184d507f203f2001c03300d60674006843500ea0244569800304a507ae057825480070a5c21a819d156e01d40f581050222044c382851904ca02bc19a819b005a11bc0bb800284cb1464130d04306690956016833505e201b4176879922b9094e640853714ed067626b83f701fb3ba40cd406b801a1684035819d0aba476c0488429086a10cc019800d00ea03f40faca4f0a6e292a0f5c5c104320a5c0fa406b833a0244019800d020a0444089824103d6083c027c1050222044c0de804f08de094c04c802d066a01ac14783da84a70a5c7d3421984060aaa027c1bd009d083e287855d23b617040a7804f07da321c2978218809f013c1cc41eb886a01d4089850d0a1e10a40f481eb041d08662bf87e0841f0a5c2f581f90b6e3694533853714d507ae04c881483d315748ed85c1029e205404d852f005d06762ae91db006605f40ce41dba37e00cc0cec3f70aca066e8ae848703b501ce5ec8d411a6e351469880731f59060610181ff090a3b540bfc09902c70a5c0f9414387e20b3c09fc41d0e21041e1f8841d2086040e19d871081b305140a080d881ef030410181ff090a1dd476a40e19bae07a45f940d983ce2f12060c4991f810246151800c80eb2fcc03a80730121013e16783fd066a0e8c04d802d05e20bb4027884107ca1f8205cc58d092e161a048cdd9045636bc73e8561048235d2027c4b306a214b41f385c1190e0ff2019c00d00664564060804f017221f404885a51e6e422429c8e3c812300cc05c887d009e03048ab9159001a08ac43f85371e6e42241e584671c7a160475a8851022202442eb8c1119da01f424a80f6812338f46eb8bf31baa332427e83f5012236ba05cc04f006603048ac800d086a040c4da80d90a6e3cdc84480e101721262081d1591e6e422407082a7120d03861e4854312a103660dc8435009e00cc0609159001a26d429b8f3721121f3c3b38bf30e4a18bc09f875b19920dd405cc111120d013e01980c1215e455c8ac800d009e21f405c85d301b2169407090890a72040a070c5a504560b3c23c81072046214443c84631fde380a06cc87d0ba60304857915910fe14dc07080d92112040e1e58e2e81c321fc3828ab709aa144c37f84eb08363e8c1e8887905420b3442840d9859e0d9c29b864d1826041c8118e0710a221e40db84110cf102e60278033018242bc8ab9159001a02e406c8103211103662d2822b059e11e4083902310a2036443c40b98066013c060915722b20034115887f0a6e02e4070908881730b3c0ce404f89f600cc06090af22ae456400684350372013c0a281410172050c844853907962f1c2aa81110ea6241c39584692331050e2d2822b059e11e40839023120e26b42318fef17f902e611589b50a6e2f1c088890708d6303c7f783f717fd013e21a80330e0a2adc06090af22ae4564006804f0172169411582cf08f2041c8118907135a03662318fef1b55013e3828ab7136a14dc02740b9a11214e4027c22b17e604fc6648fef1b5e135c06c4033801a19bc00680b90066013c0c0800d017200cc0bf40b990f6168421482168067003415180b9206a0bf401985c7001a08ac0a188730796301c03e86630d8609f20a1c145180e08641e587e6817313ec006814310fe0b3c29b833502c60b6443a85fd078a150405c819b0aa21cbc2358850828700cc21481450282003416781eb066a083c4658143135214dc5e341eb86ce0bf416781ea84330bf4006822b180e065c0e1832b1fde2ffa0f5c22b207e2fe2019c00d0cde0034019804f02fe060639b887682ff10cc39b85d48067143c0198181065605fc43d810310e505fe006842902fe040c3ed89a505a2070c8d7807f06b626741f491331d52385c4d5417f932a45b43e885b7235e070c89b8fa307d245dc0bf8dbe830300cc0068335030207ac081887a83d70cd417e822b085207ac4d285b705d244dc0cb8faf1b8507ae29c819c830326548b685b7030244dc4154033859e00341b382fd045600cc43d816310ea0f140f54163866a1a340a188510b42203c23c846f080621fc43c83d1059900ce006836705fa08ac019813f02c500ce214836705fa003411581eb0066168410782178fda2692107c5a1078a1fb44cd4033866a232c0a189a5101e11e401989a88287232c5ea814283d740fc6d341c38b2646920cecfef1b5d060617491771b85058e81f8be88287164c30a82ed069e044c28f413d8c9e0cd2015c48318cd00666e081e917d50036006813d0ab600ac0e1889d0a0200640a1847302c61bbc3bd80ec82c7156c44e8649033a1b9477484d50c0212e429c82a5112a1fbc42a889b036e118c0b187a50e4a3a8c0c080ef08f2) (ReplayFast.packedGroup 6 0x1ac006866f00d6000c006801901ee03f48ba401981ca135c035800d0b42476c2c4806b001a000c072801922ea06f409e832b0766070c082401981ca135c035801923b6162403580190aba476c072804b001a0a842f5817d0b6e0b3c2204019803201aa09ec6e522c103b6277833481cb000c00680ed01ee01ac09e836f0bde166c0658247067a03944388989131a14dc24c413d801a03b407b800322ea0034076806b01fb16848ed819d01f903b6001806b0b8e03b400685ef0b3604f40728176827b1ccc5f68dcd1b9e34346d484e110560d9c18e40ed801a000c076817f0dca04f4189822b176a13348a782030d3631c436e81631cf105fe006800301da05dc17e87ad062607fc0bf871d1a9105fe11586e502c620020bbc6e5045605dc6058bfb02c640fa0bbc22b02ee37f48aa8d1882ef1b9411584d3207e058c7428d2882c70d9c151882a820f08ac81f40ed84562fb46e78da901da34348aa8bec81db39c417e83050a2a13ac6d940eba0e20bcc17a84f304c5024e2098d5c80d7000c0359175001a0a5c899809c80d701ac00180cb001a024c07580f7027e0a8c15090430676041a075c00d000601ac065809301d608ac15182a1052e3ff409f8107059e20ac076413f827e07fc8a9413f97ba35741918d50820f2624438898b131a01e447e40ed9c6e302c3458d2881d70cf4072898910e2262c0dc82a3129a26348ec807921862602049c17f06dd01ae55b800300d645d478080d080d701ac26b90d51dd2146435b82fd156e000c006822b009603ac37291a506c21c7407682a11c4a024c1b38506820b0b3c0cb406b8a320bf4001800d045604148ba806b020e1b9409ed17504560a5c0fc8c85207e37f41018c70820f43346d49161207d041628c82fd156e000c006822b0e3a0984081c0ed181634a46fe84e31c4903b60ff8cf922aa2f72075cab701d60dba072d11901ca302418a8bfa81cb0c8c18b8dfa80db01b443840d984da09e450d40cb8de2079c076406d92d609c44c5406b9016006c0b1403383ca07640ff8bca800700cc035800301ca0364065800d00da16942d091ab0e22417419e83f50c9e0b3c29c83cb05423e8471440cb80d600cc5e68de5001a01b42d085a500d6040c19c8711083a0f8c1ef82970542032a081c5a107de107408140e580da003412280e51cea01ac2d083fb05a90396035803300da2f340068de50b420fec1f98339027d01b6035803300da2f32070c8a504de231a065c0e5003605dc15b406d80d617bc0018033001a03dc15182970542038406c82490196095c10d818900da0cf4377871080db072c0dd804b005a01b436840cb83b6401c065841d08061e4c388864f10ca11b447940e1801a01ac12080e11cea1c44083833c81c33794083833909b60382072c1d71d8a12ba070cde50376073c7c981d100d212ac0ef40cb8a6e07a2035c00d0066000c065806b09aa144c27584e91dd206c455b8519048645f412f81db05460a5c29c80f90c1a3e8c09e406b806603840c0917d019606c428c800d052e01ac07290710d92417429c90290c9e1eaa072c2490dc608a407183da80d7032c006803301c21c140d8806b20e2039482e406b8066000c070818100d60034082804901960a8c8be87050a32076c29c853703d6235421a825280d70fdc03541e9906e09bc47941db83b610d41368a2283b723bc13788ac830300cc00180e1012d044e240825e81cb41c4120811322fa097c12e85390a4615f481440e181963ba426b8264819703840018033001a16848ed855d0302092414b80cb01c903f6124855d23b61ef4032806907b60a2c072c0e501f906060bf824123b615740ce91e522fa063c02482a30bd616cc2db844103b607a40c0842511c614dc47341e9886610a40fa41db829e1f84297839500d5067612091bf0ac90626302803281c3003401980030c0a03dc04bd17d012307640f28203175d01ae5e7848703ca07645e9404f898a132c6eb40198b420032001c04f000600cc0068bcd01ee01ac00c80e10582452c18d833d118a14dc2d288c880332f3407b83f500320b02035c00d0066013c001806b0bde2f3407b80e103120b02035c04f0bde00340198bcd01ee0b045e686e70e2210741f480198dae121c00c404f809e0034048806b012e2adc075c2970ee9025e04c910d0d7e172c7fe406b8066025c0ce917d00d6135486a851309d2148401f406b806606748be8097036201ac027800d04920a5c201875d01d641c482e86890a7240a20cec0970a3201ac130409780d6013c00685a10492476c2ae8297080605f4803406b8122000c01984d7012e146486a8ee900d6457416780950415025e04884d70066053c00681db03360fd40c98397012e46848ed819d1bfd076e04884d70066053c027800d09da14540ed85a10492476c2ae852f01ca1f820edc2a1197506762ae91db054e1ecc65d852e8287149c2958052809f013c0198bcd0286000c00680f701c20b040838189a2960c6c19e88c7118a14048bf4143809e19bc006404f801a00cc0488105009e067402485190e0a000c15181eb031e1cfc0c4809b07b609840cd915d07da11fc49c820a809f003404881db0286013c3d6871c809f063c0248099016e091c027414383b602440c7804902860034123855d0482171c001803304560b0408281e9041e)))) (q (q (q (ReplayFast.packedGroup 6 0x5642008121024e049407b81830492401c10f8187071103de09281270bde04d474680f7029e1e240ad8353073d056e0928e8d024e04842f7813507ce12b4768815b02ae05c20adc5ef03c207440ad40f7a21205cc0f080f70279075e2ab81de82b7056c11c81d683d30a2423290be83cb1fa41e583c083bf19c45ef41818a760812002c4d7000905ce8848ce11c6a1c5c6c9417183be0e8409ec1e10aae38e46718eff1b2902fe0f0813d153900d626c83fb07ea057438a80bf016600d205fc17109b20fec0ae8089000a1c540ac8125024e021436783f507de04d405f82430b4a073c0c08173019e19b41cf418183ca075c0f381d91a5502fe0b884d907f6057404480050e2a056409281270242069c36783f507de0b0c09a911f017e396414d8621019e0e7c25781f903d207448ba40bf82b20484092911f02ba049c0d38089010a01bc2c08135100e16a439c8e9703d205cc1b581811bd6024c4b380bf20d107a60ef81e503ae055c0f38ce882e7049c38f8fb902e61e220f2d10903c9075e6b98dd3198a355438b417189b20fec0ae8089000a1c540ac812502420fd42d085990b22447c76981a7019e17b415485b5052a3b841cf4005908e00120b6c17102d902ee76791c903ae02ea0edc38502ad06060ef836b0302076c2b141e599c238c471a882301ae3fea0efc5191046155c71a41d78b7e3eac031834d00cd07460eb81d083b70f3427f83290bbd075e2188427107907460e88a4108c6444a0e8ca51084a2a2a0e5cb030b3e2a720e1c4f305f506ee5d4849e835f324c11e8c1c835735ec68b8df10bb633320c5cd8b0566336a08ac18b0229069623c8406833b17d406141959f1e065453b419b81b601fa0cbc46708d224220cacf8f08d2251a03dc6490c8a251a017c7af0bda1434017400b8cca002c03d418f812e0afa07fc3c701fd03260648f6083133c040fb41818302251c230894081b7069c0d680da830311ac2318a9482ff40ac6e285d30bae38b20bbc0e70441058e1dd83b90a920be20adcd9d19d504fe0d48341077104f618f8a9a82471ee4314411f831601da063c0c7077902de0b780b6823300b406384dc820b26d423589068207109c21a888881ff1fcc1e58a4281fb295c1e28a4681ef11ac47b40ed8c96191c3268a96818f031c3df40eb81ce083205dc0bb083d036e052878281a3181c0e940bf9f7626ca05dc6350c76127205bc60308b502be145825c815b1e9c8ba4097835a1b6204ac79f032a225413a88d2812302443fc8472812711ac4174091835611ca03ec37b1b71012e4c485371319012602c87388067451c631401989ee03aa00bc0e70449000e001800d9d9a000c0ae8017001a17bc7488e410d9e3b4c76582470bda16d40198295003100ce2cc8247055206f43da81f1021500360018ef301a2000c748804b05463b2c26180db1cba003401987dd120e26c44a885750a8602bc1e489968067000c0ae8017001a00cc001815d0092005c006910901763cdc19e80bf07f60fdc71e876d03fe141c69d404b80063bcc06880031d963a4426180db1cba003402587dd120e26c44da857508da02bc4cb404b8006057400b800d009600ce1b7813f00660fec081833d04d625aa025c017001a000c0ae91091e6e0cf441583fb1c7900ce1b7848b03fe024a00cc5990551005e0018ef301a2000c00b815b024e0064779815d1d96063c02580cb00660ef2025c003002e00642c2807d2286012a03ec00d0006005c05785750f62056c09381210032057477984bb01de01f41ca834b0fb20f9c1fe85810b320cdc3f1407d87320eec1fc855c802f000c77980d1000605740c780030d9e056c09386951d2213ec006807d002e02bc58b83b51306262447e89810a821daa03ec00302ba0124367815b024e1a5400c850f066a27e48a18091016d006628c82fd0e0a06c455b800302ba13ec779800d1d2239740ad80430246463c06d80190a7e139c86a84bf09aa135c04b854b015a0cd41db80951e2204d40868225020620a403e86670dbe3fd46f640958a320bf40d884fb026a043405d8095017e241c4cb876b136102fe213826b12d9025616080bf22960da43a8401980063a440ad8123231e036c779815d0086397428c82fd0e0a003406880ad009215d42be80950a0e1a5419a801907f634846de8c051c4a389c0288640803306c40868019044a02ec3e281ff035e02fa072c291007d036e001815d02b6048c77980db01a102ee0d2895e801b02ec0018ecb1d22003476980ff179900ce27584c8801b000c0ad81231d22463c0d68e5d029e00cc765917d001a18142ba80af0136457407683c701ca0a8c11a40ed8c2a0ee427384c881cb07041b8400d82b6048c748918f02ba45f40d680db0019032e2ae84d521d102ee0728033000639740ae80bb019503960198518817704340e08156812f056c093872101d900ce0018e9102b6048c01980cb231e04f2048c3fb035a476c2ae85eb0f5e44cc06d856a8097143c0ad81230a1a39742ba804b096600ba025c09b0232439a019c03300063a4405d40338006056c09181ad1d2205748c7917d0096034406d83f70066066a025d18f22fa04d4025809701b600ca025c2fd00961c0a039c29100d700fc07c854a809745f4068915d01b60dfc160871b00a2459200cc11f1e19003604880728007) (ReplayFast.packedGroup 6 0x1ae06791830a4e45d2026c4d5004a00a43f380cd0b221e3a014c025000a1f4c06680cf06fa1cb402684d513a602b42f2901900d60ef440b84e70a8e00a4065d0db04be15cc25e4029819a13548748547000a102c014802e80d7179426f845700d502b626a81b10e0a144c86a878f09d2137c01f404d800a1f4c067872d06fa009406689d3009a06c405680cb01220a8c150906081971bbc0b384471d7902b602680cf000a1f4c396837d0a321da45a485d3004a02b408483570472156c151811108fd02b602680050fa6033c3b48b490ba6009470580cf000a1f4c39680251cae2822026c0cf000a1f4c396837d004a03342ae91a5009a1f4c33a80a18aba476c3f6817d0815009600287d3019e0e740658125021a020c01280ad000a1f4c06680cf0216028455b91b306ca00dc0118133156e06c4038868909aa3c341218ee90225028608580cb024a009408680ad000a1f4c066850d024e008c1aa80a10f6a102c0918579237d049e0658125021a020c0128087000a1f4c0668aa1075600b402986748217032c092810d0106009404381270215009625b802506c90436002810c824f143c28686fc82172ea40658125021602b40668ab7236600dc09383eb08322adc20680050fa606948c180cf03660a5c04885c0824f2adc38280ad000a1f4c20d86ff09aa100a092c46f021700143e9870e815b001406787d3015a001408580cf0fa60e8c1f68241048e274c115812106ce0e740068531027a0eb435982c50daa1c0440081d9024a0b7c6928203185d04966138d01040233ca090c39d0a621702086d00b0f5a0d92085c0050fa603340678820819700143e980cd019e0ef460189d309ce151c06580870106042426a90d50b4218ec3a28005021600b40de814f0f161f243e38269074639cc80c8bd4821700a43da4109819a021c04180050fa61ea4382867e820306e40a4867b0e4e123c15e864d1365032e06683bd0196146207cc62d1e860aa2003c007147d03a620384030ada11fc22483df01d103ae00283cb11890356002881e813302647b240c7878629e205dce2f0406324a05bc18d120d02263cb88fd124a140449140858f1e03fa040c0eb049100d62e081e703bd00362698eb6800b003406780350fd611ec0068089000a06f40854005806a04240b587eb08f611f40ac8125024200340668081010a0b1c0448005026a0a6415081771fca087405b851903aa1eb43ac860d01f21ed205bce05004208d406a83eb016e42f406380ff06f206ac66e8f0f1c4102de05b85bb06f202ec3b740d58bde02dc0e585ba806b00d405fc0cf000502de2ad8557139a277c4ac89b702ae192c165406784122532018cfd70b32477431d86f3006100d6001808500ce00d40928569040e04040ac403580060224042808100ce00140668037028e1c1c09080d5017e00d40b18531021604340ea878d0f1e0ef426a855c806b00dc0908707039e0bd407f8127037a0a442988415006a117405b84fb0f5a03e478d87b5052e12244ed890f13de093c4dc40b78bde42f42cc859d07d612d405b84a6824f048408587a1021a1eb41ae84470b42166488f8509055104362f78ed30b42166488f8696817f019c00180cd006e1c1c0448085000a0e74298810d1d2a1e2425884a9029e132428a87cb03be02fc504410d800a0e7429880030102021403380cd028e1c1c01b812101aa073c04482f5021a00941aa812703aa1a242d0859d21d204f42e08a0906e20bfc1338a12827b0eb48ba83010d65049e2f790bd089503560338003019a00dc0908707028e02040e78089010a001409a851902a2049c0b1853102161e241ab80d5094e1894307862323ba0a8c2949077004204f40ab81cb0d61049e28c82f5004203fc09381e9082a06ac227818a82a3033401b870701120214002839d0a62049c74a815b0f11049e28c81df0b8245d450485d71f3d04363c484b70ead04060808794817f0c2418a8d46817b076468d406780ce02fc40480890352069c21e810b02da02f4154410b829e1f2c4188a08817b06a40d3843d101202fc0448085010202f428c87ad1fae0d0431d83bb01ef03fc50440bd875220240d381a9087a02fc0448081000a02f408580a10e5a113c0ef40bf901202240d481a7000a3d6421e82a902da053c3e587db079a2822033c1a71fcd0136226835e806b116406a4005809a042400280cf02b900160268ecd011200140848085006a1fac0ac847b0242049416b84a509520f64033829d2159019e0ac81ad0112020405f404d8006033c0018089009a019c01a810d04920b5c2528f5d02b2048414b822880cf000c066800301020214044804d05ae12a430884a50946001401a80bf07e2051c0b683410e3203dc7678067239103de0b18150817f008c2f78159024e0494112815102c614c40eb848903c202fc35880bb87962a3a026c003011200140428081006a01341fb839102b206b40908127024a058c05d8183049207a43d040bb824a049c0908151037e088414487a0809b00d40018089000a17bc169806f01ee054c1f8804d23920b6405d814f0f961f6c3d887dd036e0c9a026c00301ee054c01a8089000a17bc1698081019a013401b41518bde076c2f781510aae0dc4711415182a23f72026c04d0142042c0de815b8e3e45d207bc003011200140428081006a)) (q (ReplayFast.packedGroup 6 0xd1203cc07b004e01fc150826f000a053c06780cd0106021c03c888b10c622dc45681ef1f961f9406886cb11b61a9c04b818111a101e6321826f000a14dc2808079110a21642a185530ea61d2c395875b08d60d142e9861c80f314dc00280791106214c34086ef020501fe13a80051102227403c889080f7009c002886910fa21ec43f8071012201ec03c886e80f7001443f887d10d221ec038886b0b0614dc3c580cd0106021c1a48299006e21440988877036e11ac213823e80f314dc32485430bea01fa038c53705420a5c428811710dd009e013827904ee10d4038807b01ca0a8414b88fb12f601e44bf40e5804e09e413b807112ae0a64013877304f2001413b807100f6171421a807911ed01ee151816480e3009c13b827900e201ec15182a511ed01ee038802704ee09e403d85f50c8603dc3b980e5129103de32185f504f20a8448288f501cb14dc2a1807f83421734072407b800a1714150890880e3009c21a802704f201c4151800d04e2033c0668083010e01ec03f86ef01d309c413c807912e101fe377897480f709fc138827900f61f8c4d989751352254c0688f350b5a150c01689990bf226bc0b7834706a611bc304845880f717d40b0827900f2253c31987871e7101c600280cf004e09e413b89490ee606d409b91d900f2025403885c4804f0014067807b02f2043413f807f004e1dcc4a8854301ee17141e480e881ef183c154407f821a01ec0bc82a300fe26c44a889b50a8614dc3228105034501fe151807b021a09fc0da80cf019a020c043814f04da044403f8a25139603440f78543079229dc04b8a8704120f14357872b01ee04e484a407f810e020c06680cf00f60434151814f04da0444136814f036a14dc03f8117137d01fe08a827f01a201fa08ac5370c8a05e40ca810b17b602a44e1407f8a6e09fc04b807f022a271408bc1ef21f9044613f89c9152e288c7e581ef01a21b2c35386ad03020824539809715050436088810d0ee5044603d8005019a020c04381110ab6024401387dd12fa0d2401b81170262046414d85c4823303cc0da800500de42bc089c1490cf61c9c1a24111822209b414b897c8223044414b8a0e8223044c2a1807b0106021c14b8111079228aa088c0cd05460a5c0688111019e14dc40d81130a8606d404b8a2d022b11ac8ea40978b2e025a068c6c902521cd40684097805a04641a780971669043614b8a3080f701ec0868027052e0a8448c4113852e2702088c297146504364be8299120d01ee03d87dd136225444838543054a26d4322810b054206e43b384610f3e1a444d6407b804e0a8c150807a8217150c29b81a280f700144a1890d237601ec084c5f50a6e079c0d040f7836a0aba074c071132d03962fa86491e9e1d243b885530ba2185a069c1b903f5032e2fa864708c2457c50340699da642f43de40658d1e0194034843c815b001404540a1819a00da04fc3931cc502168389043193d01fe2a08543138901ae01a899480a716042f740318c9a0f147958776804b01bc0014023800a040443f400d8c9a42c2004c4350372474c0a5400180020cbc3c685191b6a13543f64001819a00140128001001a1f9c0118ba90012075431c8dbd1ce20212004c025001a1f9c0438023001214342dc80cf00621ed40a1845713a6063a018c0090856008e012800d0fce002400080050fa6033406780230456014c0358639010e020c03f8675081643d4016816902de08bc01884a680ff001431c850d0f6a050c2e040738086045410a406b804608ac012800d0fce0024066800500fe04ac0dd81a700e613542c8878f00d6402c07f80d306f101ae00485b7004a00343f387e1028601aa039c7ed0011014e000804d819e16f2011c0250002033406780230b8214c41dc81e50bed008e012800d0fce002400080cd019e008c2e0800500e60a5c3f685e6805317ec62a40238b260ef2006c00500021f4c067918a8013000400287d3019e462c00084fb001212847888001019e1704002802520520f8c5d4800909aa2adc06685311e360ee414d91830fa60a5c14c884d01d1002628c8087004a033406780090a2613a40d887050f1e435455b8519000a40a417380ad05dd002628984e921aa0132000c025000a1f4c06780290046027c28c81b1156e025417e89d302aa45d40068005012a08ac8449029204a2ea41f186b314120eb414b82c504521b5412486511d0e014c1d291a705c60b841f68001093600242438d2c80a70014029409f8046009401487e7000a1f4c06691db0aba032c3f68639010e020c2878675005a027c017873d0141027e04f80a08197008c00287d3019a032c2db85b923ce10f433a90f4819717ac011c4d5004a00a43f380cd019e0014011851903622adc28990d5010e1e3c274804d205210842f180ad86b6069c1ae80e50149014e27282790415013607291e68047274c26a802500521f9c06680050bca013402983bd223a1e3c31b84e70a8e43a42b880cb010e020c8d7813f07aa102c011836280a7014c26a802500521f9c06685910f1e01cc01280290bca1f9c0678525015a03dc035c0cf010e1f8422b819a809b00a401280cf009a01ac03980ad07d646ba056c00522da168450481e504e6082a039c5e5028601ca035c04d00a7009401487e7000a1494035805323ce050c3f0900b1f35) (ReplayFast.packedGroup 6 0x9dc17f90bd1f3d001e0048007000a18fc011842d008624740278fb300020a8c01880511f3e03a413c802105fe011c31d91810d510146002863f00a20f341e1838f04da2672028c5a10505008e00480050c7e010c48e81b5009e001c08d800100de014c139827906e23e7c06682a300a203f414b811301de16840114053801245c2021c04f0012001431f8053008645c2029c00901fe02cc0278fb3000a18fc000900b00860bfc886865703bd010e13982a106e1001e0218006809f033c004804f06e2000400285bd00a319bc388404f809e002407f80b30532001480581f30b81013e11580091f66001448e80d5019a0ac402781c10571013e0678009000a18fc000806f029a19dc7538cbf1832013c1848cc6809f07040fe80671305010e1e680c680630f0c1e68a84805f33c4018803719ce33c46778ccb0bde079c2eb89b10a72339c66585d703ce00bc668804f19e22e8427080431941013e017804119a100be01780378002000a017c04f005e2f240238cef19e2337c2a78037015a335c66f8063075e204c669403799de00dc611804f19e200bc5e480470726027c25184a906c2339c04d854f063e28e41c18ceb118229340758783208d013e0178009179100be678803119de00bc678804383fe01946564037840633c2018c203184500be66f83231942078c270805119e23d2c39d87410e861a7c332869d039a04ec37d8269199500b62f98461018500ae096825c804f079c3504017834e10f2007c003001300240138017000a033c00082fd005a1a8c0158d751b6e0ad4689805b1b8631946eb85c1055a131c01c85311b76023c02a86eb0cba1a74007912704220712015c02d004e005c06780010406318c62d86f90a9e00ac07a402d804e005c067800105fa462c0168c6318b631946148c550a9e0f72016c0cf002e17040678017231600240138083010e000417e81bd006200bc027803b05921b7c34e8203007600040278005019a375c6ba8d1303ba40748368dd90456110c02180dd07f200b40bc8dd5011a0e2a018c017019e462c013800105fa00a401d82031bae344c38590168013005c06780cd0106021c00480750b8100be6d38daf0a9e36b2004c005019e00243518017231606fc01380cd0106021c000839d01ce00b4018802f0c2a0d6485e90291b7a014c85f806a805f06fc06680e7005a033c01782fb034e12ac85f80a48063021c0df8083000a033400486a3019e009c83882e9005e036c14480cd018205dc1208372805f06fc01b8349005e41c40e18262805f030480384ad0aee107c17d4009802e033c0668083010e00c403a802f0062009c00b80cf019a020c043800105fa00240398c5a801300048a38005019a01d488e80cf0002080c6db8dc31a2636ec15a805b011e01541d380710dd6194443a898f007219ac34e800f0e761ba41cf80ab1d1203c421f845d001101d60df80a30f6d01ce0df8c6318ae3194614854f01ce0f3c01680a318b101c637c8203055900ae1c383830df2318c630854f07ea17bc01589b080d3153c385405384463732018c017019e1702017c36d1b8601f462d4027802e033c4b2805905221702011d0b50506020200bc0230002009c7ef80830cde01a46f58b85006207240008027010601a40118005019e19bc6f580871fbe00c43fe8b850bde16440668017029e167401783a91142220403c889105320d2439888550a6211b44f288948063001401380010bde1644066866f170a005c04180871fbe01cc85e859d0046053c139826706f222b41e283cb1152229c30a82eb0f1d008e01180310002009c3378963170a09a44b840238046009c14c82a1054a00c40008fdf010e020c00280cf019a17bc2c08b8500e605ac038826912ce255c4a4805312c101c64ba8969129625bc029c1ef0195008e0008027075200c40dc8001004e3f7c0438083000a01bc02989530da624244d48543021e046c4cc8071004603cc337896680e324243f1845d08c601c44d74053804e021c041800100a61174233809308d623fc3d880718cde17bc2f6833302de03e42ce859105d6420a029c537006200040138fdf00de01c4029807508522e14421895e80eb06e411f81010b020a0c8594071800219bc013405383720504029823e80630014434887b0a8601c4435803105360a6443f88510a6e11ac23681b71e4e21cc1e28875047208dc19b8f4510f100c6013800510d221ec0438071019a00c2038c00510f60a8c038887e806321ac434886f03de08e41168031054a21fc2fa90c71c8a14d2018c86b046e08e4434886f03de0374154885102c201ec355820910ea165c2cc8cac804f001406780cd0106021c000802700620a8c152809101ba0a6c125849100ea21a443d886b10a221bc0b081ef00f61aac0ba8209038e21d40b38597012e21cc0548237182901ee363822d050101d600282bb04ea220444e88910a86192428081ef03b205d475387490aa6080c6228075186100c6013807b00620014477888d11e601e445c8297057501e632281088063001403d8027019e0334041808704ea09bc03c88f11162228414b80d10dde239c1508867117619240a78427036e3cd401888d5012e237a03cc64300f609d4002814f004e0334041808700f20d2414b8299006e0244440889d0972215409885430a02154c3a9872b0ef6))) (q (q (ReplayFast.packedGroup 6 0x3cf44c6402f805e007400b81070a72301a00ec003000a0024067804512b23274244837902f6282200bc00f017e282400b80790002457200ac1df22ea0c341d64011802e2822005c00b0586005450485310e5a0e740028010802b322c09a800b0586316c0a08145183a2ee401c804b185a01a40008c8e8017322c0188c1d00aa322c0188c1d002a324c0208c6d003a171c2e78c8f00021adc5dc8081001500766488031183a00546498041067e06bc64586990e8e01446448c6d0172184c1f48c8c802b00c460e801d006230741188c4d18da0fd401f80151411007601b801d18d900de0208037191601560a08c5a806f3fe42638037191d007606b83ef191100560de817b0512090c00a801d01be1f0c154404f808e01d2026d04300f100963888024809313fc281800c8063010401783fb006e17bc0184041805e000c0238041000201e2020c061003d00be6f980bf040631b200dc00514aa231c522805514b1004e00d8013003d008e00282a30129003e0118905005e26cc020846b009a0124751872500ce008c48281b5005e26cc15e8433001e2622024c00500460a5c08e896300ce24140da802f13663e642ee8185033e057c4d580a70c16448c024800d009e0d14870872704d219ec4b881490b72098c0379132809f019c21482dc809b253c01789b30046241403381b512f617d47e586cd0d8a1cac3b8864708d60af43198619085200342c082168083253c0338023120a06d401789b3132a20ac02080a9009a0a5c3f8897a809b010401789b300462414033800512c6047484986850d0e1a9c3bc81810c3a07b411982391aea015c0434023853225ec017894f03de008c05981931ffa265441580411ac5008e14c897b129e07bc01782a112c6022c0118995105601046a18d63032208dc6554023800a0a64045802f054226cc3ed80b508f6011423b89ab08c2008a017c02f054a2412017c0670546258c0798005005e0114001402f8546258c03380870ee616640174045808a007c08f80fa808714c4886804c80830104152836708ce26cc1e5800f000a21fc0dc89b3131a10cc415886112a501060cb845d08d2117c2ff800510a231d485281b9120a0f2c84a87270eca31d400686270b02169447b82771ca218c4087403182fe0032011c04103fe080c621400d936200344da8083120e191c08281b700fa14dc23683cd078a265c4c5899f009e00240628ebb0132254405380b1004606644be89ad0ec60d2c28480c90dd9003614d897d1362020c483800d0086265a006c97d1362020c483800d079a0f144c5899f0012146c4a88ebb135a029c018400d88f2020c4be800d016e17fc0448f790ab625f44a881f303de34ec3e28239007e355a006c083120e05840068683000a0a8c03b40898bfe11c48404083810626c404482a5136902264a88f3d053225f2041c9b1079a0f141e5898b133e265c004868c80ef21f42c5890680eb01dc00f401190e6004403f8082802321cc04488d511a214dc0bc807d079a082c45e8009002201d48be407d836e11ac29b807d0c5e227a044c2a30111022e0f9809d0026006c00f9132811322540e0887280d313140344041993607f46b14039808200e46364063a34a001a02ec5b90e890136031805c803f002405640118022007c00e910106150096012804d17d9021e0438c19004a033c5e0408784063322041c00510ba24bc47f890b0dea003c48d408181022ee41838bb681030c841878c7a80bb01741df4059873e14c4504402f846e00ba01fc243049a016401f82590ae6090c82f80a1000501662b982430c420a6c31d8227003a038c131805903a500fe310803e80a31344028407f8006033c00280092016000414c81f3006901f629b8f2680f710bc40e80bb0ba217a203cc0731a11014e02986f8804f1a8401380bc80e707640f38d2280a707640f38c30809701140048ad4805b262c4c4898d01da00148ac8871005a02241a291230e4625644a68543052e26344bb823b0b923d3a016c29912ee26340028871037245644c4804b033a014c016845d08ce261c4c0807308ee1a9405983f1073500be11c802e80eb410c8b591a480cb011c03240178522005c02440738ec60d2c8354071834e02ba005c4d1047a002a034ce6706322d7201dc0cf00021a8468486f900e20c5401d8001055a01a432983a5000d01c600080cf006501ae82187f480cf001443d406580c60cb4056405b910e22fc464885b0fca22ca02ac1b90a6e07ea029c98310e24564069403d84860f4a005c03d067e3fe4005869a80a31a643a3869b007a08f42af87091735005e0d48016809f00242be4043836e11a405490b704a100c60f78dee804719140854007800e00c40118009000a00040678043201603fc1d1812f0b6e17bc80c82f709561d5a021c0cf0062008c003800901fe02842db80010012001480580430846415c17b84ab0cc1010e1d183eb0bdd00c60038009006200645d4403180123e7c0118007000a18fc00080cf00620e3c1388da30876018c17b84ab031207f421c403181fe45c413c8120804700240038047000a008c0038031000a1a8c21040318012001c2df8fab0b6e3e7c31d80050c7e00c413c82fe806300240038047000a033c066900b230e1e0c21e85c0804704bc0454007809e00247d980050c7e0004003837104e6) (ReplayFast.packedGroup 4 0xa8c152829b008a022c04280871fca00ec005801720a100360038009000200340678013001e012414d808b03bd0036003801500120004009802120860032009c0050546186a006c0cf000201cc029802707023d6401140078002003400380c5019e004c7b28019006a0f340074019801a00140048019000e01ac83880cf002a000400d803b005a00ca00dc06d01b2038200cc00d001200143888007002603147b291e6802f00cc18a8028801b006400a801b002e0024000806f000a01340069159227e007200dc00100de0084015806b00f1002e067800b002e0054000806f00f2003400e84ff03fa354a00cc019019e005c0008fe50036012440e401b800201bc03c802a8033002400b8015000201bc00280190042445c015801b0a02370403f82790c360a5c02d4015805e0b0c0048001000a005400b8041009245647114015808e007c0328013005e033c000800700860052017c02f008e0b0c004800100de001401880130ebe019400f805f00c618ec59a83430a8a01b2017c0cf05860004037802f002e37040248031808200aa017c047003e004c00380430b8100ae00e80030012033c0238001000a004c64e875f003e013c2fb802f00ba00ac038800d007a01ea017c017000a00c4109401d803a00bc004801700630a5c151894d12ee)) (q (ReplayFast.packedGroup 1 0x1bc01580cf0002004403c40078012033c002800100ca1154003859d217a0b5c0318058800f001400085ee800b00140678009001a009400380150002) (ReplayFast.packedGroup 0 0x18007000a002480780010bd9001e0028001217a018c00080070042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27798 : (runProg 6 (evenMask 217) (s27798,get4 s27798 0) p27798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h72 h82 h84 h86 h88 h94 h96 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u72 Z792 72) 79) 96)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u72 Z1216 72) 88) 96)
  have u120 := (R u96 (R u88 (R u72 Z1228 72) 88) 96)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27798 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1086 22),Z5575,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6849 u104 104),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3154 127),(R Z7764 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4952 u87 87),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1468 u30 30),Z5831,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7009 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3452⟩,⟨⟨(R u106 Z489 106),(R Z5067 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1820,Z6264,Z1820,Z1820⟩,⟨Z2665,(R Z7330 u118 118),Z2665,Z2665⟩,Z3697⟩,⟨⟨(R Z694 u30 30),(R Z5268 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1937,(R Z6632 u104 104),Z1937,Z1937⟩,⟨Z2965,(R Z7595 u118 118),Z2965,Z2965⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1282,Z5645,Z1282,Z1282⟩,⟨(R Z2240 u108 108),(R Z6896 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u94 Z3210 94),(R (R Z7821 u104 104) u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z238 65),Z4978,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z5930,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u113 Z2525 113),Z7067,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3505⟩,⟨⟨(R u79 Z539 79),Z5152,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1836,Z6340,Z1836,Z1836⟩,⟨(R u49 Z2707 49),(R (R Z7378 u104 104) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3756⟩,⟨⟨(R u15 Z732 15),(R Z5291 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1975 u118 118),Z6692,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u106 Z3007 106),(R Z7632 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z4092⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4684 u120 120),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u94 Z1320 94),Z5763,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2317 u47 47),(R Z6941 u108 108),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z5015,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6044,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z7111 u92 92) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3581⟩,⟨⟨Z581,Z5185,Z581,Z581⟩,⟨Z1873,(R Z6464 u92 92),Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R Z7431 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3799⟩,⟨⟨(R u22 (R u18 Z875 18) 22),(R Z5452 u87 87),(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R u48 Z2032 48),(R Z6736 u92 92),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z3062 127),(R (R Z7670 u92 92) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4916,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5794,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u48 Z2351 48),(R Z6978 u92 92),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3352⟩,⟨⟨(R u65 Z441 65),Z5042,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1786,(R Z6124 u92 92),Z1786,Z1786⟩,⟨(R u49 Z2598 49),(R Z7163 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3642⟩,⟨⟨(R u15 Z621 15),(R Z5230 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1920,Z6568,Z1920,Z1920⟩,⟨(R u49 Z2921 49),(R Z7482 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩,⟨⟨Z979,Z5546,Z979,Z979⟩,⟨(R u106 Z2112 106),(R Z6806 u92 92),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3096,Z7738,Z3096,Z3096⟩,(R Z4248 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4414,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1153 u24 24),(R Z5584 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R Z6875 u108 108),Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z7774 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4960 u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u94 Z1478 94),(R Z5854 u120 120),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u48 Z2466 48),(R Z7016 u104 104),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3458⟩,⟨⟨(R u106 Z498 106),(R Z5072 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1824,Z6280,Z1824,Z1824⟩,⟨Z2670,(R (R Z7336 u92 92) u104 104),Z2670,Z2670⟩,Z3704⟩,⟨⟨Z702,(R (R Z5274 u84 84) u120 120),Z702,Z702⟩,⟨Z1941,(R (R Z6648 u104 104) u118 118),Z1941,Z1941⟩,⟨(R Z2989 u42 42),Z7604,(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4584,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1287,Z5675,Z1287,Z1287⟩,⟨(R u48 Z2249 48),(R Z6920 u92 92),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 Z3233 63),(R (R Z7828 u104 104) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u22 Z267 22),Z4983,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5980,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2529 113),(R Z7077 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3536⟩,⟨⟨(R u79 Z550 79),Z5157,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1844,Z6412,Z1844,Z1844⟩,⟨(R u113 Z2743 113),(R (R Z7390 u108 108) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3761⟩,⟨⟨(R u79 Z748 79),(R Z5302 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1980,Z6708,Z1980,Z1980⟩,⟨Z3013,(R (R Z7647 u92 92) u108 108),Z3013,Z3013⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5774,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2327,Z6961,Z2327,Z2327⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z344 79),Z5020,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1735,Z6068,Z1735,Z1735⟩,⟨(R u49 Z2546 49),(R (R Z7116 u92 92) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3593⟩,⟨⟨Z587,(R (R Z5208 u84 84) u87 87),Z587,Z587⟩,⟨Z1896,(R Z6480 u92 92),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R Z7448 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3826⟩,⟨⟨Z922,(R (R Z5506 u87 87) u120 120),Z922,Z922⟩,⟨Z2042,Z6747,Z2042,Z2042⟩,⟨Z3073,(R (R Z7676 u92 92) u118 118),Z3073,Z3073⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4922 u84 84) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1397,Z5805,Z1397,Z1397⟩,⟨(R u48 Z2363 48),Z6992,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3375⟩,⟨⟨(R u65 Z450 65),(R Z5048 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1796,(R Z6144 u104 104),Z1796,Z1796⟩,⟨(R u113 Z2622 113),Z7167,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3649⟩,⟨⟨(R u79 Z646 79),(R Z5235 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1925,(R Z6584 u108 108),Z1925,Z1925⟩,⟨(R u49 Z2930 49),(R Z7569 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3862⟩,⟨⟨(R u18 Z986 18),Z5551,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u106 Z2167 106),(R Z6819 u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7743 u108 108),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4318 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4448,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1238,Z5608,Z1238,Z1238⟩,⟨Z2197,(R Z6881 u118 118),Z2197,Z2197⟩,⟨Z3188,(R Z7785 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z206 1),Z4967,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 Z1482 94),Z5862,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z7020 u104 104) u118 118),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3465⟩,⟨⟨(R u106 Z504 106),Z5109,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1828,Z6300,Z1828,Z1828⟩,⟨(R Z2694 u120 120),(R Z7340 u92 92),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3722⟩,⟨⟨(R u94 Z716 94),(R Z5279 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1955,Z6664,Z1955,Z1955⟩,⟨(R u106 Z2994 106),Z7622,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4066⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4610 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1296 18),(R Z5705 u120 120),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u48 Z2259 48),Z6929,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3241 63),(R Z7833 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u72 Z286 72),Z4990,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1659,(R Z6004 u104 104),Z1659,Z1659⟩,⟨(R u113 Z2533 113),Z7097,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3553⟩,⟨⟨(R u79 Z557 79),Z5163,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1860,Z6428,Z1860,Z1860⟩,⟨Z2755,(R Z7411 u92 92),Z2755,Z2755⟩,Z3765⟩,⟨⟨(R u79 Z755 79),(R (R Z5310 u84 84) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1993,Z6716,Z1993,Z1993⟩,⟨(R u63 Z3037 63),(R (R Z7653 u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4904 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1363,Z5781,Z1363,Z1363⟩,⟨Z2341,(R Z6966 u108 108),Z2341,Z2341⟩,Z3318⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z5026 u120 120),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u106 Z1753 106),(R Z6084 u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7136,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3613⟩,⟨⟨Z591,(R (R Z5220 u84 84) u87 87),Z591,Z591⟩,⟨Z1905,Z6536,Z1905,Z1905⟩,⟨Z2880,(R (R Z7469 u104 104) u108 108),Z2880,Z2880⟩,Z3830⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z5518 u120 120),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2083,(R Z6774 u108 108),Z2083,Z2083⟩,⟨Z3086,(R (R Z7681 u92 92) u108 108),Z3086,Z3086⟩,(R Z4218 u84 84)⟩⟩,⟨⟨⟨Z150,(R Z4927 u84 84),Z150,Z150⟩,⟨Z1404,Z5810,Z1404,Z1404⟩,⟨(R u106 Z2380 106),(R Z6996 u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3417⟩,⟨⟨Z465,(R Z5055 u120 120),Z465,Z465⟩,⟨Z1800,Z6160,Z1800,Z1800⟩,⟨(R u113 Z2633 113),(R Z7172 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3663⟩,⟨⟨(R u79 Z658 79),(R (R Z5244 u84 84) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1929,Z6600,Z1929,Z1929⟩,⟨(R u113 Z2946 113),(R (R Z7573 u92 92) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3873⟩,⟨⟨Z1069,Z5557,Z1069,Z1069⟩,⟨(R u106 Z2171 106),(R Z6826 u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3124,(R Z7751 u104 104),Z3124,Z3124⟩,(R Z4338 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4492,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1262,(R Z5614 u120 120),Z1262,Z1262⟩,⟨Z2231,(R Z6889 u92 92),Z2231,Z2231⟩,⟨(R Z3200 u30 30),(R (R Z7801 u104 104) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z226 65),Z4973,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5874,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2514 49),(R (R Z7029 u108 108) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3493⟩,⟨⟨(R u15 Z518 15),Z5136,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1832,(R Z6324 u104 104),Z1832,Z1832⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z7357 u108 108),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,Z3737⟩,⟨⟨(R u15 Z727 15),(R Z5284 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6677 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u106 Z3003 106),(R Z7626 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4082⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4628,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1303 18),(R Z5758 u120 120),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2300,Z6937,Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R Z7847 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z300,Z5000,Z300,Z300⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6020,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),(R Z7102 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3575⟩,⟨⟨Z575,Z5178,Z575,Z575⟩,⟨(R Z1868 u108 108),(R Z6444 u118 118),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u22 Z2769 22),(R Z7425 u92 92),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3774⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5422 u87 87),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z2025 u104 104),(R Z6724 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3051 127),(R (R Z7660 u92 92) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4909,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1383,Z5788,Z1383,Z1383⟩,⟨Z2345,(R Z6974 u92 92),Z2345,Z2345⟩,Z3325⟩,⟨⟨(R u1 Z426 1),Z5031,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1765,Z6100,Z1765,Z1765⟩,⟨(R u113 Z2575 113),(R (R Z7153 u104 104) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3635⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z5225 u84 84),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1913,(R Z6552 u108 108),Z1913,Z1913⟩,⟨(R Z2884 u24 24),(R Z7477 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3843⟩,⟨⟨(R u18 Z972 18),Z5530,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z2105 u42 42),(R Z6781 u92 92),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3092,(R (R Z7687 u92 92) u118 118),Z3092,Z3092⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4932 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1414,(R Z5825 u120 120),Z1414,Z1414⟩,⟨(R u106 Z2391 106),Z7001,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3433⟩,⟨⟨(R Z483 u42 42),(R Z5060 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1815,Z6244,Z1815,Z1815⟩,⟨Z2645,(R Z7302 u108 108),Z2645,Z2645⟩,Z3684⟩,⟨⟨Z671,(R Z5252 u84 84),Z671,Z671⟩,⟨Z1933,Z6616,Z1933,Z1933⟩,⟨(R u113 Z2955 113),Z7588,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩,⟨⟨(R Z1074 u86 86),Z5564,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2181 106),(R Z6841 u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3140 63),(R Z7759 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4358 u87 87) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4388,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z5576,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6851 u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3162 127),Z7765,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4953 u87 87),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1469 u30 30),(R Z5835 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7010,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3454⟩,⟨⟨(R u106 Z492 106),(R Z5068 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1821,(R Z6268 u104 104),Z1821,Z1821⟩,⟨Z2666,Z7331,Z2666,Z2666⟩,Z3699⟩,⟨⟨(R Z695 u30 30),(R Z5269 u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1938,(R (R Z6636 u104 104) u108 108),Z1938,Z1938⟩,⟨Z2978,Z7596,Z2978,Z2978⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4568,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1283,(R Z5650 u120 120),Z1283,Z1283⟩,⟨Z2241,Z6900,Z2241,Z2241⟩,⟨(R u94 Z3213 94),(R (R Z7824 u104 104) u108 108),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z239 65),Z4979,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z5942,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u113 Z2526 113),(R Z7070 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3506⟩,⟨⟨(R u79 Z543 79),(R Z5154 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1837,(R Z6344 u118 118),Z1837,Z1837⟩,⟨(R u49 Z2719 49),(R Z7380 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3758⟩,⟨⟨(R u15 Z738 15),(R Z5298 u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6696 u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u106 Z3008 106),(R Z7643 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1321 94),(R Z5765 u120 120),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2318 u47 47),Z6942,(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5016,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1712,Z6052,Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R (R Z7113 u92 92) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3585⟩,⟨⟨Z582,(R Z5190 u120 120),Z582,Z582⟩,⟨Z1885,(R (R Z6468 u92 92) u104 104),Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R (R Z7432 u92 92) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3800⟩,⟨⟨(R u22 (R u18 Z882 18) 22),(R Z5479 u87 87),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨(R u48 Z2035 48),(R Z6741 u104 104),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u127 Z3063 127),(R (R (R Z7671 u92 92) u104 104) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4918 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5795,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u48 Z2352 48),(R Z6979 u92 92),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3355⟩,⟨⟨(R u65 Z446 65),(R Z5044 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1787,Z6132,Z1787,Z1787⟩,⟨(R u49 Z2609 49),(R Z7164 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3644⟩,⟨⟨(R u15 Z622 15),(R (R Z5232 u84 84) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1922,Z6572,Z1922,Z1922⟩,⟨(R u49 Z2926 49),(R Z7484 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3858⟩,⟨⟨Z980,(R Z5548 u120 120),Z980,Z980⟩,⟨(R u106 Z2113 106),Z6809,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3097,(R Z7739 u118 118),Z3097,Z3097⟩,(R Z4250 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4416,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1154 u24 24),(R Z5585 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R (R Z6876 u108 108) u118 118),Z2191,Z2191⟩,⟨(R u127 Z3166 127),(R (R Z7777 u104 104) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4963 u87 87) u120 120),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u94 Z1479 94),Z5855,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u48 Z2467 48),(R (R Z7017 u104 104) u108 108),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3460⟩,⟨⟨(R u106 Z500 106),(R Z5093 u87 87),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1825,Z6284,Z1825,Z1825⟩,⟨Z2671,(R Z7337 u92 92),Z2671,Z2671⟩,Z3706⟩,⟨⟨(R u94 Z703 94),(R Z5275 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1942,(R Z6652 u104 104),Z1942,Z1942⟩,⟨(R Z2990 u42 42),(R Z7615 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4054 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4592,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,Z5678,Z1288,Z1288⟩,⟨Z2250,Z6923,Z2250,Z2250⟩,⟨(R u63 Z3234 63),(R (R Z7830 u104 104) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z269 u8 8),Z4985,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5984 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),(R Z7080 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3538⟩,⟨⟨(R u79 Z551 79),Z5159,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1847,Z6416,Z1847,Z1847⟩,⟨(R u113 Z2744 113),Z7392,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3762⟩,⟨⟨(R u79 Z750 79),(R (R Z5304 u84 84) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1983,(R Z6712 u118 118),Z1983,Z1983⟩,⟨Z3018,(R Z7648 u92 92),Z3018,Z3018⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R Z5776 u120 120),Z1341,Z1341⟩,⟨Z2329,Z6962,Z2329,Z2329⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5021,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1736 u42 42),Z6072,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2547 49),(R Z7117 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3594⟩,⟨⟨Z588,(R (R Z5209 u84 84) u87 87),Z588,Z588⟩,⟨Z1899,(R Z6484 u92 92),Z1899,Z1899⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7451 u118 118),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3827⟩,⟨⟨Z926,(R Z5508 u87 87),Z926,Z926⟩,⟨(R u48 Z2044 48),Z6764,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3079,(R (R Z7678 u92 92) u108 108),Z3079,Z3079⟩,(R Z4214 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4923 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1398,Z5806,Z1398,Z1398⟩,⟨(R u48 Z2364 48),Z6993,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3380⟩,⟨⟨(R u65 Z452 65),Z5049,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1797,Z6148,Z1797,Z1797⟩,⟨(R u113 Z2623 113),Z7169,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3651⟩,⟨⟨(R u79 Z648 79),(R Z5237 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1926,Z6588,Z1926,Z1926⟩,⟨(R u49 Z2932 49),(R Z7570 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3863⟩,⟨⟨Z990,Z5553,Z990,Z990⟩,⟨(R u106 Z2168 106),(R (R Z6822 u92 92) u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),(R Z7746 u118 118),(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩,(R Z4322 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4464,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1239,Z5609,Z1239,Z1239⟩,⟨Z2198,(R Z6883 u118 118),Z2198,Z2198⟩,⟨Z3194,(R Z7788 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z213 1),Z4969,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1483 94),(R Z5867 u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z7021 u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3467⟩,⟨⟨(R u106 Z505 106),Z5110,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1829,(R Z6304 u92 92),Z1829,Z1829⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z7341 u92 92) u118 118),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3729⟩,⟨⟨(R u94 Z717 94),(R Z5280 u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1957,(R Z6668 u118 118),Z1957,Z1957⟩,⟨Z2995,(R Z7623 u108 108),Z2995,Z2995⟩,Z4068⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4612 u120 120),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1297 18),Z5707,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u48 Z2260 48),(R Z6930 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7835 u108 108) u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u72 Z288 72),Z4992,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6008,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z7098,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3563⟩,⟨⟨Z562,Z5164,Z562,Z562⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6432 u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u22 Z2757 22),(R Z7416 u104 104),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3767⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5311 u84 84) u120 120),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z2001 u47 47),(R Z6719 u92 92),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3045 127),(R (R Z7655 u92 92) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4906 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1364,Z5782,Z1364,Z1364⟩,⟨Z2342,Z6970,Z2342,Z2342⟩,Z3320⟩,⟨⟨Z406,Z5027,Z406,Z406⟩,⟨(R u106 Z1755 106),Z6088,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7144,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3620⟩,⟨⟨Z593,(R (R Z5221 u84 84) u87 87),Z593,Z593⟩,⟨Z1906,Z6540,Z1906,Z1906⟩,⟨(R Z2881 u24 24),(R Z7471 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3831⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5519,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2095,Z6775,Z2095,Z2095⟩,⟨Z3087,(R Z7682 u92 92),Z3087,Z3087⟩,(R Z4222 u84 84)⟩⟩,⟨⟨⟨Z155,(R Z4928 u84 84),Z155,Z155⟩,⟨Z1408,(R Z5814 u120 120),Z1408,Z1408⟩,⟨(R u106 Z2381 106),Z6997,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3418⟩,⟨⟨Z471,Z5056,Z471,Z471⟩,⟨Z1812,(R Z6164 u118 118),Z1812,Z1812⟩,⟨(R u113 Z2634 113),Z7294,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩,⟨⟨(R u79 Z659 79),(R Z5245 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1930,(R Z6604 u104 104),Z1930,Z1930⟩,⟨(R u113 Z2947 113),(R Z7574 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z5558,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u106 Z2172 106),(R (R Z6827 u92 92) u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3127 63),(R (R Z7752 u104 104) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4346 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1264,Z5615,Z1264,Z1264⟩,⟨(R Z2236 u108 108),Z6892,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3201 u30 30),(R Z7806 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z227 65),Z4974,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5890,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2515 49),(R Z7032 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3495⟩,⟨⟨(R u15 Z519 15),Z5148,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1833,Z6328,Z1833,Z1833⟩,⟨(R (R Z2699 u84 84) u120 120),Z7359,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,Z3738⟩,⟨⟨(R u15 Z728 15),(R Z5286 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1972 u104 104),(R Z6680 u108 108),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3004,Z7627,Z3004,Z3004⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1304,Z5759,Z1304,Z1304⟩,⟨Z2301,Z6938,Z2301,Z2301⟩,⟨(R u127 Z3257 127),(R (R Z7848 u108 108) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z315 15),Z5001,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6028,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z7104,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3577⟩,⟨⟨Z578,Z5181,Z578,Z578⟩,⟨(R (R Z1869 u104 104) u108 108),Z6448,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u22 Z2773 22),(R (R Z7427 u92 92) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3793⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5425 u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2027 u104 104),(R Z6726 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3056 127),(R (R Z7665 u92 92) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4911,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1387,Z5790,Z1387,Z1387⟩,⟨Z2347,(R (R Z6975 u92 92) u104 104),Z2347,Z2347⟩,Z3327⟩,⟨⟨(R u65 Z434 65),(R Z5033 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1770,Z6108,Z1770,Z1770⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7155 u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3637⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z5226 u84 84),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1917,Z6556,Z1917,Z1917⟩,⟨(R Z2885 u24 24),Z7478,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3847⟩,⟨⟨(R u18 Z973 18),Z5542,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z2107 u42 42),(R Z6786 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3093,Z7733,Z3093,Z3093⟩,(R (R Z4242 u84 84) u120 120)⟩⟩,⟨⟨⟨Z165,(R (R Z4934 u84 84) u120 120),Z165,Z165⟩,⟨(R Z1416 u32 32),Z5826,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u106 Z2392 106),(R Z7002 u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3434⟩,⟨⟨(R Z484 u42 42),(R Z5061 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1817,(R Z6248 u92 92),Z1817,Z1817⟩,⟨Z2647,(R Z7305 u118 118),Z2647,Z2647⟩,Z3688⟩,⟨⟨Z684,(R (R Z5255 u84 84) u120 120),Z684,Z684⟩,⟨Z1934,Z6620,Z1934,Z1934⟩,⟨(R u113 Z2956 113),(R Z7590 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩,⟨⟨(R Z1075 u87 87),Z5565,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2182 106),(R Z6843 u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3151 127),(R Z7760 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4362 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4398,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5578 u120 120),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u106 Z2187 106),(R (R Z6864 u104 104) u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3163 127),(R Z7766 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4954 u87 87),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1470 u30 30),(R Z5836 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7011 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3455⟩,⟨⟨(R u106 Z495 106),(R (R Z5070 u84 84) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1822,Z6272,Z1822,Z1822⟩,⟨Z2667,(R Z7333 u92 92),Z2667,Z2667⟩,Z3701⟩,⟨⟨(R Z696 u30 30),(R Z5271 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1939,(R Z6640 u104 104),Z1939,Z1939⟩,⟨(R Z2986 u42 42),Z7597,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1285,Z5652,Z1285,Z1285⟩,⟨(R u48 Z2247 48),Z6917,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u94 Z3222 94),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z244,Z4981,Z244,Z244⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5960,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2527 113),Z7073,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3528⟩,⟨⟨(R u79 Z544 79),Z5155,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1838,Z6348,Z1838,Z1838⟩,⟨(R u113 Z2738 113),(R Z7386 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3759⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5300 u84 84) u120 120),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1977,Z6700,Z1977,Z1977⟩,⟨(R u106 Z3010 106),(R Z7644 u92 92),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4688,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1324,Z5766,Z1324,Z1324⟩,⟨(R Z2319 u47 47),Z6943,(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z5018 u120 120),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R Z1733 u42 42),(R Z6056 u92 92),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2544 49),(R Z7114 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3589⟩,⟨⟨Z585,(R Z5191 u120 120),Z585,Z585⟩,⟨Z1886,(R Z6472 u92 92),Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R Z7433 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3813⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5486 u87 87),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u48 Z2038 48),Z6745,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3068,(R (R Z7672 u92 92) u104 104),Z3068,Z3068⟩,(R (R Z4194 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4919,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1393 u95 95),Z5802,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2358,(R (R Z6980 u92 92) u118 118),Z2358,Z2358⟩,Z3357⟩,⟨⟨(R u65 Z447 65),Z5045,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1788,Z6136,Z1788,Z1788⟩,⟨(R u49 Z2610 49),(R (R Z7165 u108 108) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3645⟩,⟨⟨(R u15 Z634 15),(R Z5233 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1923,(R Z6576 u104 104),Z1923,Z1923⟩,⟨(R u49 Z2927 49),(R Z7486 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3860⟩,⟨⟨(R u18 Z984 18),Z5549,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u106 Z2115 106),(R Z6813 u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3099,(R Z7741 u104 104),Z3099,Z3099⟩,(R Z4252 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4420,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1235,Z5586,Z1235,Z1235⟩,⟨Z2192,(R Z6877 u108 108),Z2192,Z2192⟩,⟨Z3175,(R Z7779 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z194,(R Z4964 u87 87),Z194,Z194⟩,⟨(R u94 Z1480 94),Z5856,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z7018 u104 104),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3462⟩,⟨⟨(R u106 Z501 106),(R Z5100 u87 87),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1826,(R Z6288 u118 118),Z1826,Z1826⟩,⟨Z2681,(R (R Z7338 u92 92) u108 108),Z2681,Z2681⟩,Z3716⟩,⟨⟨Z706,(R Z5276 u84 84),Z706,Z706⟩,⟨Z1943,(R Z6656 u108 108),Z1943,Z1943⟩,⟨(R Z2991 u42 42),(R Z7617 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩,(R Z4062 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4600,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1290 18),Z5685,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2251,(R Z6925 u104 104),Z2251,Z2251⟩,⟨(R u63 Z3237 63),(R Z7831 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4988 u120 120),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5992,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z7081,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3540⟩,⟨⟨(R u79 Z555 79),Z5160,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1848,Z6420,Z1848,Z1848⟩,⟨(R u113 Z2745 113),Z7394,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3763⟩,⟨⟨(R u79 Z751 79),(R Z5305 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1989,Z6713,Z1989,Z1989⟩,⟨(R u63 Z3024 63),(R Z7649 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4119⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4728 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1343,Z5777,Z1343,Z1343⟩,⟨Z2330,(R Z6964 u104 104),Z2330,Z2330⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5023,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1737 u42 42),(R Z6076 u104 104),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7130 u104 104),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3595⟩,⟨⟨Z589,(R (R Z5212 u84 84) u87 87),Z589,Z589⟩,⟨Z1900,(R (R Z6488 u92 92) u118 118),Z1900,Z1900⟩,⟨Z2860,(R Z7459 u118 118),Z2860,Z2860⟩,Z3828⟩,⟨⟨(R Z941 u17 17),Z5511,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u48 Z2047 48),(R Z6767 u92 92),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3080,(R (R Z7679 u92 92) u108 108),Z3080,Z3080⟩,(R Z4215 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4924 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1402,(R Z5808 u120 120),Z1402,Z1402⟩,⟨Z2368,(R Z6994 u104 104),Z2368,Z2368⟩,Z3413⟩,⟨⟨Z455,Z5050,Z455,Z455⟩,⟨Z1798,(R Z6152 u108 108),Z1798,Z1798⟩,⟨(R u113 Z2624 113),(R Z7170 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3656⟩,⟨⟨(R u79 Z656 79),(R Z5241 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1927,Z6592,Z1927,Z1927⟩,⟨(R u113 Z2940 113),(R (R Z7571 u92 92) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩,⟨⟨Z1023,Z5554,Z1023,Z1023⟩,⟨(R u106 Z2169 106),(R (R Z6824 u92 92) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R Z7749 u104 104) u108 108),(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩,(R Z4330 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4468,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1259 u17 17),Z5611,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2212 u47 47),Z6886,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3198,(R (R Z7789 u108 108) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z221 65),Z4970,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1499 u95 95),Z5868,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2509 49),(R Z7025 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3488⟩,⟨⟨Z506,(R Z5112 u120 120),Z506,Z506⟩,⟨Z1830,Z6312,Z1830,Z1830⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z7342 u92 92),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,Z3733⟩,⟨⟨(R Z719 u80 80),(R (R Z5282 u84 84) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1959,Z6672,Z1959,Z1959⟩,⟨(R u106 Z2997 106),(R Z7624 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1298,Z5753,Z1298,Z1298⟩,⟨(R u48 Z2261 48),(R Z6934 u92 92),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3253 127),(R Z7843 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z291,Z4996,Z291,Z291⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6012 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),(R Z7100 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3566⟩,⟨⟨Z565,(R Z5169 u120 120),Z565,Z565⟩,⟨(R (R Z1866 u104 104) u108 108),Z6436,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2767,(R Z7418 u108 108),Z2767,Z2767⟩,Z3771⟩,⟨⟨(R u15 Z759 15),(R Z5312 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2002 u47 47),Z6721,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3049 127),(R Z7657 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4130 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4907,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1366,(R Z5786 u120 120),Z1366,Z1366⟩,⟨Z2343,(R Z6972 u92 92),Z2343,Z2343⟩,Z3323⟩,⟨⟨(R u1 Z414 1),Z5028,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u106 Z1756 106),Z6092,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2569 113),(R Z7150 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3632⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5222 u84 84),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1907,(R Z6544 u104 104),Z1907,Z1907⟩,⟨(R Z2882 u24 24),(R (R Z7472 u104 104) u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3832⟩,⟨⟨(R Z967 u84 84),Z5520,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2096,Z6776,Z2096,Z2096⟩,⟨Z3088,(R (R Z7683 u92 92) u118 118),Z3088,Z3088⟩,(R Z4230 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4929 u84 84),Z161,Z161⟩,⟨Z1409,(R Z5815 u120 120),Z1409,Z1409⟩,⟨Z2382,(R Z6999 u118 118),Z2382,Z2382⟩,Z3420⟩,⟨⟨(R Z481 u42 42),(R (R Z5058 u84 84) u87 87),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1813,Z6168,Z1813,Z1813⟩,⟨(R u113 Z2635 113),(R Z7295 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3680⟩,⟨⟨(R u79 Z660 79),(R Z5246 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1931,Z6608,Z1931,Z1931⟩,⟨(R u113 Z2952 113),(R (R Z7576 u92 92) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩,⟨⟨(R (R Z1071 u86 86) u87 87),Z5560,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u106 Z2179 106),(R Z6828 u92 92),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3128 63),(R Z7753 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4348 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4508,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1265,(R Z5629 u120 120),Z1265,Z1265⟩,⟨(R Z2237 u108 108),(R Z6894 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3203 u30 30),(R (R Z7810 u108 108) u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4976 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1532 94),Z5902,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2518 49),(R Z7034 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3496⟩,⟨⟨(R u15 Z524 15),Z5149,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1834,(R Z6332 u108 108),Z1834,Z1834⟩,⟨Z2700,(R Z7368 u118 118),Z2700,Z2700⟩,Z3739⟩,⟨⟨(R u15 Z729 15),(R (R Z5289 u84 84) u120 120),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z6684 u108 108) u118 118),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u106 Z3005 106),Z7629,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4086⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4648,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1308 18),Z5760,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2303,(R Z6939 u104 104),Z2303,Z2303⟩,⟨(R u127 Z3258 127),(R Z7852 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z318 15),Z5012,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6032,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z7105 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3578⟩,⟨⟨Z579,Z5182,Z579,Z579⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6456 u92 92),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2774,(R Z7428 u92 92),Z2774,Z2774⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5429 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2028 u104 104),(R Z6729 u118 118),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3057 127),(R (R (R Z7668 u92 92) u104 104) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4912,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5791,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2348,(R Z6976 u92 92),Z2348,Z2348⟩,Z3328⟩,⟨⟨(R u65 Z437 65),Z5034,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1782,Z6112,Z1782,Z1782⟩,⟨Z2594,(R (R Z7156 u104 104) u118 118),Z2594,Z2594⟩,Z3639⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z5227 u84 84),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1918,Z6560,Z1918,Z1918⟩,⟨Z2912,(R Z7480 u108 108),Z2912,Z2912⟩,Z3848⟩,⟨⟨(R u18 Z974 18),Z5543,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z2108 u42 42),(R Z6788 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3094,(R Z7734 u104 104),Z3094,Z3094⟩,(R Z4246 u84 84)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4935 u84 84),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1420 u32 32),Z5827,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2393 106),(R Z7007 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3437⟩,⟨⟨(R Z485 u42 42),(R Z5063 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1818,Z6256,Z1818,Z1818⟩,⟨Z2658,(R Z7320 u92 92),Z2658,Z2658⟩,Z3690⟩,⟨⟨Z689,(R Z5256 u84 84),Z689,Z689⟩,⟨Z1935,(R Z6624 u118 118),Z1935,Z1935⟩,⟨(R u113 Z2958 113),Z7591,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩,⟨⟨(R u22 (R u18 Z1082 18) 22),Z5572,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R (R u106 Z2183 106) u108 108),Z6844,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7761 u108 108) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4364 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4400,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1151 u24 24),Z5579,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6867 u104 104) u118 118),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3164 127),(R Z7768 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4956 u87 87),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1471 u30 30),Z5837,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2465 48),(R Z7014 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3456⟩,⟨⟨Z496,(R Z5071 u84 84),Z496,Z496⟩,⟨Z1823,(R Z6276 u108 108),Z1823,Z1823⟩,⟨Z2668,(R Z7335 u92 92),Z2668,Z2668⟩,Z3703⟩,⟨⟨(R Z697 u30 30),(R Z5272 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1940,(R Z6644 u104 104),Z1940,Z1940⟩,⟨(R Z2988 u42 42),Z7599,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4582,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1286,Z5663,Z1286,Z1286⟩,⟨(R u48 Z2248 48),Z6919,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3224 u118 118) u128 128),(R (R Z7826 u104 104) u108 108),(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨Z247,Z4982,Z247,Z247⟩,⟨(R u94 Z1545 94),Z5968,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2528 113),Z7076,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3531⟩,⟨⟨(R u79 Z545 79),Z5156,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1843,(R Z6404 u92 92),Z1843,Z1843⟩,⟨(R u113 Z2739 113),(R Z7389 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3760⟩,⟨⟨(R u79 Z747 79),(R Z5301 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1978,(R Z6704 u118 118),Z1978,Z1978⟩,⟨(R u106 Z3011 106),(R (R Z7645 u92 92) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4692,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1333 94),Z5767,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2326,(R Z6959 u92 92),Z2326,Z2326⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z341 79),Z5019,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1734 u42 42),Z6064,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7115 u92 92),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3591⟩,⟨⟨Z586,Z5192,Z586,Z586⟩,⟨Z1894,(R (R Z6476 u92 92) u108 108),Z1894,Z1894⟩,⟨(R u127 Z2846 127),Z7444,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3823⟩,⟨⟨Z917,(R Z5497 u87 87),Z917,Z917⟩,⟨(R u48 Z2041 48),(R Z6746 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3071,(R (R Z7673 u92 92) u108 108),Z3071,Z3071⟩,(R Z4198 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4920,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1396,(R Z5804 u120 120),Z1396,Z1396⟩,⟨(R u48 Z2362 48),(R Z6981 u92 92),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3359⟩,⟨⟨(R u65 Z449 65),Z5046,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1789,Z6140,Z1789,Z1789⟩,⟨(R u113 Z2621 113),(R Z7166 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3647⟩,⟨⟨(R u79 Z645 79),(R Z5234 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1924,Z6580,Z1924,Z1924⟩,⟨(R u49 Z2929 49),(R Z7568 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3861⟩,⟨⟨(R u18 Z985 18),Z5550,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2135,(R Z6816 u118 118),Z2135,Z2135⟩,⟨(R (R Z3118 u108 108) u128 128),Z7742,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩,(R Z4314 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4436,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1236,Z5596,Z1236,Z1236⟩,⟨Z2193,(R Z6879 u118 118),Z2193,Z2193⟩,⟨Z3177,(R (R Z7780 u104 104) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z201 1),Z4966,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 Z1481 94),(R Z5860 u120 120),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7019 u104 104),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3464⟩,⟨⟨(R u106 Z503 106),Z5106,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1827,Z6292,Z1827,Z1827⟩,⟨Z2687,(R Z7339 u92 92),Z2687,Z2687⟩,Z3719⟩,⟨⟨(R u94 Z714 94),(R Z5277 u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1944,Z6660,Z1944,Z1944⟩,⟨Z2992,(R Z7621 u118 118),Z2992,Z2992⟩,(R Z4064 u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4604,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1291,Z5696,Z1291,Z1291⟩,⟨Z2252,Z6926,Z2252,Z2252⟩,⟨(R u63 Z3238 63),(R (R Z7832 u104 104) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u72 Z277 72),Z4989,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5996,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),(R Z7095 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3542⟩,⟨⟨(R u79 Z556 79),(R Z5162 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1854,(R Z6424 u104 104),Z1854,Z1854⟩,⟨(R Z2750 u118 118),(R Z7395 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3764⟩,⟨⟨(R u79 Z753 79),(R Z5306 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1990,Z6715,Z1990,Z1990⟩,⟨(R u63 Z3025 63),(R (R Z7650 u92 92) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4120⟩⟩,⟨⟨⟨Z88,Z4732,Z88,Z88⟩,⟨Z1356,Z5778,Z1356,Z1356⟩,⟨Z2338,Z6965,Z2338,Z2338⟩,Z3317⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5024,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u106 Z1749 106),Z6080,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2549 49),(R Z7132 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3596⟩,⟨⟨Z590,(R (R (R Z5219 u84 84) u87 87) u120 120),Z590,Z590⟩,⟨Z1901,(R Z6492 u92 92),Z1901,Z1901⟩,⟨Z2871,Z7460,Z2871,Z2871⟩,Z3829⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5515,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2053 u8 8),(R Z6772 u104 104),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z3085,(R (R (R Z7680 u92 92) u108 108) u118 118),Z3085,Z3085⟩,(R Z4216 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4925 u84 84),Z141,Z141⟩,⟨Z1403,Z5809,Z1403,Z1403⟩,⟨(R u106 Z2379 106),Z6995,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3415⟩,⟨⟨Z459,(R Z5054 u120 120),Z459,Z459⟩,⟨Z1799,Z6156,Z1799,Z1799⟩,⟨(R u113 Z2632 113),Z7171,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3661⟩,⟨⟨(R u79 Z657 79),(R Z5242 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1928,(R Z6596 u118 118),Z1928,Z1928⟩,⟨(R u113 Z2943 113),(R Z7572 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩,⟨⟨(R u22 Z1025 22),(R Z5556 u120 120),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u106 Z2170 106),(R Z6825 u92 92),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),(R Z7750 u104 104),(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩,(R Z4336 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4480,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1260 u17 17),Z5612,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2214 u47 47),Z6888,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3199 u30 30),(R Z7799 u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z225 65),Z4971,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5872 u120 120),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u49 Z2511 49),Z7026,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3489⟩,⟨⟨Z512,Z5113,Z512,Z512⟩,⟨Z1831,Z6316,Z1831,Z1831⟩,⟨(R Z2697 u84 84),(R Z7355 u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3735⟩,⟨⟨(R u15 Z726 15),(R Z5283 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1968,(R Z6676 u108 108),Z1968,Z1968⟩,⟨Z3002,(R (R Z7625 u108 108) u118 118),Z3002,Z3002⟩,Z4076⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z1302 18),Z5755,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R Z2266 u42 42),Z6936,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3254 127),(R (R Z7846 u108 108) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4999 u120 120),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6016,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z7101,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3572⟩,⟨⟨Z574,Z5170,Z574,Z574⟩,⟨(R Z1867 u104 104),Z6440,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u22 Z2768 22),(R Z7424 u92 92),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3773⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5421 u87 87),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2015,Z6722,Z2015,Z2015⟩,⟨(R u127 Z3050 127),(R (R Z7658 u92 92) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4132 u87 87)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4908,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1381,(R Z5787 u120 120),Z1381,Z1381⟩,⟨Z2344,(R Z6973 u92 92),Z2344,Z2344⟩,Z3324⟩,⟨⟨(R u1 Z415 1),Z5030,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1761,(R Z6096 u118 118),Z1761,Z1761⟩,⟨(R u113 Z2570 113),Z7151,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3633⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5223 u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1912,Z6548,Z1912,Z1912⟩,⟨(R Z2883 u24 24),(R Z7473 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3842⟩,⟨⟨(R Z969 u87 87),Z5526,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2102,(R Z6777 u118 118),Z2102,Z2102⟩,⟨Z3091,(R (R Z7685 u92 92) u118 118),Z3091,Z3091⟩,(R Z4232 u84 84)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4931 u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1410,Z5816,Z1410,Z1410⟩,⟨Z2383,Z7000,Z2383,Z2383⟩,Z3432⟩,⟨⟨(R Z482 u42 42),(R Z5059 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1814,Z6236,Z1814,Z1814⟩,⟨(R u113 Z2636 113),Z7298,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3683⟩,⟨⟨Z669,(R Z5248 u84 84),Z669,Z669⟩,⟨Z1932,(R Z6612 u108 108),Z1932,Z1932⟩,⟨(R u113 Z2953 113),(R Z7577 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3876⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R Z5563 u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u106 Z2180 106),Z6839,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3136 63),(R Z7757 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4350 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4512,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1268,Z5641,Z1268,Z1268⟩,⟨(R Z2238 u108 108),Z6895,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3209,(R Z7817 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z237 65),Z4977,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1536 94),Z5914,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7036 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3498⟩,⟨⟨(R u15 Z531 15),Z5151,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1835,Z6336,Z1835,Z1835⟩,⟨(R u49 Z2706 49),(R Z7375 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3741⟩,⟨⟨(R u15 Z731 15),(R Z5290 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6688 u108 108),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3006,Z7631,Z3006,Z3006⟩,Z4088⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4676,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1311 u30 30),Z5762,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2304,Z6940,Z2304,Z2304⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z320 15),Z5013,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6040,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R Z7109 u92 92),Z2541,Z2541⟩,Z3579⟩,⟨⟨Z580,(R Z5184 u120 120),Z580,Z580⟩,⟨Z1871,(R Z6460 u92 92),Z1871,Z1871⟩,⟨Z2806,(R (R Z7429 u92 92) u108 108),Z2806,Z2806⟩,Z3797⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5441 u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,Z6732,Z2029,Z2029⟩,⟨(R u127 Z3061 127),(R (R Z7669 u92 92) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4915,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5793 u120 120),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u48 Z2350 48),(R (R Z6977 u92 92) u108 108),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3351⟩,⟨⟨(R u65 Z440 65),Z5035,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1783,Z6120,Z1783,Z1783⟩,⟨(R u49 Z2597 49),(R Z7157 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3641⟩,⟨⟨Z618,(R Z5229 u84 84),Z618,Z618⟩,⟨Z1919,(R Z6564 u118 118),Z1919,Z1919⟩,⟨(R u49 Z2920 49),(R (R Z7481 u108 108) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3849⟩,⟨⟨Z978,Z5545,Z978,Z978⟩,⟨(R u106 Z2110 106),(R Z6791 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3095,(R Z7736 u108 108),Z3095,Z3095⟩,(R Z4247 u84 84)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4936 u84 84),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1447,Z5830,Z1447,Z1447⟩,⟨(R Z2398 u112 112),Z7008,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3451⟩,⟨⟨Z486,(R Z5064 u84 84),Z486,Z486⟩,⟨Z1819,Z6260,Z1819,Z1819⟩,⟨Z2664,(R Z7327 u108 108),Z2664,Z2664⟩,Z3691⟩,⟨⟨(R Z692 u30 30),(R Z5257 u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1936,Z6628,Z1936,Z1936⟩,⟨Z2961,(R Z7592 u108 108),Z2961,Z2961⟩,Z3881⟩,⟨⟨(R u22 (R u18 Z1083 18) 22),(R Z5574 u120 120),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6846 u118 118),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3153 127),(R Z7762 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4366 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27798 ok27798)
