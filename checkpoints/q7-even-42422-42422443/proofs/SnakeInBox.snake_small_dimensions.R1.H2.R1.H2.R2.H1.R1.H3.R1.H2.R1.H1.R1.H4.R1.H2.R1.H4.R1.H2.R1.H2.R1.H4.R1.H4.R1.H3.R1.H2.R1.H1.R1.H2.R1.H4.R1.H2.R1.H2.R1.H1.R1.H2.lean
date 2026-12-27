import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s19837 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9297996766251510611992) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 12818202660) (lf 1384489) (lf 1384489)) (node (lf 51133398294605) (lf 120957688315946) (lf 51133398294605) (lf 51133398294605)) (lf 3326211)) (node (node (lf 11342585993) (lf 131952670539816) (lf 11342585993) (lf 11342585993)) (node (lf 12953510041) (lf 945863680263340100) (lf 12953510041) (lf 12953510041)) (lf 7986798631) (lf 3506497)) (node (node (lf 5570207763) (lf 119859653066816) (lf 5570207763) (lf 5570207763)) (node (lf 14295801989) (lf 129751499767816) (lf 14295801989) (lf 14295801989)) (lf 16175194287) (lf 3391869)) (node (node (lf 87971467575436) (lf 945830694914506760) (lf 87971467575436) (lf 87971467575436)) (node (lf 102157552558725185994768402) (lf 129749620129812) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980599019) (lf 1080969474624847936))) (node (node (node (lf 1597579) (lf 9150548914451132366872) (lf 1597579) (lf 1597579)) (node (lf 129205167022219) (lf 122606687060006) (lf 129205167022219) (lf 129205167022219)) (node (lf 121510666338460) (lf 14093533244) (lf 121510666338460) (lf 121510666338460)) (lf 3293461)) (node (node (lf 13624500363) (lf 954868679756480556) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550600218) (lf 1062972120894373958) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136905372803303) (lf 3490125)) (node (node (lf 3691192343) (lf 117661569302606) (lf 3691192343) (lf 3691192343)) (node (lf 13356277897) (lf 1062926485121302540) (lf 13356277897) (lf 13356277897)) (lf 17248952557) (lf 107212584615960)) (node (node (lf 1269911) (lf 14966423564) (lf 1269911) (lf 1269911)) (node (lf 5704933397) (lf 990899676335603732) (lf 5704933397) (lf 5704933397)) (lf 114852675792889672121417788) (lf 6198808649475800924176))) (node (node (node (lf 13221601413) (lf 837755297698627612) (lf 13221601413) (lf 13221601413)) (node (lf 11068532865973856059404) (lf 13154902084) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1892581) (lf 129755928952906) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 79174300680324) (lf 16912449580) (lf 79174300680324) (lf 79174300680324)) (node (lf 11658900736126696767532) (lf 6272523563778688778248) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 16846266603) (lf 3440987)) (node (node (lf 10330320810210796666888) (lf 136354072559706) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1053962173398212802) (lf 9395732492) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16980582629) (lf 107213658357800)) (node (node (lf 10805813393) (lf 1062954524816015372) (lf 10805813393) (lf 10805813393)) (node (lf 135804116164807) (lf 13288128548) (lf 135804116164807) (lf 135804116164807)) (lf 2105583) (lf 113259361976336))) (node (node (node (lf 22541129293831) (lf 837761893560320040) (lf 22541129293831) (lf 22541129293831)) (node (lf 63225878470707) (lf 108864469516338) (lf 63225878470707) (lf 63225878470707)) (node (lf 7315726437) (lf 945866977925742652) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 11745222791) (lf 105565599039546) (lf 11745222791) (lf 11745222791)) (node (lf 140750441922720) (lf 909801896485879816) (lf 140750441922720) (lf 140750441922720)) (lf 110016382146554406048989228) (lf 3375473)) (node (node (lf 14698373275) (lf 1004393985495842824) (lf 14698373275) (lf 14698373275)) (node (lf 12322848423038629232654) (lf 7748515293456293724172) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16577781975) (lf 136352529055788)) (node (node (lf 10773348923200854310916) (lf 122608834625556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1794139) (lf 93469628776486) (lf 1794139) (lf 1794139)) (lf 8658034801) (lf 92369177608216)))) (node (node (node (node (lf 155655) (lf 954846689524023320) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 108858027065380) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133398229021) (lf 8707809052178392956970) (lf 51133398229021) (lf 51133398229021)) (lf 3293449)) (node (node (lf 2885787659) (lf 864786790262095916) (lf 2885787659) (lf 2885787659)) (node (lf 1581209) (lf 1062957271447494724) (lf 1581209) (lf 1581209)) (lf 15638257863) (lf 3195205)) (node (node (lf 14161240211) (lf 9298276011418640646208) (lf 14161240211) (lf 14161240211)) (node (lf 12027736550504854511682) (lf 1062924286098374664) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16040911023) (lf 3539325)) (node (node (lf 120957017759884) (lf 1004423672310235144) (lf 120957017759884) (lf 120957017759884)) (node (lf 120410953392339) (lf 409620) (lf 120410953392339) (lf 120410953392339)) (lf 16846315707) (lf 13826023502))) (node (node (node (lf 872488965) (lf 138548666662936) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 1004423674323501094) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 778331) (lf 108864805060676) (lf 778331) (lf 778331)) (lf 3490077)) (node (node (lf 42332338626571) (lf 131948912148524) (lf 42332338626571) (lf 42332338626571)) (node (lf 1126004372998013082) (lf 1062960569982378058) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16175145189) (lf 3490127)) (node (node (lf 10268893331) (lf 8043744303011894837332) (lf 10268893331) (lf 10268893331)) (node (lf 1613961) (lf 909804095509135372) (lf 1613961) (lf 1613961)) (lf 7986896947) (lf 756694358065217564)) (node (node (lf 1237135) (lf 882782499154460684) (lf 1237135) (lf 1237135)) (node (lf 6241820693) (lf 990902974870536212) (lf 6241820693) (lf 6241820693)) (lf 17249050845) (lf 92368640737296))) (node (node (node (lf 2617319431) (lf 7822284264148849655836) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 14966898758) (lf 61026049810471) (lf 61026049810471)) (node (lf 1876131) (lf 127558113624156) (lf 1876131) (lf 1876131)) (lf 3457321)) (node (node (lf 1171471) (lf 9298023799943902789678) (lf 1171471) (lf 1171471)) (node (lf 516155) (lf 8559919828922833928200) (lf 516155) (lf 516155)) (lf 16040943787) (lf 3178845)) (node (node (lf 1269787) (lf 138555109113976) (lf 1269787) (lf 1269787)) (node (lf 51132458688581) (lf 115458116829196) (lf 51132458688581) (lf 51132458688581)) (lf 2072805) (lf 102265520603180)) (node (node (lf 12953329809) (lf 14965571604) (lf 12953329809) (lf 12953329809)) (node (lf 999917328870719638) (lf 15570108452) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056431) (lf 119856431841296))) (node (node (node (lf 9740061023700435124228) (lf 963862685005742120) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1499191) (lf 122609640030258) (lf 1499191) (lf 1499191)) (node (lf 7315693605) (lf 1062970465587003452) (lf 7315693605) (lf 7315693605)) (lf 3506487)) (node (node (lf 10035172900632860393480) (lf 117660227125306) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 614467) (lf 93467615510536) (lf 614467) (lf 614467)) (lf 1135039063399416036) (lf 3482023)) (node (node (lf 33537319477269) (lf 14966390792) (lf 33537319477269) (lf 33537319477269)) (node (lf 16040714443) (lf 7453376395475658784780) (lf 16040714443) (lf 16040714443)) (lf 2039929) (lf 927848737836482614)) (node (node (lf 56628540203047) (lf 115455096930324) (lf 56628540203047) (lf 56628540203047)) (node (lf 121510733439179) (lf 108862791794726) (lf 121510733439179) (lf 121510733439179)) (lf 17249050817) (lf 864774695634173976)))) (node (node (node (node (lf 1204357) (lf 1116976278525280280) (lf 1204357) (lf 1204357)) (node (lf 15637749897) (lf 115461539381284) (lf 15637749897) (lf 15637749897)) (node (lf 68725718556701) (lf 13153894450) (lf 68725718556701) (lf 68725718556701)) (lf 3326221)) (node (node (lf 9597722763) (lf 1135002771930857516) (lf 9597722763) (lf 9597722763)) (node (lf 2039961) (lf 945864786217418822) (lf 2039961) (lf 2039961)) (lf 16577781959) (lf 3342661)) (node (node (lf 46731190542357) (lf 1117009263874179148) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821735768159698950) (lf 8707745983091911983112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13577380161132323242088) (lf 3506559)) (node (node (lf 778267) (lf 105012755857420) (lf 778267) (lf 778267)) (node (lf 8929206034056162730178) (lf 13556596756) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9298289549712696230074) (lf 14631329882))) (node (node (node (lf 1409392645) (lf 756690502258327580) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 891817740988891178) (lf 59926403964965) (lf 59926403964965)) (node (lf 1827031) (lf 129755526299716) (lf 1827031) (lf 1827031)) (lf 3473695)) (node (node (lf 42334217805837) (lf 1117005965339246636) (lf 42334217805837) (lf 42334217805837)) (node (lf 33539064438813) (lf 1044950569250971730) (lf 33539064438813) (lf 33539064438813)) (lf 16175145129) (lf 3277139)) (node (node (lf 12282159251) (lf 136353669906516) (lf 12282159251) (lf 12282159251)) (node (lf 1663051) (lf 1062926485121433612) (lf 1663051) (lf 1663051)) (lf 2056435) (lf 837759151358033948)) (node (node (lf 8191210140627507527822) (lf 1004411577950584844) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832804051) (lf 1062977062656868372) (lf 14832804051) (lf 14832804051)) (lf 1056863) (lf 9664036880))) (node (node (node (lf 11208351879) (lf 113260167282716) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 14765514844) (lf 131403384971431) (lf 131403384971431)) (node (lf 1892515) (lf 945863679390810162) (lf 1892515) (lf 1892515)) (lf 3391789)) (node (node (lf 5301723147) (lf 117659421818926) (lf 5301723147) (lf 5301723147)) (node (lf 1564859) (lf 882780298318872584) (lf 1564859) (lf 1564859)) (lf 62129722712141) (lf 3342691)) (node (node (lf 10537361555) (lf 630578720997998600) (lf 10537361555) (lf 10537361555)) (node (lf 51132458688525) (lf 882782497342455820) (lf 51132458688525) (lf 51132458688525)) (lf 2023543) (lf 117658683621420)) (node (node (lf 352291) (lf 1826836) (lf 352291) (lf 352291)) (node (lf 8120885333) (lf 990899676335603748) (lf 8120885333) (lf 8120885333)) (lf 2023615) (lf 7084252369413516525592))) (node (node (node (lf 9731907719) (lf 7084387486198430908456) (lf 9731907719) (lf 9731907719)) (node (lf 11437512784544503480342) (lf 108858027065404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1941733) (lf 7748542345840383574084) (lf 1941733) (lf 1941733)) (lf 3473723)) (node (node (lf 1224996691971768328) (lf 136351925076026) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1663171) (lf 9127215112) (lf 1663171) (lf 1663171)) (lf 138554371817700) (lf 3375481)) (node (node (lf 51131384569877) (lf 1004410478170505224) (lf 51131384569877) (lf 51131384569877)) (node (lf 1974479) (lf 8117477196528920117260) (lf 1974479) (lf 1974479)) (lf 2105593) (lf 1135014320695902262)) (node (node (lf 96218610196615) (lf 127550328922132) (lf 96218610196615) (lf 96218610196615)) (node (lf 138003407855819) (lf 7305793449980110340134) (lf 138003407855819) (lf 138003407855819)) (lf 1157563659344281792) (lf 1116976278525018136)))) (node (node (node (node (lf 1204359) (lf 7896161310237346398232) (lf 1204359) (lf 1204359)) (node (lf 90068884532267570048622626) (lf 127556167467044) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 121510733455517) (lf 15838576690) (lf 121510733455517) (lf 121510733455517)) (lf 3490065)) (node (node (lf 11476787339) (lf 954865381221548076) (lf 11476787339) (lf 11476787339)) (node (lf 33539064487979) (lf 1004423676470984774) (lf 33539064487979) (lf 33539064487979)) (lf 1908841) (lf 3260743)) (node (node (lf 10182981044251920580612) (lf 16107044940) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 127008023109831) (lf 9395404812) (lf 127008023109831) (lf 127008023109831)) (lf 1657395039200706664) (lf 837759150552727568)) (node (node (lf 1319063) (lf 76972189581324) (lf 1319063) (lf 1319063)) (node (lf 8929206034056095482002) (lf 15838576660) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68726792364093) (lf 16912769148))) (node (node (node (lf 4630683653) (lf 954848888547016732) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 1564722) (lf 33538124849165) (lf 33538124849165)) (node (lf 876647) (lf 129755660517446) (lf 876647) (lf 876647)) (lf 3195173)) (node (node (lf 86321394720907) (lf 1117010363385823276) (lf 86321394720907) (lf 86321394720907)) (node (lf 68723839311917) (lf 1062970465587028060) (lf 68723839311917) (lf 68723839311917)) (lf 7315742795) (lf 3178841)) (node (node (lf 14429905047) (lf 136353804124246) (lf 14429905047) (lf 14429905047)) (node (lf 99739700883462732043010058) (lf 93467883945996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16980582643) (lf 13087506460)) (node (node (lf 2214797329) (lf 990896930777956364) (lf 2214797329) (lf 2214797329)) (node (lf 1761367) (lf 990885382684229668) (lf 1761367) (lf 1761367)) (lf 909407) (lf 9297996761853464100880))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 15570108511) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1990851) (lf 945863679390810172) (lf 1990851) (lf 1990851)) (lf 3522863)) (node (node (lf 9731956871) (lf 119858981978166) (lf 9731956871) (lf 9731956871)) (node (lf 1441222253865320508) (lf 765686706262540296) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 62129722466349) (lf 3342697)) (node (node (lf 12550627475) (lf 122604673466376) (lf 12550627475) (lf 12550627475)) (node (lf 59928551661581) (lf 990868890009960460) (lf 59928551661581) (lf 59928551661581)) (lf 16712130791) (lf 1597484)) (node (node (lf 10773096719422698307588) (lf 107758515421204) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 189124053745748) (lf 1062960569982205988) (lf 189124053745748) (lf 189124053745748)) (lf 2105473) (lf 9297861658262689251352))) (node (node (node (lf 92919001325701) (lf 113260972589096) (lf 92919001325701) (lf 92919001325701)) (node (lf 1581239) (lf 891820484734795844) (lf 1581239) (lf 1581239)) (node (lf 7449944167) (lf 8707773038774536716358) (lf 7449944167) (lf 7449944167)) (lf 3375425)) (node (node (lf 10805715081) (lf 113262583201856) (lf 10805715081) (lf 10805715081)) (node (lf 11953940565911115702338) (lf 111059801817096) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 7584210991) (lf 3473785)) (node (node (lf 85837127663780156267462668) (lf 909832137216704520) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16107815056) (lf 93461307228180) (lf 16107815056) (lf 16107815056)) (lf 8389615707) (lf 13087752250)) (node (node (lf 8486322024707362447522) (lf 122606686879780) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9224371956933029675162) (lf 11408998442) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3219847) (lf 7084387477402337886232))))) (node (node (node (node (node (lf 90117) (lf 105563317338136) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 12818284580) (lf 22542605918217) (lf 22542605918217)) (node (lf 68725718605909) (lf 127554758180906) (lf 68725718605909) (lf 68725718605909)) (lf 3350935)) (node (node (lf 11342651529) (lf 136350717116456) (lf 11342651529) (lf 11342651529)) (node (lf 16711688375) (lf 1004418178778546244) (lf 16711688375) (lf 16711688375)) (lf 6912794663) (lf 3522881)) (node (node (lf 3422773267) (lf 131954281152576) (lf 3422773267) (lf 3422773267)) (node (lf 15369543813) (lf 882780298319118344) (lf 15369543813) (lf 15369543813)) (lf 16040943823) (lf 3416479)) (node (node (lf 990879889489084556) (lf 1004418174752014344) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 102158438002440724053245970) (lf 11140382740) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980599003) (lf 116561319460940))) (node (node (node (lf 1597587) (lf 119856968712216) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 1004410480183771174) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1135028616763703452) (lf 14764703804) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3326229)) (node (node (lf 7453250302387237781643) (lf 12885426220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 104466155389082) (lf 945866985240674378) (lf 104466155389082) (lf 104466155389082)) (lf 16175145191) (lf 3359055)) (node (node (lf 5838675991) (lf 119860592590926) (lf 5838675991) (lf 5838675991)) (node (lf 1908935) (lf 9395535884) (lf 1908935) (lf 1908935)) (lf 17248952553) (lf 878301993096364056)) (node (node (lf 1269903) (lf 105012756103180) (lf 1269903) (lf 1269903)) (node (lf 51132995624981) (lf 1044942872669356052) (lf 51132995624981) (lf 51132995624981)) (lf 16980599021) (lf 85771570872336))) (node (node (node (lf 107761535877253) (lf 102265050841116) (lf 107761535877253) (lf 107761535877253)) (node (lf 11068532865973856010252) (lf 13154115652) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1925349) (lf 120960372670546) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 85771571798154) (lf 1117024657037197356) (lf 85771571798154) (lf 85771571798154)) (node (lf 11658900734477227884572) (lf 76974940848136) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 15906726091) (lf 3473755)) (node (node (lf 10268893321) (lf 138553095848026) (lf 10268893321) (lf 10268893321)) (node (lf 981897982089117834) (lf 107761535320076) (lf 981897982089117834) (lf 981897982089117834)) (lf 2072825) (lf 878301994170105896)) (node (node (lf 12953329821) (lf 1062972117002059788) (lf 12953329821) (lf 12953329821)) (node (lf 118211661586583) (lf 13556596772) (lf 118211661586583) (lf 118211661586583)) (lf 2105567) (lf 7896161305839299887120))) (node (node (node (lf 22541666230281) (lf 864783491727196200) (lf 22541666230281) (lf 22541666230281)) (node (lf 11289668611578869858322) (lf 122608834625586) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7047258181) (lf 990902974870536252) (lf 7047258181) (lf 7047258181)) (lf 3408183)) (node (node (lf 13892706439) (lf 9150449853951027707962) (lf 13892706439) (lf 13892706439)) (node (lf 1597507) (lf 1062924286098178056) (lf 1597507) (lf 1597507)) (lf 110016824868412175078228012) (lf 3408241)) (node (node (lf 8043618171440365453450) (lf 860280996443275272) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12322920488879339945998) (lf 8117450174931155845132) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16577781943) (lf 138549404860460)) (node (node (lf 1368103) (lf 111063492804628) (lf 1368103) (lf 1368103)) (node (lf 51133398278219) (lf 11140481062) (lf 51133398278219) (lf 51133398278219)) (lf 8658034753) (lf 783709901133545496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963853888912982040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333122667058085896) (lf 122608834625572) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 68725718605853) (lf 8707854088174666743850) (lf 68725718605853) (lf 68725718605853)) (lf 3326217)) (node (node (lf 5033271307) (lf 927837185984806956) (lf 5033271307) (lf 5033271307)) (node (lf 2040001) (lf 1062972120760156228) (lf 2040001) (lf 2040001)) (lf 15638257831) (lf 3227973)) (node (node (lf 115459056910483) (lf 13825065036) (lf 115459056910483) (lf 115459056910483)) (node (lf 12027664488512300269574) (lf 7453367386077380771848) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040714415) (lf 3359103)) (node (node (lf 270363) (lf 1044940126038065160) (lf 270363) (lf 270363)) (node (lf 133605092925651) (lf 491540) (lf 133605092925651) (lf 133605092925651)) (lf 16846250203) (lf 14228676692))) (node (node (node (lf 1409359877) (lf 9150666008041444212760) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 1044926379995160614) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 778327) (lf 111063828348996) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 24740957921293) (lf 136347495530540) (lf 24740957921293) (lf 24740957921293)) (node (lf 35738222026797) (lf 1062972121162809418) (lf 35738222026797) (lf 35738222026797)) (lf 132506789388457) (lf 3539279)) (node (node (lf 10268893319) (lf 117661971955796) (lf 10268893319) (lf 10268893319)) (node (lf 15637979273) (lf 945832893064970252) (lf 15637979273) (lf 15637979273)) (lf 8255332403) (lf 89620667007004)) (node (node (lf 1564823) (lf 1004410478438940684) (lf 1564823) (lf 1564823)) (node (lf 5704818709) (lf 1062960569982205972) (lf 5704818709) (lf 5704818709)) (lf 16980484317) (lf 837748699420786704))) (node (node (node (lf 4764803079) (lf 105563585773596) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 14966931530) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1925351) (lf 129757136912476) (lf 1925351) (lf 1925351)) (lf 3162411)) (node (node (lf 3154255887) (lf 11677564974) (lf 3154255887) (lf 3154255887)) (node (lf 516151) (lf 8707493781512778776584) (lf 516151) (lf 516151)) (lf 16846250155) (lf 3318163)) (node (node (lf 6107144219) (lf 9298276037806919712880) (lf 6107144219) (lf 6107144219)) (node (lf 59928551710789) (lf 120955675049996) (lf 59928551710789) (lf 59928551710789)) (lf 2072789) (lf 105564055535660)) (node (node (lf 1335331) (lf 122606686879764) (lf 1335331) (lf 1335331)) (node (lf 1108007568553951382) (lf 15838576676) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056415) (lf 136349106503696))) (node (node (node (lf 9740061028098481635332) (lf 11274649640) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 30239992635415) (lf 127556167467058) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778560549) (lf 1062977062656868412) (lf 6778560549) (lf 6778560549)) (lf 3522871)) (node (node (lf 1224988445433233416) (lf 9150548933142830039098) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 680003) (lf 765686707470549000) (lf 680003) (lf 680003)) (lf 1135039063399416036) (lf 3506545)) (node (node (lf 33537319477261) (lf 105012487667720) (lf 33537319477261) (lf 33537319477261)) (node (lf 13893197967) (lf 8560181039900245147660) (lf 13893197967) (lf 13893197967)) (lf 1693423836756623464) (lf 13087719478)) (node (node (lf 88859811084653856798556166) (lf 122609640030228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 138003542139091) (lf 120957419880486) (lf 138003542139091) (lf 138003542139091)) (lf 17249018097) (lf 927825091356885016)))) (node (node (node (node (lf 1335429) (lf 1134990677303197720) (lf 1335429) (lf 1335429)) (node (lf 127554691580040) (lf 115455096930340) (lf 127554691580040) (lf 127554691580040)) (node (lf 68725718491165) (lf 14093533234) (lf 68725718491165) (lf 68725718491165)) (lf 3375377)) (node (node (lf 10403029131) (lf 12214255660) (lf 10403029131) (lf 10403029131)) (node (lf 16711688345) (lf 945864779774967878) (lf 16711688345) (lf 16711688345)) (lf 16577781927) (lf 3162439)) (node (node (lf 10182728842672787832836) (lf 14362001484) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14430101703) (lf 8707773004689676255240) (lf 14430101703) (lf 14430101703)) (lf 1657386792662171752) (lf 3539327)) (node (node (lf 778255) (lf 76972189450252) (lf 778255) (lf 778255)) (node (lf 8043744303020015894674) (lf 14093533204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2072701) (lf 16107462768))) (node (node (node (lf 2483134469) (lf 756690504405811228) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898317) (lf 909832139498405930) (lf 33538124898317) (lf 33538124898317)) (node (lf 1827023) (lf 111063962566726) (lf 1827023) (lf 1827023)) (lf 3490079)) (node (node (lf 81000833945388945089052676) (lf 14227767340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 68723570860077) (lf 1062964968028889170) (lf 68723570860077) (lf 68723570860077)) (lf 16712016041) (lf 3293523)) (node (node (lf 14429642899) (lf 138552693194836) (lf 14429642899) (lf 14429642899)) (node (lf 50033081294923) (lf 91268860657676) (lf 50033081294923) (lf 50033081294923)) (lf 1990867) (lf 864780749122306076)) (node (node (lf 2214830105) (lf 909832137485139980) (lf 2214830105) (lf 2214830105)) (node (lf 14295916741) (lf 11140382756) (lf 14295916741) (lf 14295916741)) (lf 1007727) (lf 1134986279256424464))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971407) (lf 14764728412) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990891) (lf 945866977925742642) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 5301723143) (lf 136351119769646) (lf 5301723143) (lf 5301723143)) (node (lf 1564855) (lf 909801896485748744) (lf 1564855) (lf 1564855)) (lf 62129722662989) (lf 3178857)) (node (node (lf 10537361547) (lf 1004379691844468744) (lf 10537361547) (lf 10537361547)) (node (lf 59928551710733) (lf 891789696731414540) (lf 59928551710733) (lf 59928551710733)) (lf 8121147479) (lf 119857706909740)) (node (node (lf 417827) (lf 12818202644) (lf 417827) (lf 417827)) (node (lf 5839167513) (lf 1044942872669356068) (lf 5839167513) (lf 5839167513)) (lf 1958111) (lf 7895909108658213191704))) (node (node (node (lf 10268778631) (lf 102265856147496) (lf 10268778631) (lf 10268778631)) (node (lf 12282290327) (lf 122608834625596) (lf 12282290327) (lf 12282290327)) (node (lf 15906676933) (lf 8117513256112264724548) (lf 15906676933) (lf 15906676933)) (lf 3178813)) (node (node (lf 9731956877) (lf 138550948364346) (lf 9731956877) (lf 9731956877)) (node (lf 1728707) (lf 9127297032) (lf 1728707) (lf 1728707)) (lf 138554573168868) (lf 3408249)) (node (node (lf 51131384569869) (lf 891817738707189768) (lf 51131384569869) (lf 51131384569869)) (node (lf 1695889) (lf 8707773006888699510796) (lf 1695889) (lf 1695889)) (lf 2040041) (lf 864793393975787578)) (node (node (lf 127005338443943) (lf 129749620613140) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410684874907) (lf 7453367402570055188518) (lf 120410684874907) (lf 120410684874907)) (lf 3162371) (lf 1134990677302935576)))) (node (node (node (node (lf 1597575) (lf 116558433779736) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 127550328922148) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 139103053766813) (lf 13153894460) (lf 139103053766813) (lf 139103053766813)) (lf 3522833)) (node (node (lf 13624270987) (lf 12482723884) (lf 13624270987) (lf 13624270987)) (node (lf 67624059232307) (lf 1044943978019749958) (lf 67624059232307) (lf 67624059232307)) (lf 66528037642281) (lf 3342663)) (node (node (lf 10182981046450943836164) (lf 16643981388) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8486466157489704943750) (lf 882782497342128140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175194349) (lf 13087408144)) (node (node (lf 1319055) (lf 1004393985764278284) (lf 1319055) (lf 1319055)) (node (lf 1744981) (lf 107756703334420) (lf 1744981) (lf 1744981)) (lf 14020102025499227553884) (lf 16913031292))) (node (node (node (lf 4630814725) (lf 10469343260) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 1564732) (lf 59927477723173) (lf 59927477723173)) (node (lf 942183) (lf 115462277578826) (lf 942183) (lf 942183)) (lf 3227941)) (node (node (lf 86321394720901) (lf 14630469676) (lf 86321394720901) (lf 86321394720901)) (node (lf 68723839311901) (lf 1062977062656868447) (lf 68723839311901) (lf 68723839311901)) (lf 7315742763) (lf 3211609)) (node (node (lf 7896026202252887867526) (lf 138552827412566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99740291233316286277107722) (lf 7305676342096147333132) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 2040051) (lf 1080953531236483100)) (node (node (lf 4362346521) (lf 1004423672578670604) (lf 4362346521) (lf 4362346521)) (node (lf 5839151175) (lf 409636) (lf 5839151175) (lf 5839151175)) (lf 115457138689183988937637950) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 15571083368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1990819) (lf 990899676335603772) (lf 1990819) (lf 1990819)) (lf 3162419)) (node (node (lf 11745239183) (lf 131953610063926) (lf 11745239183) (lf 11745239183)) (node (lf 11806492703664705601568) (lf 9127100424) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 68726792233005) (lf 3244397)) (node (node (lf 14698111123) (lf 105012487553032) (lf 14698111123) (lf 14698111123)) (node (lf 59929625468941) (lf 1062926485121630220) (lf 59929625468941) (lf 59929625468941)) (lf 16712130775) (lf 131952334995500)) (node (node (lf 10773348923201055662114) (lf 122608700391444) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 189121772027928) (lf 1044956066809085988) (lf 189121772027928) (lf 189121772027928)) (lf 8658067577) (lf 756688303235072024))) (node (node (node (lf 10268778629) (lf 116559507521576) (lf 10268778629) (lf 10268778629)) (node (lf 1499305) (lf 1004411581708681284) (lf 1499305) (lf 1499305)) (node (lf 7986815079) (lf 8707809069770579001418) (lf 7986815079) (lf 7986815079)) (lf 3408193)) (node (node (lf 720655664502898824) (lf 116561118134336) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11953940561512599404548) (lf 115457848393736) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7449731119) (lf 3539321)) (node (node (lf 85837127663781805736230924) (lf 909801897895477256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728595) (lf 294932) (lf 1728595) (lf 1728595)) (lf 8389615675) (lf 1080966176089964602)) (node (node (lf 8486285992611741450374) (lf 105014769303588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9224371956933029609626) (lf 107763548586026) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260675) (lf 837753098675372056))))) (node (node (node (node (node (lf 155653) (lf 9150449835259330035736) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 122608700391460) (lf 57727112241189) (lf 57727112241189)) (node (lf 51133398294557) (lf 129753781469226) (lf 51133398294557) (lf 51133398294557)) (lf 3178761)) (node (node (lf 6198790635083801870468) (lf 138549740404776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16711606425) (lf 990899676537126980) (lf 16711606425) (lf 16711606425)) (lf 16040927463) (lf 3547567)) (node (node (lf 5570453523) (lf 136352327729216) (lf 5570453523) (lf 5570453523)) (node (lf 1026937276495052932) (lf 990866690986622984) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040943791) (lf 3441021)) (node (node (lf 120957017759898) (lf 990896930509520904) (lf 120957017759898) (lf 120957017759898)) (node (lf 102158438020455122562727954) (lf 11408850964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980598971) (lf 1335372))) (node (node (node (lf 7158066364012550996100) (lf 131951596797976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053944579064422562) (lf 1004411579695415334) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 138553297944732) (lf 15570108476) (lf 138553297944732) (lf 138553297944732)) (lf 3424537)) (node (node (lf 1155085) (lf 1116998268757737516) (lf 1155085) (lf 1155085)) (node (lf 137451705688234) (lf 990902975072010314) (lf 137451705688234) (lf 137451705688234)) (lf 132506789404841) (lf 3408207)) (node (node (lf 3691175955) (lf 136353267253326) (lf 3691175955) (lf 3691175955)) (node (lf 1630345) (lf 882782497342259212) (lf 1630345) (lf 1630345)) (lf 1153054011731837160) (lf 83567984271384)) (node (node (lf 1564827) (lf 105012756185100) (lf 1564827) (lf 1564827)) (node (lf 46734814781461) (lf 1062957271447273492) (lf 46734814781461) (lf 46734814781461)) (lf 16980599005) (lf 756683905188560912))) (node (node (node (lf 1006706695) (lf 9150422815860589019164) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 14966882372) (lf 1433647) (lf 1433647)) (node (lf 1990885) (lf 127557442535506) (lf 1990885) (lf 1990885)) (lf 3326247)) (node (node (lf 85771370446980) (lf 1135043453861691436) (lf 85771370446980) (lf 85771370446980)) (node (lf 1564735) (lf 7231754255613330292744) (lf 1564735) (lf 1564735)) (lf 15906726059) (lf 3490139)) (node (node (lf 10805780617) (lf 136355548954736) (lf 10805780617) (lf 10805780617)) (node (lf 1053955576127045770) (lf 108861046964236) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2040037) (lf 13087604776)) (node (node (lf 10805780625) (lf 12818087956) (lf 10805780625) (lf 10805780625)) (node (lf 135804116066455) (lf 14093533220) (lf 135804116066455) (lf 135804116066455)) (lf 2105535) (lf 116557896908816))) (node (node (node (lf 79790579942186610048679940) (lf 92364077367336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11289920813158002606098) (lf 111063492804658) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7047258149) (lf 1062960569982206012) (lf 7047258149) (lf 7047258149)) (lf 3424567)) (node (node (lf 13892968591) (lf 12482871354) (lf 13892968591) (lf 13892968591)) (node (lf 565315) (lf 91268592222216) (lf 565315) (lf 565315)) (lf 139104396091627) (lf 3441009)) (node (node (lf 1286173) (lf 12818907144) (lf 1286173) (lf 1286173)) (node (lf 12322920488879339913230) (lf 8560172032700990390284) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577650871) (lf 11678277678)) (node (node (lf 30239724216359) (lf 111057050353684) (lf 30239724216359) (lf 30239724216359)) (node (lf 104575551798932480008470554) (lf 11140562982) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 8657969217) (lf 819738698689380376)))) (node (node (node (node (lf 1106053) (lf 10201169944) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 111063492804644) (lf 11342766217) (lf 11342766217)) (node (lf 68725718556749) (lf 8707908131370195288106) (lf 68725718556749) (lf 68725718556749)) (lf 3178765)) (node (node (lf 2885902347) (lf 11677319212) (lf 2885902347) (lf 2885902347)) (node (lf 1384601) (lf 909835989198389318) (lf 1384601) (lf 1384601)) (lf 16040911047) (lf 3260741)) (node (node (lf 46730922074131) (lf 963886874261880908) (lf 46730922074131) (lf 46730922074131)) (node (lf 12027736546106338197510) (lf 7748515291257270468616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8855513644349823500462) (lf 3383707)) (node (node (lf 270351) (lf 1044909887320743944) (lf 270351) (lf 270351)) (node (lf 118211795902611) (lf 13153894420) (lf 118211795902611) (lf 118211795902611)) (lf 16846250171) (lf 14362001475))) (node (node (node (lf 2483101701) (lf 9298239960631389061144) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 12819185706) (lf 33538124898341) (lf 33538124898341)) (node (lf 778319) (lf 120959433146436) (lf 778319) (lf 778319)) (lf 3359007)) (node (node (lf 42333143965709) (lf 138546787221548) (lf 42333143965709) (lf 42333143965709)) (node (lf 35738222026781) (lf 1004423677276291154) (lf 35738222026781) (lf 35738222026781)) (lf 15638241449) (lf 3162451)) (node (node (lf 12282175639) (lf 119860995244116) (lf 12282175639) (lf 12282175639)) (node (lf 1908873) (lf 990868890009763852) (lf 1908873) (lf 1908873)) (lf 7718199347) (lf 819744752848519196)) (node (node (lf 1826967) (lf 891817738975625228) (lf 1826967) (lf 1826967)) (node (lf 51132995510293) (lf 990907372917112852) (lf 51132995510293) (lf 51132995510293)) (lf 1153060609606910172) (lf 864770297587662864))) (node (node (node (lf 4765048839) (lf 9150449837458353291292) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 14093639762) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990887) (lf 129757942218856) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 5301739535) (lf 113261375242286) (lf 5301739535) (lf 5301739535)) (node (lf 516143) (lf 74769206771720) (lf 516143) (lf 516143)) (lf 15772246187) (lf 3514795)) (node (node (lf 6107389979) (lf 105012756471820) (lf 6107389979) (lf 6107389979)) (node (lf 42336231399437) (lf 127552744914956) (lf 42336231399437) (lf 42336231399437)) (lf 1876181) (lf 10939367468)) (node (node (lf 303139) (lf 105014769303572) (lf 303139) (lf 303139)) (node (lf 1108007568553853078) (lf 120952453562404) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056383) (lf 138548129792016))) (node (node (node (lf 9740061028098951421956) (lf 1134999473395957800) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 65424633258023) (lf 107758515421244) (lf 65424633258023) (lf 65424633258023)) (node (lf 15906709733) (lf 7453376426261984362564) (lf 15906709733) (lf 15906709733)) (lf 3359035)) (node (node (lf 1224996691971784716) (lf 119859250413626) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1614019) (lf 7231889363602151653384) (lf 1614019) (lf 1614019)) (lf 131957302051044) (lf 3539313)) (node (node (lf 33537050976269) (lf 74773166522376) (lf 33537050976269) (lf 33537050976269)) (node (lf 16040714439) (lf 8707754992490189996044) (lf 16040714439) (lf 16040714439)) (lf 2040055) (lf 1080971125167358006)) (node (node (lf 88859811120682653817520134) (lf 120952655151124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121510733439131) (lf 127554489745446) (lf 121510733439131) (lf 121510733439131)) (lf 17249018049) (lf 10200907800)))) (node (node (node (node (lf 1597573) (lf 7896134288639582126104) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 122609640030244) (lf 1400875) (lf 1400875)) (node (lf 12839352759550854397980) (lf 14764703794) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3440913)) (node (node (lf 11476770955) (lf 1116992771199516716) (lf 11476770955) (lf 11476770955)) (node (lf 1116998272919339160) (lf 1004418178912763974) (lf 1116998272919339160) (lf 1116998272919339160)) (lf 15503777959) (lf 3211591)) (node (node (lf 83418980732527781374738436) (lf 1117010363385823308) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15503909063) (lf 8707908112678497615880) (lf 15503909063) (lf 15503909063)) (lf 1657395039200723052) (lf 10939293740)) (node (node (lf 86441664369572614215221262) (lf 122604941901836) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8929188018558074372242) (lf 14764703764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727732019261) (lf 16107724912))) (node (node (node (lf 4630618117) (lf 92369446043676) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 945860936517435434) (lf 59927477723179) (lf 59927477723179)) (node (lf 843877) (lf 115462009143366) (lf 843877) (lf 843877)) (lf 3522847)) (node (node (lf 81000834017446539126980612) (lf 1135023662652096556) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 68723570860061) (lf 1062972121699680338) (lf 68723570860061) (lf 68723570860061)) (lf 9150666052579048063144) (lf 3342675)) (node (node (lf 12282159239) (lf 119861129461846) (lf 12282159239) (lf 12282159239)) (node (lf 43435877294091) (lf 7231871351402665394188) (lf 43435877294091) (lf 43435877294091)) (lf 16577880275) (lf 10469269532)) (node (node (lf 2214830097) (lf 945860934504169484) (lf 2214830097) (lf 2214830097)) (node (lf 14832804037) (lf 1062940778772611108) (lf 14832804037) (lf 14832804037)) (lf 1007711) (lf 7084387473004291375120))) (node (node (node (lf 11208417415) (lf 9298113862040845713436) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 14967079004) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925315) (lf 891820483057057852) (lf 1925315) (lf 1925315)) (lf 3457327)) (node (node (lf 5301985295) (lf 9298023804341949300790) (lf 5301985295) (lf 5301985295)) (node (lf 1564847) (lf 945830694041583624) (lf 1564847) (lf 1564847)) (lf 68727060930637) (lf 3211625)) (node (node (lf 12550643867) (lf 105012487421960) (lf 12550643867) (lf 12550643867)) (node (lf 59929625468997) (lf 909804095509331980) (lf 59929625468997) (lf 59929625468997)) (lf 8121147447) (lf 360483)) (node (node (lf 1368227) (lf 6375751700) (lf 1368227) (lf 1368227)) (node (lf 8120885273) (lf 1062957271447273508) (lf 8120885273) (lf 8120885273)) (lf 1958079) (lf 85772107743256))) (node (node (node (lf 11342520455) (lf 105564391079976) (lf 11342520455) (lf 11342520455)) (node (lf 16577388711) (lf 122609640030268) (lf 16577388711) (lf 16577388711)) (node (lf 1876165) (lf 8707809066472044118084) (lf 1876165) (lf 1876165)) (lf 3277117)) (node (node (lf 9731940489) (lf 12885524544) (lf 9731940489) (lf 9731940489)) (node (lf 1613893) (lf 107761266884616) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 3424633)) (node (node (lf 85837127663781805736280084) (lf 891787499385962504) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16174932113) (lf 8707809035685718540300) (lf 16174932113) (lf 16174932113)) (lf 17249018089) (lf 102265520750650)) (node (node (lf 100617059360903) (lf 129757338238996) (lf 100617059360903) (lf 100617059360903)) (node (lf 9224371956933029675210) (lf 8707745999584586399782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3187075) (lf 783709903146827800)))) (node (node (node (node (lf 1204363) (lf 8043744270026546003992) (lf 1204363) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 12819152934) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 139103053717661) (lf 13288128572) (lf 139103053717661) (lf 139103053717661)) (lf 3178773)) (node (node (lf 11476885643) (lf 1116994970222805036) (lf 11476885643) (lf 11476885643)) (node (lf 32439015923739) (lf 1044943972181205062) (lf 32439015923739) (lf 32439015923739)) (lf 13282160193960349040680) (lf 3162443)) (node (node (lf 10182981046451145187332) (lf 16912449612) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1630405) (lf 909804095509004300) (lf 1630405) (lf 1630405)) (lf 16175194345) (lf 734172511369134104)) (node (node (lf 1564833) (lf 860280996711710732) (lf 1564833) (lf 1564833)) (node (lf 6241820755) (lf 909834881834975252) (lf 6241820755) (lf 6241820755)) (lf 14020102025499227553852) (lf 684626311150501904))) (node (node (node (lf 9463472261) (lf 1116978477548273692) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 778300) (lf 59926403915789) (lf 59926403915789)) (node (lf 942115) (lf 120959835799626) (lf 942115) (lf 942115)) (lf 3260709)) (node (node (lf 702640716170477700) (lf 16107044908) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 68723570745373) (lf 630578715964833800) (lf 68723570745373) (lf 68723570745373)) (lf 7181262891) (lf 3277145)) (node (node (lf 1253401) (lf 9298276023513268551766) (lf 1253401) (lf 1253401)) (node (lf 129207314800843) (lf 7748398199865981878284) (lf 129207314800843) (lf 129207314800843)) (lf 2072819) (lf 1116982328255512604)) (node (node (lf 4362346513) (lf 1044940126306500620) (lf 4362346513) (lf 4362346513)) (node (lf 5839151127) (lf 491556) (lf 5839151127) (lf 5839151127)) (lf 2105595) (lf 9298023783451228373008))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 15839256684) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1597603) (lf 1062957271447273532) (lf 1597603) (lf 1597603)) (lf 3227955)) (node (node (lf 11745222795) (lf 138550679928886) (lf 11745222795) (lf 11745222795)) (node (lf 11806492703664705601568) (lf 74770817515528) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 110016824881924623630630988) (lf 3342701)) (node (node (lf 12550627467) (lf 74773166325768) (lf 12550627467) (lf 12550627467)) (node (lf 12249124504285601103884) (lf 7305793435686459179020) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16577880279) (lf 131954482479148)) (node (node (lf 88255274378863047984037892) (lf 108864469516308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 189124053745688) (lf 1062970465587003428) (lf 189124053745688) (lf 189124053745688)) (lf 8658067569) (lf 756688305382555672))) (node (node (node (lf 11342520453) (lf 117659019165736) (lf 11342520453) (lf 11342520453)) (node (lf 1499289) (lf 909834883244310596) (lf 1499289) (lf 1499289)) (lf 7047274567) (lf 3440961)) (node (node (lf 1204243) (lf 9298113881832055013440) (lf 1204243) (lf 1204243)) (node (lf 11953940565910645915652) (lf 120955406614536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194347) (lf 3187075)) (node (node (lf 121506572230797) (lf 1004413776705437704) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033618231379) (lf 107756703219732) (lf 50033618231379) (lf 50033618231379)) (lf 8255135803) (lf 12886237248)) (node (node (lf 8486322021408760414342) (lf 1564708) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9224371956382669815962) (lf 108863060230186) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3285391) (lf 102264782405656))))) (node (node (node (node (node (lf 90119) (lf 9298023787849274884120) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 108864469516324) (lf 57727112241161) (lf 57727112241161)) (node (lf 68725718605901) (lf 990885382684377130) (lf 68725718605901) (lf 68725718605901)) (lf 3211529)) (node (node (lf 1138699) (lf 837765192095219756) (lf 1138699) (lf 1138699)) (node (lf 1581225) (lf 1044942872669577284) (lf 1581225) (lf 1581225)) (lf 16577798375) (lf 3178821)) (node (node (lf 14161207443) (lf 138551351017536) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 1062924286098292744) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 3506557)) (node (node (lf 120956816408716) (lf 990866691188293640) (lf 120956816408716) (lf 120956816408716)) (node (lf 102158438020456222074355730) (lf 1062942977795899412) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846315739) (lf 1597516))) (node (node (node (lf 1089541) (lf 136349643374616) (lf 1089541) (lf 1089541)) (node (lf 1053937981793255562) (lf 1004418176765280294) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138553297895580) (lf 15838576700) (lf 138553297895580) (lf 138553297895580)) (lf 3277083)) (node (node (lf 15944059559947) (lf 622636) (lf 15944059559947) (lf 15944059559947)) (node (lf 137451705688218) (lf 1004423676739420234) (lf 137451705688218) (lf 137451705688218)) (lf 15638257833) (lf 3457359)) (node (node (lf 5838921751) (lf 138552290541646) (lf 5838921751) (lf 5838921751)) (node (lf 1908933) (lf 891789696731217932) (lf 1908933) (lf 1908933)) (lf 1990771) (lf 13087473688)) (node (node (lf 1826971) (lf 882810539720867852) (lf 1826971) (lf 1826971)) (node (lf 6241820741) (lf 945866977925742612) (lf 6241820741) (lf 6241820741)) (lf 17249050861) (lf 756683907336044560))) (node (node (node (lf 1543577607) (lf 864776895462899740) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 13288333382) (lf 25841409253391) (lf 25841409253391)) (node (lf 1876163) (lf 129756465823826) (lf 1876163) (lf 1876163)) (lf 3424553)) (node (node (lf 85771571798148) (lf 105564793733166) (lf 85771571798148) (lf 85771571798148)) (node (lf 532543) (lf 7453115184498247565320) (lf 532543) (lf 532543)) (lf 16040943819) (lf 3539291)) (node (node (lf 87971199107208) (lf 138554572243056) (lf 87971199107208) (lf 87971199107208)) (node (lf 1053962173196812426) (lf 111060070252556) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2040021) (lf 100066497314860)) (node (node (lf 12953329817) (lf 6375637012) (lf 12953329817) (lf 12953329817)) (node (lf 1108007568553951430) (lf 14764703780) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056439) (lf 117657408552976))) (node (node (node (lf 9739988966106397196292) (lf 954855485616783400) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11289920815357025861650) (lf 115461539381298) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7315693637) (lf 1062964968028782652) (lf 7315693637) (lf 7315693637)) (lf 3473719)) (node (node (lf 1187857) (lf 1135009369000869946) (lf 1187857) (lf 1187857)) (node (lf 581699) (lf 8707610875103090622472) (lf 581699) (lf 581699)) (lf 139104396091621) (lf 3457393)) (node (node (lf 33537051025429) (lf 9127583752) (lf 33537051025429) (lf 33537051025429)) (node (lf 13893198023) (lf 8707745985290935238668) (lf 13893198023) (lf 13893198023)) (lf 9150697582724241866934) (lf 13087653934)) (node (node (lf 30239724199943) (lf 115461539381268) (lf 30239724199943) (lf 30239724199943)) (node (lf 104576584825608357357895706) (lf 107763280150566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249050865) (lf 837753097467297816)))) (node (node (node (node (lf 1138821) (lf 1080947480969445400) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 111057050353700) (lf 15637749927) (lf 15637749927)) (node (lf 51132995575837) (lf 491570) (lf 51132995575837) (lf 51132995575837)) (lf 3293453)) (node (node (lf 5033517067) (lf 1116988373152940076) (lf 5033517067) (lf 5033517067)) (node (lf 2039977) (lf 909835982755938374) (lf 2039977) (lf 2039977)) (lf 16040911015) (lf 3293509)) (node (node (lf 46731190509587) (lf 14227767372) (lf 46731190509587) (lf 46731190509587)) (node (lf 12027736550504384708614) (lf 8117450172732132589576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1974385) (lf 3408255)) (node (node (lf 778273) (lf 1062924286098661384) (lf 778273) (lf 778273)) (node (lf 120410953375891) (lf 13288128532) (lf 120410953375891) (lf 120410953375891)) (lf 16846119099) (lf 14362894422))) (node (node (node (lf 4630585349) (lf 9298275989428408090648) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 11409285162) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827035) (lf 127556503011396) (lf 1827035) (lf 1827035)) (lf 3440927)) (node (node (lf 42334217707533) (lf 13825065004) (lf 42334217707533) (lf 42334217707533)) (node (lf 68723839311931) (lf 1044950575089516626) (lf 68723839311931) (lf 68723839311931)) (lf 16712081641) (lf 3195219)) (node (node (lf 14429659287) (lf 131955623329876) (lf 14429659287) (lf 14429659287)) (node (lf 127556637982856) (lf 1044912086343516172) (lf 127556637982856) (lf 127556637982856)) (lf 2023667) (lf 878301993364799516)) (node (node (lf 1826959) (lf 891789698409218060) (lf 1826959) (lf 1826959)) (node (lf 121510330785989) (lf 1062970465587003412) (lf 121510330785989) (lf 121510330785989)) (lf 1056879) (lf 79169937834000))) (node (node (node (lf 11208302727) (lf 10469605404) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 14966997074) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1892547) (lf 115454224334898) (lf 1892547) (lf 1892547)) (lf 3260715)) (node (node (lf 3154239499) (lf 9150512897748741242926) (lf 3154239499) (lf 3154239499)) (node (lf 1581247) (lf 9126969352) (lf 1581247) (lf 1581247)) (lf 1941613) (lf 3162467)) (node (node (lf 85232590957988797898440714) (lf 860264503768612872) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 59929625469003) (lf 129751768203276) (lf 59929625469003) (lf 59929625469003)) (lf 1135043461781422292) (lf 113260637044780)) (node (node (lf 319523) (lf 1564692) (lf 319523) (lf 319523)) (node (lf 9076798001593970114710) (lf 909834881834975268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023663) (lf 6862891440528599253016))) (node (node (node (lf 92918464454791) (lf 100066832859176) (lf 92918464454791) (lf 92918464454791)) (node (lf 11437512784544503578646) (lf 122608700391484) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1908965) (lf 8707755023276515573828) (lf 1908965) (lf 1908965)) (lf 3391803)) (node (node (lf 1224996691971784712) (lf 131953878499386) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1630403) (lf 8707628889501600137224) (lf 1630403) (lf 1630403)) (lf 138554573168874) (lf 3252619)) (node (node (lf 51129237020685) (lf 882780300131205128) (lf 51129237020685) (lf 51129237020685)) (node (lf 8781650092016033906830) (lf 7748542315054057996300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130793) (lf 1116999922186387510)) (node (node (lf 100617059377319) (lf 127556167467028) (lf 100617059377319) (lf 100617059377319)) (node (lf 121510733373595) (lf 129753513033766) (lf 121510733373595) (lf 121510733373595)) (lf 17248952513) (lf 1080947480969183256)))) (node (node (node (node (lf 1138823) (lf 113259898847256) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 120952655151140) (lf 32438747504683) (lf 32438747504683)) (node (lf 139103053766869) (lf 15570108466) (lf 139103053766869) (lf 139103053766869)) (lf 3457297)) (node (node (lf 13624254603) (lf 102259682132012) (lf 13624254603) (lf 13624254603)) (node (lf 1531963) (lf 990900776048754758) (lf 1531963) (lf 1531963)) (lf 9076870068535266164902) (lf 3227975)) (node (node (lf 10182981046451145187346) (lf 14630469708) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 14430036103) (lf 76968230027276) (lf 14430036103) (lf 14430036103)) (lf 1657395039200723048) (lf 89619861700624)) (node (node (lf 1319067) (lf 105012755988492) (lf 1319067) (lf 1319067)) (node (lf 8929206032956583854226) (lf 15570108436) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 70926889492541) (lf 16644595832))) (node (node (node (lf 2483200005) (lf 85767007600668) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964941) (lf 1044940128319766570) (lf 59926403964941) (lf 59926403964941)) (node (lf 942181) (lf 127556637229126) (lf 942181) (lf 942181)) (lf 3178789)) (node (node (lf 81000834017453136196747268) (lf 14362001452) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 35738221912093) (lf 1044956066809110620) (lf 35738221912093) (lf 35738221912093)) (lf 1925227) (lf 3424599)) (node (node (lf 14429642887) (lf 131955757547606) (lf 14429642887) (lf 14429642887)) (node (lf 99740291233317385855918146) (lf 8707610877302113878028) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16846315731) (lf 10940022812)) (node (node (lf 4362346525) (lf 1004418175020449804) (lf 4362346525) (lf 4362346525)) (node (lf 120960574963908) (lf 11408850980) (lf 120960574963908) (lf 120960574963908)) (lf 974959) (lf 102264245534736))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 15570821224) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1925283) (lf 909834881834975292) (lf 1925283) (lf 1925283)) (lf 3506479)) (node (node (lf 9731956875) (lf 12214435894) (lf 9731956875) (lf 9731956875)) (node (lf 1581121) (lf 990866690986377224) (lf 1581121) (lf 1581121)) (lf 68727060930605) (lf 3309929)) (node (node (lf 14698127515) (lf 74773166194696) (lf 14698127515) (lf 14698127515)) (node (lf 51132458639373) (lf 945832893065166860) (lf 51132458639373) (lf 51132458639373)) (lf 7986667575) (lf 1335340)) (node (node (lf 1400995) (lf 14965768212) (lf 1400995) (lf 1400995)) (node (lf 8120868889) (lf 990902974870536228) (lf 8120868889) (lf 8120868889)) (lf 9445859000902036996286) (lf 9150287705672744402968))) (node (node (node (lf 9731907717) (lf 11274911784) (lf 9731907717) (lf 9731907717)) (node (lf 1107989974220062870) (lf 127556167467068) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892455) (lf 8707908145663846449220) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 10805715085) (lf 1135012667535753280) (lf 10805715085) (lf 10805715085)) (node (lf 55531042086981) (lf 108860778528776) (lf 55531042086981) (lf 55531042086981)) (lf 7584211023) (lf 3449251)) (node (node (lf 85837127663781805736280076) (lf 1004411577682149384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1974417) (lf 8707854071681992327180) (lf 1974417) (lf 1974417)) (lf 2056315) (lf 12483584058)) (node (node (lf 6715398561535624495238) (lf 91265840758820) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8191345281055680184474) (lf 8707908129171172032550) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195139) (lf 95667712540696)))) (node (node (node (node (lf 1335435) (lf 117657945423896) (lf 1335435) (lf 1335435)) (node (lf 129205167055019) (lf 14966636582) (lf 129205167055019) (lf 129205167055019)) (node (lf 138553297944788) (lf 13556596796) (lf 138553297944788) (lf 138553297944788)) (lf 3277077)) (node (node (lf 13624369291) (lf 105558217064492) (lf 13624369291) (lf 13624369291)) (node (lf 67623924949035) (lf 1062958370959122502) (lf 67623924949035) (lf 67623924949035)) (lf 13282196222757368004648) (lf 3244363)) (node (node (lf 1237015) (lf 116562057658446) (lf 1237015) (lf 1237015)) (node (lf 15637995717) (lf 1044912086343385100) (lf 15637995717) (lf 15637995717)) (lf 16175177961) (lf 89620398571544)) (node (node (lf 1826977) (lf 12818939916) (lf 1826977) (lf 1826977)) (node (lf 5704933445) (lf 945863679390810132) (lf 5704933445) (lf 5704933445)) (lf 14020102025499227422780) (lf 83572547584016))) (node (node (node (lf 13221568645) (lf 7600842270470639566876) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 13153894463) (lf 59927477723149) (lf 59927477723149)) (node (lf 106994141370981130044981282) (lf 127556905664586) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 702640716170477700) (lf 16643981356) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11658630518499585654812) (lf 630578717038575624) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 16040960235) (lf 3391835)) (node (node (lf 1677893641) (lf 131956025983066) (lf 1677893641) (lf 1677893641)) (node (lf 120410416439435) (lf 8117333081340843999244) (lf 120410416439435) (lf 120410416439435)) (lf 1990869) (lf 92369915838504)) (node (node (lf 10805813401) (lf 1044912086343999500) (lf 10805813401) (lf 10805813401)) (node (lf 103367511432038389123694614) (lf 13153894436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2105591) (lf 9664299024))) (node (node (node (lf 13745036271623) (lf 138548935098396) (lf 13745036271623) (lf 13745036271623)) (node (lf 8781505959233624260750) (lf 15838576735) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929278100447367282850) (lf 909835981346619452) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277107)) (node (node (lf 13892706443) (lf 864793388137316410) (lf 13892706443) (lf 13892706443)) (node (lf 1441222253865320480) (lf 882780298319003656) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 110016824881924623630630956) (lf 3285391)) (node (node (lf 14698111115) (lf 122604673597448) (lf 14698111115) (lf 14698111115)) (node (lf 1695823) (lf 7453367388276404027404) (lf 1695823) (lf 1695823)) (lf 16577880247) (lf 136350381572140)) (node (node (lf 10773348921001831055364) (lf 108858027065364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 189124053729304) (lf 1062977062656868388) (lf 189124053729304) (lf 189124053729304)) (lf 8658067521) (lf 7822176175558769311768))) (node (node (node (lf 10268844169) (lf 119858042454056) (lf 10268844169) (lf 10268844169)) (node (lf 2039991) (lf 1004413780731969604) (lf 2039991) (lf 2039991)) (lf 7047274535) (lf 3473729)) (node (node (lf 3422724115) (lf 117660629778496) (lf 3422724115) (lf 3422724115)) (node (lf 97926681115943859833552900) (lf 127552476479496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16175194343) (lf 3219847)) (node (node (lf 121506840682637) (lf 945860934235734024) (lf 121506840682637) (lf 121506840682637)) (node (lf 102158438020456222141603906) (lf 111055640756244) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980599027) (lf 13087801408)) (node (node (lf 8486322024707295297670) (lf 1826852) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1810525) (lf 115460130095146) (lf 1810525) (lf 1810525)) (lf 3293443) (lf 9150422813661565763608))))))
set_option maxRecDepth 524288 in
private def p19837 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19de36686c48c331b3430c400b8cee002a320c6770c81184633b86108c1719dc30545ff8d9617fa307c6cb0c1d1ace36586b28dbf1ba437346a78dd21a9a32ac6e90ca9192637486488d6f1bdc35b46d18e061c0235fc7030d7d19be381866e8ca31c0c32846338e1a18ca300c70d0c011a8e38686a28cdb1c3433646618e1a19820a7c6df029d1af636f86bc8ceb1b7c33a469f8dde1a7a35dc6ff0d7510fe37e843e8be71bf42f946ad8dfa1ab22ddc7130b751b3e38785ba8c6b1c442dd46338e1616ea21fc6cf087d18c6368843e832b18cc0ca462f8c620652316c6350329189e31781948c0318b40ca414f8c4e053a005c601001517fe2ff800a8bf717ec00545f78bee002a2f9c5f300150a8616482a0877f10ac1df4361885a0d821b2c42d06c90ce6174833886770ba419d433785d20cda1c2c2eb07092eb61d58bac9a470bb46944ca3885e328a68dc2d11a35342e0ea8d0a99070bb464148a583ae2292681c2d11a05336e1788cda99bb0bc466e4cc985e23322656c469195933561788cd499870b9c6614ca585aa329264ec2d11939096616a825884bf0b5412f436f88660dba111c1d70445089e0eb8226844b075c11243f5885e0fd2182c2ed06090d0e178834286830bc41a0427785a609da1c8c2f307210a9616882a485470b4415141fd83aa07f20fcc1d503f107fe0ea81fe8453075c114439985e60e621c9c2f3072507de0ea81f6879f10c41e743cd88620f321e5c431079508ae0eb822a86370bbc18d434585e20d121a3c2f1068d0e5e1798396878f10c41e343c988620f221fec42f07f90fe621783f887ef10bc1fb43fb885e0fea646c2f11919344e1778d229a130bcc6844cfd83ae33f222ec45d1a2534e60e18cec995710c46554ca183aa3282312c6f70c49096e0fb81fd091e096a69bcc9103fa122c1974d3580720bf2699ccf305f9191e37b864691c704bc47181468ccb1bdc3324d3180a206c2697c5010a4934b607f88449a57070c17041c7838e0b82694c4730609349e27284e708bd328e0af8ca29a4b013c02c832e84ab175c12a81b09a47016424a831a81c3038406e802485fb0b9417e4d21972a308c0b68b4a9a3f0b5406d8ca49a3b04bc68a40d782be035c0d8462b8d0a18aa68dc5850549346610f82a49a2f0f4443e489d87ae0f4440f44ff89fe13f422f46f58dee1bd2426c48b096921161728039023233cc17e483d913a213442282ab107934562188561062a0f32471c4311922342c2b083cc900b201415687fe914b0bc4266845e913b238c45282ad1139344e227801b03f90a9e16882a69a23005400d80849a1f341c6854d0d80320212685c04f03f9342621784310721341e249848f0bad09960e9826491c70ac415b88e29a0b08fc5914d038b0a0a9a662c5e719890e5617983949a0311f4025849f00d633fe36b86098d96182264ac1d5091607e2329cc950ca5180e065824e89031204294826d087e07b430186d085530b441544cfd899a0284114425d85aa097267dcb39168208d45a74b7788c6127a5b9c5090a0a117a5b8c1d1011208725b3c32f06da0c6a5b1cb7116ce2d8c1a58b7696cf2dc45b9834916cd33e623182fc96e70d3c5b8cb7316e20d545af4cf7832e06840a3468f8d961a3a67acca702311886365862099e71a44311c6770c451646225844d0b21324624a8c9099e313e416680cb049933be38087030dc533b62f482e085b7177c16d4ceb83920b82674c469097607440448cad0436192c31b457585de10cc218831a8adf15bc2ba85d68cb71bf432d4ce799ca135c26c891c99cb229c26a88c099c704fc5c64ce1977e080c5f3426f859609ba66fc02f05f5337604b834299b7055c0a9834299b31c343294cd796f6080c5c1457f8b0215fc22f40c7898e1432061c0c3001e031a0fdc1d503f5335604b8344992307546484cd388de15cc25a4cd18b06106c2d64ccf82960f9a666c4f90a2d332e27c81e5049d332604b8346998f0b442c68cc589fa175a0c4c0db039203ea0c3c187032e06220efc46503bd330e241804d061d330610181dd197f01a465ec6390c0f1bfc3034cbb839a077a65cc6db0c7532de10481dc996b17d43434cad839a00cc6564cb389721382658c2fb09c632be34586db8dde1b6a656c23d03c11a7634e86fd0d0d32ae2b28139079532a608d8ca78c7a187e36f861e8c1b1a7437e860c994b140412e4ca38b060fe264fc2f1193d3286245820f04e601540fe4c9f899a02841a24c9d8b1a0a92649c3c50acd190e24f8c930c85326e16a825a993310cc285836e8c8b08d45dc46038c06191264bc5bb0a2e1c2c64ac70d0dc11a4e37e869c8beb17d43494c938dfa1b4a325c6fd0c951b561a78c2c8d6304bc0d845fd8bfa1ac234ac47d061917e62fc86d48cbf17f432f465d8bf21a5212bc2d504ad193637e86428c2f1974377864c89e71ba430b44ef826604dc012413589e6110c2774131826a04c40124129825604a401242e1859e0b82648c05903f90b7616382dc991f2c8c5e58237176d32360a98157068d322e1ac8c5699130d641aa8b5883bb07340ee4c878b8a16f40aa82a6990b17142e1805100aa06c2641c04106092eb61cf83a717592c5e6408c83005200b458b4c8399022b340198abc990300ac0188037157d31fe11f8235167131f611a823b176d) (ReplayFast.packedGroup 6 0x75412c45a18af61682334c03703b1198e0d083fc8c9303546b7445d825e051a150c5bf0b9e149214bc06b02ef32f465d414982c2163c1fc41379a6e0b7a093c557024e09c206bc1c901b6035c6e88c9a81af035c1bb8ced19d5035e1448ced01ae07241458377026e036c04a8dd303c60a1c10a80a5128a251c41288bd04f2236c6de86630ca205241708241057a376c42d4149917a085405288ef0566090209bc289026e09e40e480db01ae02546e982870516052445f82e11af60a5c42e8ddb11e105260e480db01ae02546e982870fe204dc13c81e3014a0b8422e886b10de36f433486630c5219bc1508dc3029205540b0883510fe06cc15e840b02ed0a864358215045221cc225857b056607f415081491909117606b81c90516025414380db1ba60ddc13c82e10b86126c6eb822908ba33b409a8dba88bb036c0e48ca11b5e366209bc7f103920a2c06d80d7012a374c0f1828703ae33b413c845d19220b844a4888511ba16fc24d8dbd1b8e199c1eb8649079a24cc105813709de0c0402e86fe8fe333b441482791b9a0724145837701b6035c04a8dd3050e33b46ec8ddd045213143f84ddd8392036c06b80951ba60a1c17087d51bb705546e14dd99b9a072414580db01ae02546e9828702ca366441387ed09360af46124dcd850e1f826ccc48b1b991fc604a82290fe2110c24d8d989baf110c2628d99909a313214bc297056636641144dd588d60bf26e1c5bd190a07f41538dc29ba709746e8c5c105c1373e27783cc9b9b07f400680c49b9715542b54dc787aa24ea675cceb19ce22f20c4c40b080a24ca06bc1890102035a6dec1211b7315541384db5969a08f45e44ceb99ce251c26d891898d70ec41fe40d7831233ac2f685ef065a036c2e0825d009e16f40e48db519da0b3c144827906521174685844108960dcc2748c9f1b7a0a9c0c08dc71b72035c2128b63109e246443b88a711ca0ac4673849b18d536f60eb809d1b7a08a26e4c3d507ae24aa6e3c8bf128a252442e84d7057a309a6e2c139079d370e22582289b8305440c04dbf8212041c0d848c589b2135446247ef8fe613543f7482b905613644164d9587120f1a06bccfd0452007404e80d71b2a0ff26dec15900ee00926ddc49b189920ae26d84d7101d1fc6415882f0fe21ffc26b82b3184d36e62138b631b6f36dc48d4b639abe2d8a6dbc80d07ae243a6dacc9b04ae142414382791a1535ee45f81c90b260af46b4894509ae35ea6d9c00d002e03126d8c155030135562ef8579080e35526d7c2d102aa06c26d6c155055136ae11789fc9b532ef45a0822f17f136460938d909b4f0aac10b8d429b4b13141134da382aa340a678c1bd19e2179466c867905bd18be31780ec9b4300f405e4d9f87120f2a0f6c04903d9364e2858d929b3b15e42d04d9b82720f32335c66b0b7536662628c269b2f0bcc17883f69b2b0e2409d4d9381ca09726c8c55704dd1aae31686aa8c5718ac2cf4cdf81ca337a6c7c6110d2136362fc86889a4717342d646778082348a1f3c67707cd362e06680ec9b13353c17e4d5b89aa356a6c3c5ef19d536160a881530049360e09783cc99db0724676462f89e618ba6c0c6bf0d4935fe0a881849afb16fc2e385ac8dbb138c30886dc9a8b177c15c8d449af704d46134d7996962d0c1a48b469aef085c5fc4d75869a30c26b9c55d0bad35c61998d6f89f60d8a6b6c589054d35ae0e18d698bde0b82126c4fb0499359e24f8d658bf218e26b1cc8d06dd358601a80b69abf357c1ab83511855357e616834d187935762c682a89ab7032c27c88e29ab317a40e34d57898a0892358c4310d61355616e85a11aa71b4433d4d45837a02bc6a24d5184ae097428282289a9f19043484d4d8afa0ccc1f3436581aa0d926a5c58f07f935261fe83fb0712109a6a3c1c501f5346627b8d189a8b0b7469b80ec8e1313e469e8cf90a2918ae31587089a8705342be82a09a83066c0d481469a7f013c0fd451982ae0fea0bac11102e9144e28c85af0a2534f60db8d3b8bca0b7269bc6190d0134a606d8c9a9a3303341b14d0f8dbe145a682c097018933e634186ec99d3140464d4cdf8a16326a667c4fb049d186e077861b0a2d33161038bc8998311b425a4cb1832a18d2471c0ed0a2a186e30d86ec8e27005c042471186260f32387c0cd01dd1c365a68c4d046e300a385c50104b11c0e580846715e9095616a82548e030b94658425b83aa096a37fc1d51a6d1bf60ea88e28903073c24046f783aa343a377c02d1981035e21780d68dd30b5468c46e7805e33e22c0c58119891b3611d8d048c070b3430142db858e0b6a365c23d19d11b161728cde8d2b10a4667468585ce1a520efc1cd03bd098e0e9826283b307340ec42df858e0b7a126c2cd049908660e88218843b074410e421b83a2086a184c2e706110c3e173830e84e30b2c13841ed839e07b20f5c1cf03d5093e166824e84970b3412541db839a076a0f0c1cd03c1099e0e9826685b30b1c16c42fb85ca0bea17cc2e505f10bfe17282fe87070bac1c1430b85ce0c2a186c2e706190c46173831086ff0bac1bf438785d60e1a1c0c2eb07010f9621483e487cf10a41f34363885a0d8a316c6850c591a0e34286828cd71a1433546598d0a196230dc6850c35065636681948c531b3431446a18d9a1a82354c6cd0d51)) (q (ReplayFast.packedGroup 6 0x15946e242bf806600b45624261820a099c13081e084c700dc14c80ff043a193c325865f0c6e099c21b81e082d30074062408d80763752043c9fd011a0e6c520803b08d6098c4d18991134a05a407f81e10c6e18fc31d86410cb6188436d811b02e2021c4dc8267076214b44da426394760e6c53342618cb618da115c2ff0d2219040f0421988d600ec0f0410388d600ec6ee408d947627f40e88103134e268c4c8803b08d603fc0b481e10c6e18fc31e863b0c72190432d86210d1e19d436d85f90432099c21d8527011a270411585690ae626f41028b76845711c44b1854f1372164c0b882c2811b196c325894d011a17dc1a583ab05fd086607f808703d30eac08d4087853217dc4ce80ff05ca0b4c16a82cf02e20ad415689b903d227042d588d51192098404341e9869612e4271408783a2073c16882d503d2079c31885f3096e021c1154169845a08ec4ce8dc31381040e4fe82bf1481023633a80ff03a20b1414c84bb02d2099c1318219043a165c2ca852904d607941248247011a18d443881950366040a0b4c0ff03a20b1414c84bb0432087413382c10586098c26f8249048e0234294852b0bca05a41358cb0857f299c1d589ce829f130c2784103853219d415f81bb0bbe0b7c3408679032a18cc081808d0af2053a438c2d1059e044c15d8871051a1fe2533ca671b8e28b2533c46b007608b46ee4a658d061bea530c5e305bd28de22184530a9d28d628f813489c312ec2704a33803a00440604a1d8022007405f4a1985fe32bc2704a1187fa1092503cd8903bd27be1d582fc93cf08f40ee49dd8c82076a4d9ccb909c1185e14c86168bef26742fb89b2938b11f424e498b8a660e524bfc10102311ace3598cba83a328744bf81d092b700ec017895a930b00ec6c481dc8ff700ec3fd497f85a60b541078c9492f3112c27847dd8c122552313c6650c4d074650e81d10fb925ce238854f08a613a24b5c441089613b23eecde90fba0cba4b1c4710b56153a4aac04b00d51fee6c48cba8feb025411547dd841a2372359c63f0d1e0bea2fbc2d105aa1334050822a83a311d40e844bd9aca12720e8c1d1065225921afc5cd122507460e88a1d06be1acc2fb84bc8d6700b401589c48bef01744e982d305aa08040fb800d10320c1225ecde9064e01744e984bd07760ee42fb89ef138a11f423286b307aa25ca392c64103bd1ace4b18d0107a220222fbc04b05ce0b4416a813f0ff61fd4392806b0c0e18e43598a1914d603fc0ec85f7042e021c1118a368d67077c508853307660e540088304897b2a6c4ee8a0714c200ac09f8209097a1f741e8828f1021173648d83d510190d7e0e885d1143a37a40d583cd1225074650e81d10652274c40c8a1d03a20ca419385d11bd206ac1e6839b0d66279c4c583b3076a17344bf895502020eec4c2847d12d614b41c186af0cba0c241af8de512f228361f1893493cf074419483270402274c1cd83b30b9a279c015804b027e01ac30285f50d5a283455783bb020228c6187843b0705283623e8685061e0d7c1dd8de515460ccc41149e7809608044f789e708fa0eec187869b0c82278c4e24a018bfa1a624fdc46512e7359c0ef46b3943a37a454d897313ba37a4015839b0d66281a4f1c02d03bd274e0d5819d028d273600b80c0935b0f543e34997997a077240cc2d3059e20624b1c04b08fa01ac30285f5061e0eec1d989e6929f19742fb48198a8e0a523e1c13f00d51ace104813f14c212f607f8d7a87c318dc2fa868483a337a40d582d1033a0b4c2e882d5060a00340078011004e00fc02081f703fe0804225844d08ee129c11581d1068a0d1c1af837307c20f340a38395097a26444da89ad129e04fc1dd83a1103112f62e881ab079a0e5425e82e70d6627bc4aa89c5139a274c4f38465009607341178089020a17fc0ee46b385ce0e543e1808913f61acc4ad47c385ce0e544b18a3513f60eec1d080a90f851ace173822f011207644fd863712fe17d41dd8308897b2a6c51889dd140e29845488465045e03fc29683a103ba0e1421fc6b30c7d07460d585d1132e278c174808b141a28044fd8a9b1462281c530846503a212f411781dd079a18dc1ca843f0a5a2a42500c2e9035617444ad8963131625ac0e684bd045e11941e681dd072a18dc500897e941b0ba40d585d113de27144e689d308ca073425e822f079a07741ca863713ce2806296843e93f7012c50689fb1402074407f85f3027e18140354a0d8096073450685f50be60c3c08080ff07720e545334a0d8c0a18dc03480af0cd1278e4f18a8d146625e45068a6505ce07441178089009603fc2ff8668932f26f44c889ad134626cc4a78997133a0b9c0e980ff0096023c0ef85ff8bfe18fa2e6c5cd034a0ecc1da83f89bd30b4c16a8de7892a01640ff4de585a60b546f1c3410686112c6f0c01703fd183e00b80be816f022c31f860f016d377e232803b073e37766c481e09bb711f41844dd987d233226ebc08b016d196623a86589b9b14cc2a74659876a320a30bc003000a087430b82668b7719642dd4dc785a20b546cc4dc385a20b546ab4dbb853212ec5b84d99812a088a6bdc119194e077a6b7c47d00960c3a69bc0370232329c65d4c858a5a04141c148dd85a60b5446dc04f03ed21be164857b0c65217633086788fe3353c0ee466f83ae) (q (ReplayFast.packedGroup 6 0x32b61b9850c8c1f00343074ca987aa22da631c49b117d316e13981fc90bb36f442e82dc98af00ac56f4257812a095a5ebc1a901f52f4667f806896ab2d545e8834f179d2d561a5835517ad21b60aa82a690c7036c12b486190c621b4157886096a32d541a58b5096ef2ddc5e7835316492dde1ac834b16512d6e1a68b5a955f02540604aad915a225c157889e954f065c0d180fa954703d454dc03d01812a660e081809347268c17d43e78bbe0f9a130c52d04c12536019894c89bf00cc26f470188ce1c02503c463140d21c60198870934f0d2c4d3489d9b6a3132384c5e50e111bde46e86f68e0f2274383422b88d608aa4f3c03313cd2a462318d3494e708d46dd4a6981aa35c20a6c14d1a99298e1668cca944b11ac512421b846e086a514c2b71a7918461cd8610944f00b465646e9881e2a8a0f6c20703d90afe01d82be8b1b163437446e785ca1b9a512c03b05f5288e23186c494430104682421b811212ec10d4a1f87d20d1a506cd51044527e62b28d9a93c7121424385d687f310641fc426f8aaa09ba4f0c0950122326a1fcc38907f126ee00e801101ee05fc05f43f982ae0fe24cdc1bf028d26260d081990305014e02981b093070744101896492fb341c0fe812b1a6124a60ea82ef092a15fa3e9c7d306aa0d2c63147d398b60d3c62b4707904e0f4c49c46ab899a028420d834687df140c22f409f813e0fbc1a3422b807608aa30fc09504510f9e20385791b3a3554383818b07cd18461d0861e816702cc54686ab0c22270455646118d56108c30880b303120eec0d68431033e069c4e089d1030625f44948329028e262409f87d292fb27440d68431033e0ca40a38989027e202a494c9bb006202b454c804b027e0c3c65c80668d57108c3088431033e069c21783ff0d560eec0c188151226102449a48158862215a355c3ff0c2202cc546819f034e26dc4e8818302de06b40cf8329028e1aac4c146118166108c5468a4f151a196430889d115360eec19481ad0862067c0a3881512fa207609f881e902b10c42178a0c8c23274454d81ad0862067c2178433155a2a9c1dd8329028e262409f880b103a0ccc40a44bd87760e7449440b393a202cc52284bd08c6211407e86110d13040407f8a688c2310c421783d98a660e62059ca1f1336291425e846300720bf434485f90d221844218842f07b232bc29983990022278407380f514d629544d089a5149605bc04580b293c304f40278463031202141008b77093a0f544f143d98846278409e8a1f1336013c52284bd0846118c01c82fd0d1217e434686bd0d0e17d40c48431085e10cc184893507b2278c49b849d06ee080448980850666003c1a18a4a93c710c424d820d10f927861dd8a4e9337108c1838499065d25de01b8ca91975258600082fc8d5704fc3ea44bd874212f41cd861f93c60eac54144bd93820e6c4f183a907422ab223bc43108662782211c431086629246898a1e870b10c42198a2286f70e6c190c475190506be65381ae84cb12f465d41899af611f423f8435087611dc218842f0312289c4f183b30a661aac5578399007203f400c82fd108a15d4343813f144a25dc531865b04c906be01b8118831306241bd8d7b08fa11fc21a843b08ee06b40d389f90d56042c01b8101035e046430e861f0cb618f465d820912c20c845128a6304cb09946b341af806e0bb42e981af027e2584190803f144a29cc0ea820d009e34fc43880251336025464d41899af611f423f8435087610c42198aaf03121aac0808039108a0bf434386910d5a188c1c1811b07aa151c2a589f91292377c15e8a731a2628820c4caaf1af610d42118a2913a210d421d81010072211417e8a910d0e1a443568623070a046c2a18188884710bc4e881010072211417e8a910d22188c08d81650a86108a6bdc39b08fa11fc4f18a271af30e844e84a078076281a513c4310866289c6898a9492c310c421989771a2625824cdc4310866266a6b3c20d1a15357e102820912c1343e229844509e127e6218843313f1340604a822699eb08244b44cb98c161a6a14bc049052d32de36985f5198532be1d889e28ddf01243774cad88ca32da64ac46503b92dc6262822893f311fc23e89e193f2344c50549cb9b1e0bea4e0c3b513811aae218843308fe11f44e58d1313c10d8e3558362955f10c4219847f08fa288e5118d1314f52a661948988945310c4219847f08fa28a46898a98954710bc2028916953710bc2198cdc952324c42188dc8938319640cf81a7085e27022fdc5fd0bf52a361d989e292f311044bc4a6b886210bc21983430682007422983988b3b354c2ce424d81aa0932533ccf302291aee1ed86bb0d11286616f8d0f0cfd167e6a9859e80db265c03649e38a6634224e0c181084109961348264933726c4689899a937b10bc21989b989860d024dac58f02c20aa24d6c2bb056a1fe24d3c4b908ce28624d2cd5f1af114ae58c8b91069a2e32133c52b0af6099a4d1cd8d093926764d687ca83d701340f549918c6e32b2438c23910e125366548cac91ab160c1fa48c9898a13b2438c16d1952078232fc4c30689193e22581fa8c6b13341a34631883e055c21345f7883e109c2cbc15707f9165610489e2861b11f4025830c8a5312ec11b8b7083db11fc0f6452788fa127a26fccf519590b161ac82fa8583) (ReplayFast.packedGroup 6 0x21ac43b84d91101031e063802309c614362428cd289c738d4247c81b1899031e71a83730caa008c06381d7193e23ec47283271629031e71a865500462d3c5e58c05045e21aa044c0c715862bd4381808915d1031e11b8cbf091e143406384b709c62c8c5df8b7700521c02271c2bf18ee078410484e3185e0d2c61f4089806a0222365c2370d962edc5918adb177e12ec01483590e011b2e5da8ac30d962ba2044c35901112ed61048b4d0d96300a11bc89d191e082411b48fb899237f447d4b1598fa21da40dcb0104122f2a26fc0ff09bd08de40d8237047a2b62573cae717ee2f7c1018b1495cf2ed4571820515cd2ed61048bb4849b38cc1264dc5838a2f5c0a34d3b995a34ea370c7070dc132b667c8cac9947328c32f4d5188e637c25dacbb5040e2f7a32ac3770ca9341608083a510892d9e10c8d4f144919562e485c11c6a195432c85ac8cab170471a8549004617542e485d31a0a16b42a585431be638bc1b980f301ee33b432a80bb017205f46a881b11bea387c09486719086377a32ace2f0a86152c29e84f51b6638ec5b38b731bea19c422e86549a0b17242e08d050b5935466d18d509b4f119c2318bde98ef1194234846b18ed023e116808e9a0b008c2ea85d3091e34140e0817d01e6316c0d84d0583aa37bc6d988e119f7123c0fd4cd188fe331610289fa8dbb080c36e4ac1997e2bfc5608ada997f32fc6628bb2997f08241018bec95cb04fc5ca4169802205a2560c209040a2b924dacc03184a08b45e449318a9214f427f481b958208c455f46dd80921b72370c81b12611b760168cbf1975138e31f863b0d1e1b6c51284e304622fea333c03715a102d62348cba811312ec11b80890dba02d2126c6e11095008e1bb828d0102093406d8de50cce17542e485d30b82173c4da81c101f616b4470817d0036008c6f681b118ff09ec09d49b58a9626d263ecc3118820d345a749b5936a12b41268de50b82199c2e4853d16e60bcc1788def154e0ff421085ac936b09346f288e59c5e23862a48e2a9117098c6ef48439116210a131cbc9180608c4626424d8a86170433385c904c616b41ff8cd10a96070414384f51bf20dcc714824d1451222e63e8c05045a2f2a131c5c1050e199c2e485ad0a96108471f8262907b33ec41e8bf9046e309a41ec23318fe3012131c8fb09ea1952047c08f04c519563ea8ddf108620f463e8d051116178c32a47d58faa383a421cbf9184e08c45de46e191c20ac445146718b9217044da85ad0a96108232ac8430a2909361268655128909361268d048cab250449288bf11e2246c19982ab09b23192126c6e1195a371426c891711ca242c4658da7042e19c432a824c9b8b371444646e18dc21bb433686831c62390e0dd8e3694532414445c88b1005210e37686831a7628a415588429c830ab415b88969c7f05846814e3d8562237a377c4690ddd38ee009801f018938e623684ec829b1dac3c487390f0e1de43c885550812053271bc5e505bd372647f83d51005206e6e4881a82f711ac0bd4e35897e38d2333c667097e140471ac54909d932b62f285148ccf146c25f8cad09d9092e1388667049538ce7198843055620ea719c2b7055a226a718c7f70fda208c6d387fc9bfb346c6fe8d029c5f0bbc176832e8fab06ec0db87d49c5b38b415782bb108538b647982ad10bd38ae29e8b729c53131c1b4834082eb10440ba4e218bc63882713c0cd01962332333c6550ccd389613982129c470c4c4fc4311809a0c424cbc99700d5141e2e7850707dd38862ed890689d311c42744e1f88a2115c2864e1d8bc60b7270dc84b11c20ad44834e19928a20941ea89369c2f123418d4e15869a2e92709c5e31205384606c805a97af06645eb4e0d888238326e7cded1b9d383e40181b310952d9e5b3848d065d3836221850c9c17104c20589169c13131c1a24e07812602440d84e058992089a701c09d0361380608f82769bff0f5446848fb89920892445c3d711f51b3e065888a829b10b40a6857d0d9d37e60aa8df89bfb05741134ddf917e377c4594dfb878e0ecc1974df98b9236b46fa81809bef0c4c1e34df589923402367c6bf0d9d37ce24284b49be312fc276450786260e2a1f7c50707dd2d6e6328b5b18b937be00a802101891bce3798dca9bdb0bcc17783c68e431c7c390845e9bd71d7c3b0845e8eb31d5c3ac845e9bcb075c0ea886296ff2dfc1a58b809bbf0f5c3f6438b87160f1a6eec00d03fd36361e68d8d078d375604c82269b8b22bc453889b117636060a68d8114d136ee15d883a82f304440bc4db5883614626cdc13904ed095e12b8d509b1f32e40344d8d82660e5a137c12104dd354e1fd83f502b60e52379c6d10de5120e16d8d531b3905de00b848280cb05dc0324cad888611046564d8980760bfa5e8c04b17a22712036c02d00d9120e13d81fe8623120c1884d7b82c205641cb4d71805a289c0258cbe93bb277436c4d55807632ea654c02d00662b2a3f8c6f50ad505ee01d817a83d7120c0f5418b995222fa0bdc7f1144905e60bc818b02f5353605688648003000417d4d3f80aa07f25ecc09701812cc65ea8b31069a2f6269ecd0512892d565aa8bd917aa0d245ee4d3580b207ea62dc05518b534c602080c484af037412b485d8bc606ec42e4d05904a0f5c4974cff864a0f32665cca10361)))) (q (q (ReplayFast.packedGroup 6 0x9e4738461b84f206e4731872f0ed21dc40e1828b0ede176c143874300c6186c6b4876c8c37033427b849b0c351c8e3bf8e7505121c8a73ac2790efd39ce13a81fc9ce334e43974d1182ca1dfc38d8021002a02f473880ab050e0a2468887270e8a018c5614e71889e115422384590eb1168626b85a09cdf19946de4e6d8f2e17843ca4e6b8f2e1c9c1ea878e9cd30bb417983b69ccf08a464d4e65888e115427844118e7210443c54e638a160bbc17880e506dd39860d08199030939762ad8dec98170bbc1798bdd825e0f22322c64518d2301c1188bcc8c8b302c3228bdc981708b411d8c0a9b2f055c6cb4c9981ca32626a4c1bf03091286220844d094213fa5bbc1c303092cc65bb8b3087e3175c1f88534979f11c472e45358a6a0e5a5afcd4908492ca65af8b29006a2f3a5afc03300762d7a72fc4bf0982175a729ce5305c1374e0cc81a91ba5261623589849cbb2dcc22f84c51935396e3f0888307ae21ea63bcd931c12327c12c4bd587561fea5e9c533072d238663b88e117aa11845e94225898a0892729c19b04b9380e231847f134508965b88225013209723fdc46b0ff537e606d825c99df179c69745118b3633bc2884d339a66045a366c6cd179608e45a74d9b8aca366a327ce531a2504561d08114887b0ec4701443b868e193c1c1c63519be0d0a175cdf90d31026e04d836b0685045609f810105d600c402583bb070610f421d830f0d36188c305800b022a029c0334383827e0404018804b07760e0c72d86b49c57012c1dd8e2b0701396e311860b022a02b403347dd8fba18fa701c5331ae70fa41cb46278242189c1374d71841235c2539c1850cb206024c8ca730c96264248ac453072d24462188d72921b12c469748e788e213b2462c3b5118711d4182418d878a0c6a078c1c1030903ae075818d01e11b561a586d4848702c426d82428a13036c4318c9b0362142469f48ad84460264701420b8936082a0edc46503b5225e22b844909e1204640888ad055e225a408c2b90556239a1f3c33307cd202e46288c309b6252a404c809101624541e9881090170f444054809901224341ea89109cb3112c22184b49caf113c22384b49cab114422484b484bf075c12f4e5399563242728cd85030113fe27f8524936711a44d987609c9f06ec0de879e9c9b05cc58c81711681392e1dd8d6e9acb0254551452788ca08245138d650a4d39262f78524924b156c1e3419185aa14242eb41758a660ecc2a7415f885a247c42885b50322063c2d8815f02ea150c493417582ea0af4457415f885a24920adc15f02b5249649283d7123d391e04d83449c8b04bc4cd4e418b0e1a741fd480b87ae202a71fc1610b1e0a9a532cab3074a2a22315ca650ad505d6208862b02e938d6237854e8d3b0bc4238869c9c673544299852f03560f2a0adc15b004938c60d183fc9c5b160c1fe4d4b82c2352a2c3c5870b16117a715ca01061538a626a8a888abb121c2ae845e867310b421483388d3b130c22f42fb806a379434e82fa9c3f10b4214842b126a0c4c4914e1b8c82165219cc6970bea1a7c343833900060bea6f2c42d08523792709c5f50615383e215813f07420f6c6e486ad0d7138365008dc8866f10b421484b9066d376e216842b1bb537e635e83da9bcb022c19c441582de10526e4c429085604041c046c986721a4c3644ccb8bea35ba2a0c04b06150e4e1f68397072615746c1433b89720cea255c0d5095514e629c854107dd09c62a885cf04e2078c12e4635814218d25d7c013003e03025d2cccb194914de5d78ba506922eaa29ac5370a6a175a6dac65f193e037606e8c9a9b4f122c0fe4d518a6214bc2eb4d3585720b72667c0d5199d298e0de8a62999b06f40318a63826e03ba19fc33f06dd194e24d85e1019633343298a62997f060c0528086995b156c1e64c8f8922175a337c66f004a0384027825c84bf075412f43d987b20eda255c4fb0c9212ac12745bb885a0b3427d85bb049d31f609b80ec98a300dc65d8c03994e044a5fbcc2d18860e945ca4bb595fa0d3c57c46578b9216f429244ab8d52195a252c4a5095615fa58ac0b314b504760808d36822f047400281168bff17fc0ec4a07820203fc62849ef8c622a64213417382de05cc5c549e79c5a386a47dc02b13dd239628d8d5091c311ac6d3488b8bc2384a1c5c55d07150d9627d83648ec311a44f3475d8b1221b23a0c5831b69143624a8d3486c710b41b1418b83161fb2063c54b1bbd008e1bb8022811308145f740238a96150c063808900fe008c2868ced052914362a1808900fe008c13c850d02721b82063c089065a008c2e480890b82174c37b827f00e233ec71a80c703aa01fc2a5884311c2222c3b0875d09361d02263c4c70681227e44f8e41106d206e0a181b0900b220c43e83d50fc11f5e1028a068e07102449646b388d600ec3594701969a081459946cb984a2ef41028be481130ddc044450d84fe173c286465581b603ea286c2770529138e40287d684a337244824237995a38da063c25111f50226011808903ae23ec2848cd311c90226011850d09c6031c2a1823701122bfc63188bc8113138c65f86551c6a031c2718237117a150c1b980230b26039c04486cb1c1a33ec006854b06091b2e1228bb518c62f22044c6cb048a022211bc6551c6a08da271c0c70046) (ReplayFast.packedGroup 6 0x1e04155877a84bf0394285825e85db075c6d4416b8bba16820b0c16102d50b8e15382a309963402165c51b0a423542160cd1710f50ad62358463179109a601c82688527156424b427180720404134ca6705f907c62ef859f05b1074e7268d2082d7075c2c782a8829b0ff41fb8583084d052e5a38c2b06b2310209bc5e5143103560f88e1081a7312c36a8c3c81a31f4c6328c5d069231a205fc0231bf100860d4836e802b005417982ed0042302c3938e5d0f2e0f5c1db878a804300842a380d10f1602fc3cd841101a502fe2a18021804202fa069c01505da0bcc5fb40d18f1e00546cb82ed05e603445d6879106fa2e7c1d48c7281a300843c540bf8f1e0ef43c54021802a39a200dc39d173d0056069878f01a204dc0a587950036005407a8e2f051a395a00ac0d1026e052c069878f0f2a006c3c3879707a21e2c73680d507fe008400a80bf083a1064146879b0f221d1426a85790936144200dc021002a053438d80bf01aa006c21582f105e605f414282930ed61dfc2ab85e5037a0b7c33c86330aee165c15387910afa1de20a6c0d5003610ac03f8e2f050a12643b582930aae1dfc2f28517192e1b9437685770cca1a0c6c88e3705b20a6c0db87790e7205f4153414b81a61e3c0b5872707aa111a09bc0d30f1e04dc0a5872707aa1e5a0a5c0d30f1e053409bc7870042034400a8377017e052c20e817f1ad21dfc0e980d30f1e05f4134805d01a2029438d81bd026e03aa134c37708b2113c4cd8e2f13a606b40d4812d0a460dc425884af0a3a2e942b385d70aee1c6c3cd876b0f121d143cb8e270ece176c2ab81e50b75052e3c580d10042005405f817f1ad21dfc0be80d30f1e0bb417783d10e361e5c257832f00ba0dc43c4814b019a1e44531826903a7177c3cd414b85e20bcc1be833302960eac5d340d385de0bcc1e48ded1cba03440d4811f0aa2189c010801501822a8c1bb8e2f1cda126406982710cc21bc42b5879681a737b406982ef05e60f242e385cf03520bc40d083fd0f0e00841b783ff08aa089c6d687790ece1e446c0878881a737bc068c0d10f0e034c2d58e6501a505362a382b480370b1c166801b0ecd048e2f2851681ab13dc27c87891cc61d9a069c2ed05de0bcc06a80d302960d4c0a68b6081ab0bbc17980d502460d345ba83bb16d905361dd8b5c82970bb417782f105e613ea069c3590696034a06ac2ed05de0bcc63a83bb18dd034e17782f105e62da41dd8b6e81a31e1c177878f1bda173c17882f3079206a41b781a10b8e0ff431382cb1cba0b040688e6d082e0594212879702ca0bc417983fd0f121e5427b8d030299034606a878f082e05941778ded0b9e0bc417983c903520dbc0d085c707fa189c6058e5d07fe10841cd87270f2e047c17682f10f221e241998b29029610a40d982cb05c6034436086c30d8e1994353862d1b7a192406681e30ece347c38d40d18296074c34a83e50b66041464283630d6a0344069800a882f0bbc17983c90e7209be0cc81a103010356137878f01aa1e1a1dec3d10f2d0ad63c5816b87a61c9a06ac2f105e60ef40b580d507360f4c1e8841f0f2e1e6c3938d4b05260ad43bc40d582d603541de8739082e111e3cb85470f15105e1ea87270f3606fc0c081550ef20a2415ac2af0efd05ae06a8739083a05ac1e8878a82d70bc406a87390e82107417682f30f160f4c3cb87910e4e0df4149877f02d61e5415a83330f120dcc38d841706a60d2c5b04417837a0bc43a0879106661e247318767019613e42f28459088e115422788e3015e1d6215ac2f105e6314a0b5c2f105e60dc43c483331875048e17782f105e631ec1dd8c7881ab048c35283d507a20ffc3c58727056a1e1c1de8601029605ac056871b038a0dcc03f86550f1203543b343bd877a1afc1a684168d4b09bc3c7412384de0bcc091878f0d4a0ef435f8417069a1e0c1cf8c4e8d4b1e2c0b282f105e60f4c3cb872705261dfc15687791a961082091c26f0f1e048c15a46018042115417682f30c020eec5958b6102060adc116801b044e2cf2300c02108aa0bb41778b5d164e040c11682b70e462cea27dcc71077631b220bc2ed05de0bcc27d42b585da0bbc17882f30f22352c20b87790f0e1e6c15a83bd0d7e0d3427dcc5907763152091c26f0852052c35287970f1e1e2409182930efe13ec35f87090c021e52384c3750e3602b43c346018d7e0ef473187670e120d4c3c341239cc61d9c1668727024606cc1b9871b019618043c38613015a03b235fc2ef05e62d4c1dd8b568d4b052c13783ff0f2e1e3c3c386a500361dfc3b382930e4e06cc06a46a586660ef427dc459088e1154227876c877b0bbc17882f318be0eec63040d586660b3453484fb01aa1a941b186bf077a0f92137ce5d0f2e0bbc17983c9033206840c0826e8c4f0bbc17982c10ed509be3b482ef05e60f240d482f11bda173c1b781a10b8e0ff41608459088e115422787390ed61e443c481b302960b2c13784290c4e198406a86790ece006c70e876d856e1d623b4cc0b0e4d1d0e2358d548e5f05541514387885610a41c347238036089a30dccb505f90f3e05780ea84d30bc41798e2c8037006c06b877e80371dfc688861b0e461ce4145813d04d2006c22782ef05e634ac14385bf03fa374c1e78e6a8e470a24393461b9a221dfc38d87230c36)) (q (ReplayFast.packedGroup 6 0x12f219ac34f0692073c545818905d3152c09a41cf864e01a61668a4b06922914034831d149101a6034832912d101a61668a4b14b6062458a89d1151a00ac10381cf00960ba4219837901ce01a430285f5061a0cd434485f2868318241be42cd885e10cc4de84dd068106260c48433085e0b341a08a4a831306241a4834f0ba6170c54583270a4906261a4850f0a3e0e6452d818919ea27fa0c4ca5b031225a44ff8465093a386c36c439986522912166c2cd09860e645254483801a273222bc04b09050e661a889a108a610c4217845706ee28cc18e83991492293c1f183bb1269115e1a48a44859b170c26e82cd08ae2aac1a48a8a88af0d541a78a7e859b110c22b8453064e0b3226ec44b085e10cc5358cdd0686005c2ba84dd07fe067c0d3818309de27d455a89c315420eec0b7881489df067c0d6843106b626c44ca89b706520eec0a3881d12a5137626e8a8b06b626aa26ec35506ae270a268c42f09a2214c427840110b1134621786e9019e243a263c9ad0f9e0abc3e844a5801e005c04e8085028a206a250c5450a76072a246c50d13f1120e1dd813f02020f6c35c85f50d5a28c2240c35b1861117e0d2819d197d116e094814687a722cc3f683d3116d014e02b805288b30a6c0c1445581421334113444f84ea159a071c0e3004911260ab841b1a9103ee6d980fa888f06fc0d08181017202ec09444178832055c6a444118bbe136c15c848287df35ec6814375812e0104060847309860dd427643e588a2122c244805b00490ef60e685fe873b14cc1d9839486fb00ac3e142fb891a323a00ac015179d0bce00a84a085e3005472042ef802a161a176c0150ab90b3600a84fe82b700540ad42b1802a394214fc0150cdd0a6e00a8d84850b00542524283802a14e2140c0151261099e00a8506849700541f74249802a2dca10bc0151a4d07c600a857e826300540984129802a04a20f3c01509dd009600a80248397005422f40dd993e0e0c26380dc83770d4c1ac8bf282d717746ad40d5856605aa037c06f01a9048e27c8122832b0d3417d418d886238ca0b9c491031905864c189fc824306f471b40e1802a091412f80e0819f103c38140bd88ce137200fc25f03ae007c05e8d770ead02f60eb80cf1a361dda00fc1610e2a075c0678d1b0e92097c09084f90a1e02f400f82cd0892115c0ea84ed0e9a05cc14d8299037603d469c874b0bca06545748bb7145e3014024820308d2134439f84810426126464b41bb83ae033c68d81610e921d3400f80bd0376097a0b9c1610e9a075c0678d1b0e92007c05e825f02e606ee0c383ff08361d4c6c083730e9d05ce22b84490242143c27681d7019e346c0b08749017a039c07a8c19177606543778af082c30484287844908ae075c2768842824302f400f81d7019e346c69c837705dd02f609080bd0ef905060de861309e6336433f86030b5e0b7a090c12105561d5a090c1d7019e346c38c87490eea2ebc05780e9967208b459140bd819e34e400fc75701d2075c0678d1b04be085c398801f0026048415b822d04661dcc67680bd1645048671d82ec81d3033c00f8013024203a46768717017a1cac0eb8b39015a1d32074c12103ae033c68d80e90e9504860eb80cf1a3604840b081410ee505860eb80cf1a36007c0098161017a0df459c412183ae04841588bf882c333b4067412182c2097c0b9873b09f206ec155873305120a2c14382790e3a1cf4394872d03ca04842aa824a8377075c5fc417383ae033c68d8d8701d21cca0b0c01f002602f439b82b105d905060eb80cf1a3603a61788bf8819f033c0eb88971085033e14081d704921d8c067828305760a8c0aa872a819f1d8c124816108b6112422b8451019e0a3439040cf84f61d1c147875f0bbe07540dd82db0cfa1bd406782130932372a067c05d03760b6c34086190cfa18945de8c0f051e1d7c38a820104be072c3a3812110ba05040f383d701fe19a401b86370c7e020432d85f30c421c5c13380cf023603a40b981f084930a043a54161850205843a5419583aa075c5f0829917c5058612f873f02c20a0422d844908ae075422881d70ec61d2414185df17ca28f45fc81e504921d1c16c8d9b0d0219e43a8819510de06ec2a98721050a37aa141c2f30e95091e1a78b0e832b097c16681d503ae2f945fc8c0f03ca0924123829d0e8e21bc0ca85511c0105863cc81d705460554395828102c20aec3a542618a5a185c130416183ae0a8c0aa82a50aee0584140874b0ea61cac20581f08503075c14f8d87050e0f9414083bd0ec617741ce82a50aee0a0a1cec3e5053e0ef43b185dd05020a1c6c387490af60a0e12f873f03ca13e416681d505160a2472a875f0e3e126c2aa8dbd145619aa140c44908ae0a7c6c384eb073a07546cd8281077a1c7c3a8828307aa1d7a1dec44908ae0a7c6c384eb07790f962248457053e361c27581d710861d6a1dec1d710850e760eb88430e8d0df639880ab0e310a7e3cc829f0eae075c15e82b30eee1cbc39b429f853e1d5a1b1c20315e50a7e3cc829f0f26007c0098d6b017a0bb214fc44908ae143c26b84eb184d097e3b281d503ae218c12f426d825e32b212fc76504be0d8c1bc426b853e09ac1368cb086c707540eb870a8667033453142f3855e1d22178c2f10e560ab43a442f185560adc39842ef8eb6) (q (ReplayFast.packedGroup 6 0x14d40fd475d96f608145c1475b817202ec01241e5912607944464759836e0b7a3abc58303591d4e2e485ac8ea31fcc15787e68e9f36ec460474d852a1d2e4fc818a8e9322cc45f83d1116d0e660e88398891b12346cd4233965a08cc5dc4747847208b459f474585560adc42044a18ada1282117cc0716b208bc5e64743803a197a39fccd90e7d128628584a08e7f07946674405922e243c202884e8e7b11dc2a7473b882620d239cc561092d0e36099838c8cb7158432d47018e022c8a39bcce115e91cb63968ae280cb00b4032473380ae04bc18d472d8e5a2bba398c4650e6108c61188ad9046a2b72118c23104762baa398c02d0e611106220844d0a9d1cc61048bd08e5b08b4584472b83ce04c438c4729899606b238fc71f16a11c9e2f5872385e6149427e84a08e43267c52e823d13f91c7e1a98c8a8e3b34bc702471b977a30941048af28e33121c2b34717898e1f6238ac81111be0acc47b41cf88fe073a385ca2d045a27f2074cda901d208e41198bb68e0f370c38347098d9a2ef45a0823d184d1c1e5168dab133d0f9e26d83e68e0700e45bd46f795ca2bf2378c1a919420972377c32313f11bb604e8228871b0e341e446e98862334a372c7f71bfe234a363c5db128d19ae04b836e89db142c27641b185a206b40d8866a8d87179c29246c19b4a13146ea84a48c3b005c30e404980920c6a0ffcd2503fd0b0616088828d7f14d40fb41638d6a12ac0b141838382060a2f9c21304f617ca35ac0f701e6069a353c55f0359006600b80188d4b364c1bc469599220cba344c377026919fe1cc81fc8217042c012466f88e21304335c5890395006600680188cc324442b081ca8cb70c5424b4655865e0dc4689464988460e52316ce151755158e58d8b2106962c722afc5630abe072a313c99d0f3d087e10f81ca84b315b42b881ac844b089412c4625898a072a30ec01d02750a1614285ac8a0b1414124875d0451185e0df81808c03180417046118f6a0acc3de4605954e2a6202dc32300b5180e04a82e3044518062de82a68bff124c73945f98a16072a2f9cde7065d0a7e0fe829b0262069a00cc019053d175e0d1819b0309170e28089e10b85174e0bf817d034d172e2e582b9056e21522e5c8fd057a212227dc20f109909a61d5813f11f609a4348800909f5071e2f781c68b870ddc2c345bb88e213c42aec4e70bce0b2c2d1855c8b5f11cc27845a188fa15fa2cfc5a708ed161e02080c08b030104557457f88c6268a2bec145028612aa2bdc1450286069a2bbc27b1bcd15d61cc81fe8adf12ac060455d8732072a2acc1a30352042a0d7c1af0cd1155e07f8c12887f10fc0ee455583ce0f222a8c23d097226ca176c2ed1b9d14e619e858b1c620dba29ac05500a2069a294c2090ff5014e2358d2c802b14fc00a40498092014a17dc04905f5129602484a485970124165450b8092397a1f8c04907e1142602485348a0f012445644f3809214220c8c049032112ae0248e0688ef01246a84433809225f2218c04913c510be0248dae884701246df4255809209521ddc0490b010e660248d0686eb012437b42cd809215ba0d8c049198d06b602485d6834f01240d84069812e0dd432f404980920cb40d3839907760b3452d806914aa32bc58a842f1429069e0d68a5b084610c40d3842f141510c61928048885f1f5c27941a789e601a452a839f034d0e66024832d059a296c2798b15198627442fa868715210e160f284aa859b13cc17a806914aa0e7c3088caf13d506b61968048834f32bc54a419f8c7217e44e2404992d201240cf839b034d067e0d68431033e051c37041a7885e0124283806914aa172c21881a7059a208409f89c90a960ed449e89d7054e276c29488ea859b0124283806914aa11dc21982cd13922814657813f07310b362e581a7059a04fc4ed854b020625244eb82a7056623c2166c06914aa172c21881a7195e152c417850b054e0b341c287fe88ef01a41da8a54885f01a452a83b5009214e41ea850700d2295421985511392281465783998d12285423b842f108a187423185f50732296a2a8c06914aa172c21881a7195e152c414850b054e0b343fe8385900a0acc1018103070914e62838431103e04fc0348a550b9610c40d389c90a960ed449d89d7054e276c47485298566040a285ca6f14ea275c2358d048a0f06b40cf8146870b2a0c1dd8384859b10c438382010ff62912059c445096901264e88049051e0a4409f857314b602cc2a382cd0fbd01260348a55009232bc6bc8a148093274409f8611064e012227fc02d13f50a5e0168203052d012652d8b150092165227dc60b06f913ce0348a5513822912277c84d04ed137611e835902f5012665e802d0092080c035439987320c8c50544d18742100a23bca15077611da25ec64b0a5110ce2198039005e2562219c9db005625c2217ca1512fe2722201c3bb073228046424261853209821f1c0391a650e661dd8cc2866b1d0c2358d4f1b110b360f18d5f040e257a0e7c037198901a603483ff033e069c2a58185039d01a61ff81a709a201a46a482cc80d301a42178917123a100c48742cd80d210c42a1835e839f01a4217891d122e102c427418988a61114276406980d20b3452540698692073c034832314f60d3c545846d031210c421784ed08a60cd46848a8307c6) (ReplayFast.packedGroup 6 0x10123c0c5bf0f011e0e65586e08e4f2214393887488031014200840f10b11e062e385cf0cc11dfe69281f68eeb02b4075451399f2144a3b8c29100311d162e385cf0ba219821fec27d00310bbe17783fc8a6b1d1471e8846856f0adc29a472d8f6202b441d47298f7e02ac42742b7856e241c15e884a856f0ae415b885e850b179c14247179ada1dc2142c01f05090dae1b581a68e1f074453b8cd114051b3e4608907055623ca077c70f0d9e03ba335c775106602ac3d3423184621cb2050c0910cd501c605080708e2b371c394861e8b3f167c2d182fb0ed9184630882b90f7a0aac3dc46d18e2a2ab2159c6d1100e0acc3fc44c788ee38d21e8c7c50f8e0f443e542ad898e1c5c40382ad10011df62d5813486930d2462041fb873207ea3bdc61f10851de6191836e82530254094477780ee229a3bac0b1015e1e823b8cd5d03951d5e3fd8ada8da30ae415588008d8f06b417d85668d4f2c0456d823d158518b6316880e8cdb11bc25a465f89b2203232dc94509ae2522316c4d71025172e6558c91078e0f242498d3e8b3b38dc16f888b1289006e5d68bf70752006a2c7c53f0a9a0922132c465040a11fc13240cf819e214a06ac67b0da219e4336858f0b9603544778d43127d035626b80d50b39172e4798d431285163e45d8d431135162e27c84f7107d0aee2e588b511420aec41c40f98b4e168c07c4241816209020e7c1d1139e295c0e789fc8b13040c1b4cbc117660da45dd4085930a2e3200cc01901ea02122b1c8430315151638886e0810b021400c45398ac618b41a98359173913ae238850b0b4613aa295c4d51265120650f84531ae5115622a8b43090230b222ac45506aa0d5c5a7445598960d645a5414b993e01de03b814a87e32ef44c28c1a87070eac1cf8b9284ab17a43ab403f807e23120c8c19118b609521b4c4031789096e26584c904b1085e72c8e38837713b409a4019865200620cbcbf503762cd207cc2d30d4d01c663b8454809f3634370401980e209e41458197065a1dd403b814b0032035c46d8455107a377c435839b01f100663ba819700ee052c03883250516013c19682790e261c241bc818b1bbe21ac1b4839b0032236c07cc3750eee040c5e540198706364c00c85ff1b2901de12d8d75169d01c629c821700e201dc0cb865f064a03e438482b10a86151c32d8427184e322460d425b86961dc210bc325065a14e42b486c70cbe15140cb85890e26007c13f804f0b1e236c12d85710ada151c29d8709042e14ac12583d307e20f1a295ce09068a0d0c2c58258842f14ac0a5821707561dc23bbc35902062c8a2c7c5690d8e151400f856d0a8e14ec384824904b21ddc26582290b1e36341e9477799be0de210bc14b042e1dc4618465f8cbe14e629c8775832e013c09a87730b5626923b9c4c311cd1dc61a98b428e47337c67e8c988d4b00ec35246c783a2295c39189fc84b731345cc8bcb039e2fba0cbc329064a096c0cb87090d8e196e145856d0a76151c1e98cad1b1a06840cc8e3f03020932044c089179504ce1e683c7026610f212dc329032e1c24027832d04b6196a3a6c4551079196e44e865a816711340594727855e21ca391c47f040a073c4fd8033163119be5f58c49040a2f1a0cbc1970cbf150c33744a18ae212821bac65f185d065e0cb837519da19ba38ec24904b91a9601a8b228b0b2ef43598c1a86eb065c13c871d032e013c3898da516e204d42c285e906ea1a9238ec0e9114d1b1e5de8b67183513b623885a709d919be02781348cbf2f9c1028bbe8cb730bc5b38bc8832f0a5402781350a96065c40445898022343212dc8a910ca126c4554197864a27e2027c377009e065c196871304b6013c19682930a730c94384874c8527007c393425b8bde1c7472442178206085c5e1404f832e146c1bb832d064a1c4c00f8dc316e2096c13f804f052619bc12c425b832e370c1bb87131b4a131428d8521003e16ec2c48e530529085e081834d1645065e0cb85eb065a007c3918197064a0cb428d827f009e0a4c10b80e90a8e0f4a10bc5eb003e32b40d584a0809f17ac00f88dd009e19fc26085ba832f1b1c12d8377065a0c9414a8539032e0a843b383cc832f0ddc389832d06520dc412d85390d8e0a5432f851b0cb60b3c00f82171a1e35ac3b885c701d235a4453819716be26923b8c2cf003e17bc285847103951b1e12d858986ee0c944fc832d0a73062c313880506be02bc380425b809e237429c825b033635a414a4539864a27e429c883d031514e613a88dd003e148428585ba89ff082427f4411880e1042138c3a504e10ac600f82b0892312446494447803e111a121c2bd0485140e2c482a4888b178436344438a0614e20b9c05702e50d1e1f483af08860d1c00e8445072d01f603e80750edf007c012476d89ce139400f81ca8733078c1cc476b8bba1442279c2d509e50e4e11e89b2821304241c94713801e1c4a3b4cbbf186208f45a14085807a27340424767833235a2252c18b0716377a04cc09909491d961fe83fb075e109a0acc1590d6916766ce88ec85b7177c2ce82da8e33114c265871903591d8e3b18ac706962b2a3b1c359069a2c4a3afcafd17d6080c5e347518846142210bc4e70bce085c0f889108cc319840d642f38bd60bca3a7c7510fd10d8e5de836317c914d63a788a283f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1d22047c763011d0cee045833a87ef01fc1fb8447888e266a1fbc27d00fe0fda22ccc9d08b112de2e28d2287ef0a241fb828d096e36cc37f839b0a960adc1b1cbbd18360d8c3fd44bf97162ef460d8053181d12de03f8dc488db1c7c5ad445f8b8e16f427542618976098222cc5030395090626d824087ef0ed403f8cf701e20ed40e2807f028e33dc18083b308b20fdc00f845b012e2f5a22cc3b50a960ddc38e8289026a33ac15b8c6885f7393c17d81b90f750fd661883958ff62f2a1c8c88110ee1354442436d99ae2b3a0f2c1e510d50bee727880285d3040c50389768297052c41e42c98ff219543cf4247960e0d54582422f9622091c585409186aa0d2c5d4408f96222c2c1a98ac4802b00540d8808f01060a3c17489730a7a0c940488dde831b0ad45df8465185d023e287822f002a06c41068211003e0c94290851b0e720bec0478471031a1db42a7408f845e00540d883b9041a0844100801f07360e2c1c884710d3a072c16484b7011e0ad43fd8bc106da2eca1c8cbc90ff630ba1b6ccb713890bee656855b08e206340d585f885a71fcc074422f802a0a3c117409188e2007c4b583791be2232434e80e906de0244551422f8362005404186e10a960054147813512f2005413d851b0a4206c4041801f08e20124043835f0c4e02bc0c542178e1628ea0f7c1ef1b2506c610b81b1002a0a3c13d853d0b56168c2d3854b08e2007c117844b098a12fc261837905a6117c73081870e820124519850906260f22169c0c30bd108be23681cb0732084a10bc1b1026907fe4a48411128106c600a828f002a12c400f81b109ca139c28d8213065e179c494832f0caa37a433041b1802a12c428d8521065e06c41098de90ab106c600a827b09620dc428d8521065e343c4bc8201003e0e6c10987f91bd210040d88217035a0f0423885bb059207fc25b8043018605940e3822f011f306c0478bfa845f0ad43fd826916f5085e00a84b1065e084c6f484c10b7503e607c8c2c838f1d5c57a41b19b6a130c6f0834481f31fec5e34015802a15cc00a8543002a1dc400a828b003e04d413f86950a7615b42b884710ad2146c4bc84a1059206c4520895b0e1e1c2c43040a3819e08ba024c4770ace17e200ac049014600542d381c701f2274c37441c7802a028c2d58049031211c400f896b038e232434e86c681f3028c02480150b4e168c13e853d13a60db200ac0a3002a012400f8019052a0b4c23885a30a96169c29e8513065e0bec0e5850b04ea2b0472d40a3826a012600f83710a42146c28f8049014616ac2d1853d0a961db468e839907220e541fa80f9028a01cc03d81c708b2033c5fb866f10f503e619789d30b3d028e02484e709ca146c00a801f01f20a52024c51f0a3614841b8801f12f2343c238869d09e2153c16484c1042e09f402483b70146071c363c1870bd303a40e989a5106d028e260832f13a6142c1e086c68093007c1d8804900e601ec0e380a28093012467b81bf1421085e687847109e2153c28f8521002a006414a88190a1609d42b2879e838f051405280870fcd005600a82cf042e04d40c485a30bd2356400c87e8802b0b3c290851b0a3e35a46b581c70336030c00c832f08e2167c165854f09e225e400a84c504f21dfc074873d958221aa2acc4710e7907fe23880150ab21f7a0adc15b03fd1ff6215842d1241176e039845a875b140467d415b9bba0c12085cc1b17160eb461140a382b6109413780a302150a6e2ed859a82170a6c08547f989621954109473b8e7622123fbc13f15e51c862208dcd05dd1c76204884f10be101c42c41e783ce0f22051c7890145157623289dd093d0ef6054805f07791416272855c83af075c28244578742115a130c22d04c11c1e00f871c862b158418a4255859e0952312c5df1a691146383872085e7114417943fd84f60ff2164c1d70c4909ae164826a853f075414f416381ee058a2ddc1d50b751c6626487188d83370c360455d83aa1572282c5051c09005600f801485e311c4178440b918222ec205883a88db11b43a3c4a7039508ce27b88cc845f1d1c119822e83cf06840d481e68093274c02445358a6a227a3f9c4c51bfa355a391c7991c7e1c8a3f4c27906d90f161e281a6809333dc197845d00910db6197837906da0c4c36347e7828601ec2b747478e8e08ba3efc0e10492326a3ecc07b0faf01cc01247458b7e1d1218bc3170aa91f4e19487d28813382c2044315862a0f1a051c15301451f4e19382128fa30c744fc455f803e0c742af8378880730745f28c210806303a3b8c28f0ee11f3e61789851791056e0ad82ee811f2efc6158b8d011e30420bdcc2f02f62f22040c0810f8701fc00c415985a205623decb7b04562e323dcc3b11b991ed66718af48813247420489428f4f350412e46e98b461ba23d0c5a30b4e1ba234ac69515811e7e56088048f372e6c6428b9e8f33337c31a8c988f2f00bc01c8acc8f2b2efc617820915e915de56082c0880315dc28640cf8802033a1f0ca2700960f823c9c3ab13091e465c1816d16651e3e591898516851e2e0f782128f13068c0cd81808f0f2f1c624820915f91d0e09f8d04889f172c227455f86de038e06f80e2872b328c4dc439187220e543a18d5286d7027c1b541e78146079a289c431198113be2af84ee880b144c71b40cf819e) (ReplayFast.packedGroup 6 0x6c04c82050232044c15e8160823308ec6d28c4c82272b040f0863f0d1e0ca40ef837507560232084c08701c21b2c1008ac10032006c04c81df17662fb401b84650226078431f8621021203fc5f14113847636945f7410983be2ecc01b82011582006409e84eb0232044c33783ab0f2219645f340e1958204240708201158200640ef866f07520a24365801b003e163c0a68225030a0aea084c08704022b0400c801f042e094c2bd821d0b1e0804560801903be0dd41d5818d027a0c9408481ec843b00fc56042179582038612e86cb06520804560801903be0dd41d5818d027a21141f180fd02da038401e870083db34142ab884483bf1d745cb41d1968605b460d41cf810e15ba0d5c0ff02da044a0d2c1bf056106761948ac080070a64234859909760b0c33986750c9618f410e800303c1060623f81ec82e314ec5ef405b865a016a0b0c46908ca3132043c1d113fa021c102816114ad021e04389fd0302067452b8465139e28e407f8a3b03560f5c4bb887102e206920d5ca3b010e27f44e78a39006e067452b81df0c7e188423280ff18a213ac2ac81a594a219644cf419d939e021c0d582d1033a06941678a3b14e60cac4b28147027e0ab42a581cf0cee196425b41cf88a2267c043819d034a29cc2bb4181939e021c0ce81a5039e15cc51d8a73065625940d582d1033a0b3c0a3813f09c50586043832b02c101a61bb8068810f021c168819d034a0b5451d8a2d1aae371c52e899f047e0602043c215033a06940438217014a06060c08577907615662ac89ce8aeb17943ac4235846a08ec1168b86846b2e0411a8b788ae30eac422456d86ce33522b3c3531965091e1238b028ac31e9c14a41c3838606022afc1b714c105460a883f3122a32322acc16d1475142e3e184c089031304060427384e61afa096c7890259093e27c824e889b113413e81fc83e3072c0f8850b0b590d1e18e8c36860b0d1c1d78305001e0044240426188d2098229bc4cf0a76227461f834b06a614ec5b2853708d22c7c194831d15922dac09f804b01f6056a29dcc3f069630bc32c8c3f069e3122032cd370012019229bc537187e0d3c5ed4537987e0d2c6178c3f06a61964597415982b22872249c5a9084d0cfe09f8270825704ac00d83770fdd0af614e86c084830af412042858a3e0a1213ac56104e9037e06f833e853b0ddc293426b853a09aa227c493089d12b600f87168817102c3af44738cd620ec6a687a488a712b43a340db81b61c1a1cbc2010031053e239814e813737641f4845301360e5c4dd84228a4f11c446441dd8412012c016815b03ba149c31b83d51995149601e8bd880ab012c4a78d6e80a3078c0e8860f00a201542e94447830e111a19acc2d066a2f1a290c1871075146e30887b286930d541a442b385661d3a289c211003107b6103864303d90bfe01c811b19e60bfa284c61f0dda0602283c3ab074e2e52282c1bf003e185c6e087d919ed06160df801f030a061c67b809302a200f43eb450380822f62203c885080e21da1e2c3c5035913fe0d4856f007a3502279c781078d017e004805f18a113c6106801889db05b441d44eb875205c408b43fd87fa359a0cfc4650412067c51344e788ca0824025815a898b0fa431a44c18afa1c4a250c3ab0432329c08b446d86ce0cba22ec07d00310f962d485a50a8610c425a41e7834605441f240918a6e02445d0834f173902de2e785d509da0892019c033016e079a22dc5ef1a5d111e07481d310750fde27b84f9119d0e1645188f50162212a18cc6130d463462034c0690a490b4e0478b3108da080c11c823b166d0b2e00d818a85831fac3f283850fc50a5e01a89cb1ac108962e0875283cf00cc0ee415b805a265a0a6c14d00d301a40e881e3002a0ca40f386770fa6056a0f3c0690356174400a831d079a0ca40e881e303ce11445608a5712ca27f4434847f09fe11941ea829683cf01a400a81d103c61f4a0adc9d3103101a6034814d864e0052034c04906520052024c01f08e2056c06184831466005418e865911ca19dc03480411cc2152c2a383b30abe266c4bc84f1079214842e184c10092053413d879e82b711c400f822504f60a3c00a831d11ca084c0ad8521059614142dd854f12f2131426183010766079c024415b863a11c41bc813512d61c8c2a5815a844b11c4160854b0b56169c2d18187002a239418281ad001a17fc1128ac105a6074c41842c188e2007c00a8d0f11ca16bc09a89790982131429084a1035a03a42a783b3089e1cf213ac3190799088e1118afe84b7305c5788209177508a65cb8209159d08962e385ff04ba08940d182a6844f19dc00a40fb96462b0c1048b4c81b3036407d4223827e2e5a0e2c2270446132c436414d835a09d42ba413b8c0605546cc405780ae04ea096c26f0a0e09bc217412b80360ddc415801b06ee18b2094c3c9031501fe047813f0a71006e03f84470035033e00f845a813b027412d8228803701fc00d81ab038a051a00dc01b064e006c194827d0522350400d828d038a051c67b80cf038a051c095845d07ee07dc2bb40cf848a097c09681c51a8e13cc0208128803701fc1bb828d05820a4472c80b304fa0dcc1fb81c51b8a03cc6d98cd51b4e117467b8649029a1084067801b0ebe03e2160c28d07ee071413e86950522117416044e59b06)) (q (ReplayFast.packedGroup 6 0x10a400983a112822a041eb81510c2e208a018c165006210a448b89190836106448e8135121e2a241d084d7150201ac1f48a7c8117002c010810d0626007c1ed80a713b22a144c4871104ea0f241d4852f011629f434e8a8906b612a2086c3db021a043e1f28378821b002c21689d90036020440b813f12dd029e4ec842d014e043442840a7814e213c086c16d14d9029e1b980a70f4602ae057883a814f0dcc058872c80430f6c215802110ae1ff41b98913015a1f1a010c00b004210a421589350ffa106c1b88913127604d471489368043002c0538a8480270e84540853307d20d44544847112c6092c0108cac8017002c00980a787fe061a009c00b08ea10ac52983b5064e2314194831d162e003400780110026029c055810f02de053c0e189130ffa24ec0868371032627ca0e1c2bb124a28da0c9c4d5126d043631883db032616c4215826f0a0a27bc0e183c9103e1f1c47f892b12261ff43c6893b021a02bc6668371077a24dc26a898e82df164c2d586ab107a12da087c4290856043c3a0826f079224d2087c10f0a9e14c42fb410f883e24940ab859705de1ff42e385c9092e3264147827f03ed02ae462801300220c741da847517a60e7418283ed08361c841378cac814f0ed423a842b138e28244ae813f07c6115c34c8a130d7a2f4c18283ed07ba106c2b4872080d737943068dd680170ca418e832700160e6c1d9806b12ae25d44c08e0d098101ae03582eb00db383c549406b93d213844ea400b80160c9c18e8329162e01ac4ab89df13e2271c1f18e1b0d3501ae193831d07b6029c03580ab153a29c409f820908ca08e40ad805f00d902ae1f1869b0c16012c1be820914b101ae4618011001a0c9c18e8a1b14120bac22b83e3009604fc1d48a130d36285c5e9839d0c16124c1f587d100d60804103822b13ed029e194896680170f6c193831d065205bc58b80ab02da002c4b640678e4a1a6a005c16d07fe29c409f8e0f05ce0bac1f1804b021e1a6c34b860b0d3e019c05680a71bca002c0e6847682df0c9c18e832907b62c5c055816f142e261c54b8ab7041204fc16840ab885a255c4ef89f1138e1194104830d01560772270c42d0852041471584c7863a277a260cddb07c626321edc3db13250e1e2968105070d12ee23182fc87b70f6c4d48329064e0c744a88c81137e26644d782091bb604fc65c895487b70eac25d89a907b6254419289af065a26fc218c43115210f6e25d89a908560bac4d7813f07b61af434686e7064626fa25dc329063a25444d782eb885604fc17583e2896f10a445d841b118112b64ab89f313ca0f8c1a58338895700bc01c8956887710b421583db0d721af42fa868d087512a620a890e894310b43fe8389123d1056214842b12260e2448b4311885a10ac188435186a60d6453e408b811610b421483510d921052240c31d148511de5078a17060a284a22fc23d144d11466ed83e315620cb44c043e5885a0ddc1f28371121602bc3e0443b92c20c2a20ac42906a21052219c7451b2910c665a8dda831f16e4214818f032616c43a0893f11c61f22211cdc9020217ea1f2c42d06e222ba162c46705890f8e216842b0a810cde1a5833687bf0cb401241918bfe064200bc00d002e176a0e7c037180607820d2c1bd18f901ce0df801b133601cc03d81cf03490f1630b81530a090eee641832e86eb006c1bb8d3d1bbe13646db436b959e2e6466b8390861b0c340258d8e8657178c315855e85ab13946ef41b7907606dc0da87ac85a3165401687dc859f10041094087810e142a04dc087013509ce043827283e3021c0f842cd810e0f12161c08709fd0af604383e48577021c279409d810e027215ac0870f410ac6043836a855b021c263429f810e174a0fdc08703f509c6043845e84c7021c32441bb810e06ea12ec0870ea10966043871882c7021c0b14253810e1ad2115c0870cfd087e0438258843b021c14f4217810e12aa102c08708ed07b604386b083bf021c21941ad810e10c20d3c0870845067604383ba825b021c1664119810e06b2089c087034d04265e4823b189903f66b684a90946087c25640e18a7a15240e540898602010a028c70903a61482024c0510a6e313400a80510a6e3134043804880a301446178089189a0ca457f8b9701c21e1c1ad85031699038618e8c37060a311408a8659169902260438051185e0126194804880a300940288c4d010e130c2dd877280a30ad4012820106b20d545a68c4900a2025c21d8b9707d23114044874315fd022604b80191b4204f40b28270804b021c1008ac10032006c04480e1189a0094194837506b21c0426080fc804b009404480e11792098c0ef819d06ea0eac11540fd84022b0400c81df01122f24012801b027a1b2c4da84a102ca05b46d08700811300940ef82011582006400d813d02121c04089819d06ea06340a6803105fa1a2c36d868d0d7a03f441e808906b2138424d83de8227077c56083ab06520dd2084c087158200f410080190036120207ecbe1040a2eda070c2011582006404cc01b029900960ef8025006e0422012c08701c21b2c1008ac10032006c04c81df028a2f240898da5004a1c04096816d0d9a20ea012cac1007a077c1008019003e04f4039802501fa06742b883748227080423082bd17950426043810901c21b2c1008ac10032) (q (ReplayFast.packedGroup 6 0x304c0018bfe81eb210c08780f516f62ef45db810d1775043e5cc8c2718323014086c3a30532226207ac46901ea2e245c58003170903d608081ce81cb2f1c6218c4b1802308c1308c1481c7031c010827d00ae06fc2a1854b1b4605f42d281df058607b412b8d9901bf210c3a440c7878a031c2d58186818f150c053c709018d02362a180c680af015c2d5818700ae00842a5822680af152c02b4001800209aa045c0010c5d01b6000863280af015c036808b050a1b0a045c0571afa150c010828d010f39842a2837880af0a3420e80570a861c246ef4057804216940be828d00da106c2d48a33010e015c3018543083a19c202bc17d02fe03943cc81ef053e0b3402b4087804201b404386c306f1021e258837880db008400f828106f214f4053406b80d61c0c5df406b807600dc5c64031971a2e441a58b988043008407881570026007c0e08d7f0eb602e405d85430a962f4c00f801b062e1b82010c013017202ec00f80f3053e1074011813101ea16a42d282050a86152408c872b09220eea009c0810c09002e23e8be8800f055c5bb400586ee0532000c00506460002002ca59000a002c003813f12cd001e0058007075600e421586bb097500060008a46800f002c0008007090229e40208329118625d41d9806c8017000400584c713b1002e0098001000e277c01080f701e6069c018839b0016262c5e983ed0786094a018c3730942387a010c2f5004200544f940218002277c70f8013085a00843fe84a107120e9c035834b1215008600089df08560d9c18989e50696244a009c00113be0c9400089df00260c8c4f8401392ae27a41cf86e70d0e1ab4010400580020c9452340018002004c183832f0002296400289c7000e00c41008067810e2a8a018c0311bb600ec0334005806200041d58431143600c41d58431000211ac046843b0d0e04f42fa831109e228aa000c00114be00140008007014a147c3b9877d04e228d4045818f0185022e216842900360dcc3fe8923102e0e2428c815e800b0014526407981021492000c32d000101ae003808b13c900060098001073601ac4b782eb13b101ae1cd800508ce01ac1aa82f90d0e17d420a845080d70e6c00284ab05fa1a1c2fa83e313020ec44c34001800200c60098a4280030014000806b00620e9c1aa890e80d7119c26783e30bea1a1c362835507c617d4343800700d623ec03c808b813627b203cc3e30bea1a1c47d84ac80d70f8c2fa8687000a23ec4f44031800e26044c3809b12f50006216842b08ce0d2c19b83390d260c2c343800080270ca423a8005000e320c1cd83b313d20bac4c04005800a00c41cd83a1002500c600280310d5e197403589d905d625bc6ed832d150d01ae01886af0cba0c9c19484c080633724010c38713a9004e003832113b10016216842908560e7c010838106fe00140094021885a10ac35785fd0cba1a34184830b086a2582009c009086e186c185400b87560e9c4f640078852001c0058859085a248c1ed83730026245a005c021000e002c17a842d085600c4489890b06e60dc43df891900d60ec41f483eb121e0e3c213842b122610b448583131932232c3c28e2311ae022c4068d8304da173c48d836f0ca6038c6a0807910ed022e216890b0f0a0f5c48d8283043d01ae2158913085a242c1898bdd101a24941e3891b0b9e0f5c06f890f0856244c216890b0626110c3c28bdd071a10cc237845d065d00c600383db01160f6c08680ad00160d64010800705ea10ac087801f00621f1c3be831300d627cc54f83e9067a299421887c5157611bc219410f87b60434058842d06e622ba086c007085a214408683730f4504361ed800b000e213c1ac842d10a21cd42158857004200d417a82e501520434035877d06260fa44f98ab3153e2994211843100962aec196898e821b001c216837110a1008600383db0042022e1bb8371006310b4428890b015a1f02010c42d0042242c018802107b6001c1b987288043022c3b98020806300c400d8373000e002c1ed842d10a2242c40b810d06ae04444f64031800e00c41ed410d80160bd421684a1076e247a018c72d114d001e0c38031021a002c1ed8429000e245c70f835913e62a7c087841d075624b2087ce1f085210ac49a83ff0b6a16c420f894307360ec465589250b3610c446c86f31281001e018837107fe059400583db0b7216d4215841b021e01ac4898919123a0c4c0038aa90ed6118c0ca400787b6002c01a842d0856119c16284d7032a1a1c14b8007151d043e20d841900620dc41ff836707d233ac00582f50b7216d42d889f3153e2994218892f0a2224ca018c00b05ea0f6c21684291246053c4858359021e0fa420c841b123e00c453289f2806300c41ed410f885a10a4491815707b6060c087414f885210b4491800b07b6242c1a6808b13ca10641d5891e821b16ac1b88134814f1524125408b80160f6c1a68357154901ae00583db069a0d641ab8aa90efa2a92018c4c307ca13a2010c00b07b60d641ab8ab8800f001c7094013815a1f22005c00b021a0dc4045877d15120f6c00589d90042029c0868371011600c4189842906a204cc2ad8013083210744a184d5127d004e1ed800b13b2029c0868371011600c41a88429002624b4497841b0a55004e1ed800b13b20084053810d06e2022c018801f0626) (ReplayFast.packedGroup 6 0x3f2051c8430e1213f426580a309620ddc2918119090617fa051c709108602541bb80a3038a030a051c709018e0cb4652819b1ad203242c68843099a04b427e870909620ddc19381a70ac2366c1af82510c4e071c6a286ce81331cdc1d5836c811b007c258807b0132000c2f3870900a216940d680e10a9614f4196819d084221ac04683e90eed02362b9844f0e6e0e0c046409988de15cc03d80510f72148c28e82ad073602345df8b8d16860744503894d1861023603d870902062dec5de8bcb178a2eec591846706b204140b682fe80f70534039c29d0d12168c15285ab000601cc040837706e602344b581bb0ee60cbc0b9807b1b66026418d83c111a901ee04083770d1216ac0c4896b003e01ec55382f080f70ddc34485a30b5602dc10f8003053a006c2a5807a813305a40b1407b8146377a039c68901020a741bb80e7000616ac15a854b1a360a1c100820f049a111c5de8af317ca19dc36e858506c60bdc60d406182160d8a021c4f91a75008640581de800f010c0018135008600841ff80070325008602183ff00c222140c9802110ea1ea41b88879019a3514435402191020e443d4841700e621d40de87e1046e16cc01081490e4e0b6a039c547110501860c9804307fe055c07840438e7620d4207854b10f500861c483d510f9005e72c84ee802b32646fa836e801b061403d8e45037e051c00682911a82003c00b827d002a36c404480430606026403081e703fa1134010844b1ccd01866a08a0d107a1d2200ac07b1c8a06fc0a3800d05223504007801704fa006c02080150dfe0184001841f1c7e283406f4061837e09f403d8e45028e003400b80410dfe006c00a80610512047c14881650832107403981bd01d6035445f81ff123503ae45b8913126a104449d40d5837a298434086190cfa1bd435b85e3014a154c2b58499065e23841838027077e03ac675836b067e30c2039c3ff1146241443a88f511fe241c4808e210aa6136c2bc829b15ce1c1424c87f080c30a2400d80610f75005e00f801680c306fc00f80170522006c03083d1025e01ca030c3ff040a0a3413e8291037e006c20c841d040e35043d4821d0efa01841108db10d9a20f40fd821501a9088620c88430c6a02542c386ff06f200946c98df50ef1087600d82050f7e107420c83710f921f343e082b907cd081e0a18072840b006c3d841fb85b20aac3db41f9847e13b20f7c88711220abc444403386a600ca0f3c1a104e5069e00d81ee81eb06840f340618bca069a02bc3b300ad00ee01d80f480ab0b9c02a405f80c2017a0f8c2d70b3907be0cd82c283cf054c0f341ed803e11620efc65b1155021e0438c6683a7152c6db40a181420de2010c02119f505ae0e98187109d048e27c80cb02d603b430c86eb0246145c2f08908825b1324265812c805f00bc15f8adf00522c92006c011001a0a3463f418386520fc2084c4b1030503760848c24815b03746f140ab815a02aa0eec027065d073e29d8bb0839b00ec3cb4039807200dc62b41c7983e306c1a58c26836316440d641a78bc6177c4a54195842e389430e4193880e21fa09ac885081a21ea046c471026a05340c98527003603a404641938a96320a06dc3770166213406d419198622e346088bbf09be2d0a0c7c4af030717ac2808068806711a411e803282df109432b8764801334dc31f80090681057e10482d082bb0c8c3a541518fa2062a01ac201095e0bcc69781f9004900be01a802f00762afa02cc49500b208720a7c9e702ba35b40e582211ab904c60e08d7f003e1d6c0c3411198621b54615410d821a0e841d58b0c821b2b441cf8ad481c70cbc23a83ba800b12bc002829281a3178c0d240c786ee0432013c377004e030a048c50707522e32013c31d06ee00541b88323064a044428786571ad6053c164809104020b3c2808d2f13c2321c00a81650182009c1dc88e10006031c1cd854d07f20d0c06888a70fda04c43dc80e302a22df421f879a82a31fec5bf40e3827e0ba456f8ae1134e2b8a068c0e5038e04fc15984be812304441928323063a0dc41bb814f059235ac00a88e10cae000c1508165052a21b40a884010a022784060802701a21e5409c8cab018e0e6c04886d101c61fdc25f40c7946e1dec6ef40918736367c1d882fd068602443488623018d034614a8139195621dc72d8d9f07620d0c39380d082a3366c14a414f864a0c8c18e837106ee120c00a827d051a266c7228c910e66385c56087a7089621ac68088428263229c0488b55027e040c11741178bd601a2088c00506460a4a087c13f02b5031e08b811b027e031a086c003018503d6016866681c703943de40c781fe091a043c235045a0e946044057918600444c54021848a097c124400380ae00842a580c70006006404386770361021e0718e611afa015c0018019018e152c2a485430a7a007c69c829504ee021c2d681f11252122c1dd408781c635f42a180030a9600842f3808681cb2dec5cc823b1715038e02b8003018e152c2a180211a7216a42d2817f02fa120c14a80e31b361b82071c19103f5000e063854b0042089c6d1827d089206fc09e80c70a96015c0b280e30b5239842eb8d7f042e2f4c001861f141a112c685899a81c7368c22481bf027a031c2a5816501c608946be85d704ba1c54001c84301ca03d45e28c21188e)))) (q (q (ReplayFast.packedGroup 6 0x3c618801301ce072406c8279179611ac36e81f717dd007e143801300361f54100837700860adc00f88bd128e216c41289030c4a1a0433d86290d42194448c80b10826016200fc37300260adc021801b0faa080402d85e5003e0b7469d867b09ea13dc3288d2910a2242c49388af042a090202dc2b71096228c48388f9070a200c47a85dd09ee104c28a86eb0dc618a4350865100b30d7412181790ff5004e1bb8013000633aa009c07b00260594007808117962c04618846b04d22e62021c37719d5004e00082010382003c040801301e602ec05c802500b20cba00fc043046634ea00bcbc304122be2007c00f0a9611d418e80730102006c6418bd70e12016c6ef400f88ea01cc0078c8313de0142007c0730102003c6138b8b0fee005a007c39b063a01cc193808100360ddc073808901ee003c17085bf0bda37ec70c835f03161364072848f16022f2c09f816100c9003e039808901ee03cc1d98301063a020400d806f001e151c2b1400f803e11d400783150172053a037c3b50036025406281311cc207145398e11085e07d4037809d05290186580813f1731016e65683d2809f12c40ee4017803604ac406401580c62192007c1c306021552000c00f08de15cc0468001051a0af4059854f076a0e6c25a8289003601ec00a80c3001a105c0be85f103622abc1514015827a12fc1e28709032220ec0818b7b02da2c8a007c001003601ec0288185018500260de87b08003003c2a5808d064e005c2b98009050e396400a800f000201ec0278b6300b6018403f80d70fea158a03fc0c316c501861db8e3f07b2041c0ac405b8ae60024143846f1cb219b427d800f1a2a016c0d081990c01013e007857300120a1c3368489090e396423784fb009e345402d8d95034218d4151404f80f6013a00bc57300120a1c72c866d08de13ec00a832d001e0e6c000807b07620ed418a8017009f01c42b140179c320a1c40284251c7e01ec00b818b09b2187c5f78bcb18622e640438b00802f0b4c047807f0a722cc40818a07035e080c0cb400f801215cc143804f011a3962004c3230012007c000857308de12643ea86e1145227e414a84b1041e34f42f28017001e0de46c981f1026e19f42db84f90dea15ac469400f9a7a28a43ea8373017e04dc2db800e802f37340e140098ae6005400f800100f6018400484b1041e01c400b853f0a96114c2658327064617c412c80a30762109433183c8802f09ec004c0610ae6144c00f846f052a0234004801701b606843018bd680c302340048061094e11bc2b984fb0736144c000854b03da279c1b1831f0766100a030c46f0ae613ec431807b052a12342b14009801200042b9807b01861c240c540098736144c00a80010ae601ec03086ef052a0804107854b01860024044c3b500a1002603d800101861c242b9846f01121ee41918008811301445ec80a280c3144c00080c30111016e00f846f0a7e072c24484870a960a1c000857300f6345418a8d950f72006402d80510fea210c205886a809f007c23786e10e8a0184070853d009d0186237854f1b9a02cc3b383ca809f12242428255009d016e0cc8dd10de10056191857303a6007c2b9846f002a37340e18808802b11bc2b9805b02ea00541cd8001109e0d7c4fc838908120234030829504020cd2030c32d0002213c204857308de0a1c426875f10ed016e00a8327076d005600f80010ae611bc3dc842506be0c541c583c90342328417788a5076a0e6c2b9807b08de0cb404684b50402210c004c06b06d226146188b8d00122bd2007c13707ee0cac2c5400180020c8c13781870ae601ec23780030e121ee40944001803e15cc03d846f0932029405b84b10422083c1438003064e0c8c007817d0f7200541b98d9305f600040e18df707920e6c13385c7035202841538a0d10860d8c45e88a70f62048c0f7400180b624e44a2891b104e234c48280010f95016e17d844500b624dc3e388d10246244a02dc5530ad61bec37c86830dbe0b7c48180d3118d005605b800308de15cc00787b90646083c258807b06f2007c05c80bb0aaa00546fc81d710c5005609d88430595003e1918327016e0a1c10782110962007c2b9846f1cc2175c02d800f06f207046bf875a801f175c100801f00f60dcc6c9800f17b20dbc00a824b10861292007c00300f6003c0e2872f1086018404888a7056603e41fa83550f69037e17d86270dca0944713814101d902de04685731cb211bc4268df3096a0cb4191801f00f602dc0e080b9017637e407a82ed01d502de2b98e5908de37cc25a832300f60de405b80df057a05fc3dc8441062a10646648c9901d70b8c284856281bf007c7308b77002e0a5206ac235171500e601c8b7c810f080c3fd83a5010d034e27c85e10a2d026e1d8809a81971c6c2c240018196179466684f9037a048411b8cf1034a298c09b867d0cf2134c3328cd9049e11fc0c0849f1b221b4c00084bc816f068c6b140918a0e0244616408b82ce022a004c469027e002405a40a381a60d24088409983b608643348ba2811b0c9c1bb80990186023204ccd6b0132147c05184b1095e057414a40998a3e028c05b8e61052212c46508143025e128c1b8873310d60c9c3a4873701320ec42c440b7933606fc1e28217078a0ddc54d40a38e12210c0518d010c3e0ddc00f80c302aa) (q (ReplayFast.packedGroup 6 0x1ec004800700ee0cbc1b8864f076205aa005c001000a01ec004800700ee0cbc28680df0caa021c0378db71c8a0024213842519ee01fa004c3710012001c453800b05120a4405188af117e228c06680d10156336c30b400b80120014435800b04fe00d2005c00500160a54004886b0032229c046800700f6123c07d835902a21e52005c08d000a0024198828b04f200ec051800b009a21aa005c2c10fb50026004800701d100261b88c9e800f001c0028066800f02340ee8013001e02fc05b801b0012001c38d8117000e02ec04980b7000a031c03d80e10546172c159800b00c608c40c54007816e001403d886b10ee196400386448037001403d8843004a21aa009cd6b00b5003e0ee8659030a016a005c0c10172023c157809c80130eb4002c009004e001400584b101c50016004800b000a031c2588065010e01ec01e802700ea01cc00985f7001e041c3b7809510860b52007c00b0962020c0028065001d004e004808300b6002c00284b100ca3984007ccff0dc1002e007839b0026002401584b1040201ec2878027065201f40358095041a002c421801a802700740078aa30011003e004805b002600240078371004e12c40328e61079a266c2eb8d6b0426078c0048005014a02dc67480ca8027003c1d78009002605fc02084b100ca009c1e380b1051a0652009c009018e12c40138088801f013c004c4b10026084c0f180690f1600a401780db0bb2042401d802b00f60dc4036814b00ee0cc464f8ce90192228c00482df01461d5445f8893001e22bc33e8681034a02a433286a91b72049c016836080db0dc403d806d193e20f4453406d896201a401d88f5058e004c014802f01b61764015820100f6143c45387690d9a1a9c511857f05b21a1c348868b087211ec23c86790d26190436d806d0b2a01ec2878bc316462f2c0758579017900a618e8329005600a42308069048a08042878371012201e40408ac281232d145e0823d0ec218dc31d864b0db6086c2b38bfd193e30ca040c4610402271436c864100f21654591407988fa0242014c069021200ac100807b0a1e2c045a78c39179600a423e804b08ca1cc40cf89c5015e1b4c36b85f50c120c3c4aa813d0b9901a6015820100f6143c009807900d20c7461c8bcb08ca271436c8641010101a60348013005602b423e80dd01aa2d1206ec02b08fa080428780d518660d4c2a88bc081ab12c416740ad8056118403c80130402143c24e831d0da617d40488ac3168a392c025830f16920ee402b40918402118424e86d90c821b5c304876117822b6c025837d16f5002e23f800a80d3004c25883710426021c0488069073205dc704409180f601e400984b1063a0dc43a6821300ca17ac16a828d03161f446ca80ac80f3004c25885f280df0244487401386520dc4192806f0056080403d850f041a052c3b486a5002501be192828f010612c4032807b114e01dc22a81330315015634086790d5233641b28cc3199d00b60928054805700ac06a806f096201ec0278079005a229a015c06f004e0ca401540d5896201ec06e40d3840205ea037c0d506e212c403d806f01a6327c016406f89622d3425880ed06b201bc18e8c2e80df12c4076835b189212c407683590a6e30bc182828d051e062c03783c681db12c403d8c4c81ab0354258820100f6143c6268b4d187e12e41c98bc881ab0dc464f88a701a712c403d870c805712c4052802b15fd00b629b8c4c805712c4612832f040201ec01580b700b2181c31c80d302e214dc0168c0d045a0762069c05b1ad602ec0a980b7018e12c43688087055100ae258807b01da02dc10080d5027e00ac06940ed89622d3206ac0ed01aa229a076cb4d00b2073a075c3530675027e04f82b11c8e044a073c3ab03a100d62f5803481c311d40ba40df80f633ba06dc07b1219021e03d8656806b01ec01a403b80f6116a00ac80d002a021a01cc1cd007600e206cc00300b5035e0258161021d02160428b7a81a7255461b408980f60dc41978d31012628840b7808880872ed4580400f801e010a004c00f0011032e00780de818b003c0db4049801e0122061c00f08e50306007851a817f003c24140bb801e161a05cc00f0c2102de00785808167003c55740b1801e0302053c00f0f49028e00787b08143003c3ce409d801e1eb2047c00f0f5502260078378810f003c3d74081995232ea03fcc6b07f501ce0078bd8809b06e4453806300e60134458888f112a1cfc30940738372018c026889303ca39bc30a406f8962019603d82a080b7003c0614059801e140a026c3cf01dd010e45187b1066622ba011c04d0d09007e23e847f17e1006e0c687cf093a1b5c36c868f0c820bf464a8bbe802716847018be8801f01cc0078ced003d003e00f85430036010c14a80010a7a152c0118013001e020402c80f301ee05a402d83ef04c62f4c2b281390b06046412985a907e6028c29a80ca80b7007c2a1801b00860a542a5878280b3007c2a1801b014d010e143804309661264009801b06ee1f5402c83751452101469e40598a96007a021c0810426007c039801b0a96150c3388081001e0dcc64f85f3003e075467680730402004c00781f301c2163412681c70b09007e039837719d6004c00f80d70085007e1bb8ceb00e6004c00f8043856e309a00fc37719d601cc00f80811602) (ReplayFast.packedGroup 5 0xa4359800b041a01ac069826517cd00ae3598c2903d62f9a00fc01f0ab900a6014800b00320e5c0a2801d00ba09f41488025107615d433e86470cca0f7c00c820103c61bf410588b9024e2252014c289072d009e005886a804b002c00c800300f63394003401d8016228a00dc1b50366003200bc01b0936005a009c00b0fd90036050800b80f6009442180951546039400680070026136c406800b027e08ec56d4013804a210c04a8aa3000e003400e80e5004e2b6c09f8012804f001c006801d0476002c009400d80f61c2402d807b0e12210c04a8027037e0034067402780f6210c6b28708804b01ec3844021801e203200ec07b0006016c38440138cbe004a002c0051101006e00280208033001445e4017800a0e42009c0051059004603d807708aa004427881450286027c22583fc8023001403d8077000e00040128011117a005c009883b0006339a00bc00500f6001c03b8011117a135400080251182000c2a1883b0032219c06180168033020c6ef401781ce2c62009c39b010a1e3c0b68182802301c441e400f801e01ec003400f803200fc32c801b001e2dec58c8acf06a6117c5c88637063a0c142fa8b8f1c962e4a007c019118a004401f83270cb2006c230801d0026005c1a980270052003c1828afb009604fc104815a801f0d4c0078af90096043a014cbc5087a2f0a013c4cf047a20f45e284c51785005e2678709002d004e00c865900260064462801106a60c7461a843d186500760028019076a00fc32c801b08c204041d0892f09b20c7400e8bc1168a21c460e401d8742040400b811515b621c457940179586005c591401b864e00641a38b4d0a6e0c14622803f172e045457f4019864e006c02084cf063a0ca400e801915fe2e5c5e4804901ae30da00cc01b00820ca418e88c307660e6c230801917822bdc5c78c35041204fc08e40198036010419488c30766133c00e801915b62dec22b8bc4803b02cc4214019899e006c19480590086029400c8d7109ce067c1f0834f03720c646c5401b899e014200cc32915fa1bdc2734017827e139a009c31d1689002e3fb8b8a800f001c5cc800b18622f2c0048b01075614a2005c01300122f2c1938c4d1602057c005401380120182005c31d187100261948b99001630c41d5800880170ca409e8b99179630c41d580531831002600c82010729001e0008c4c800b00141948009000e01ec03b8709114d0016003807b0e120014435800b0012001c03d848f01f6229c007c04906a6005a005c327001612bc005818f00f60014004800700ee0cbc286802510ed002e03d80050012001c03b8877000200940058001000a))) (q (ReplayFast.packedGroup 4 0x24438800304de088c1d583a1002e2bd457d831d195a015a00dc05b02ca0dec08d4013800a08a2008c027001b01ec00380110402001401c80b50c7e1a3c009800d003a006c512834b17aa0044100800515ae2b4c04d810d0ff50076006800500222bd2006c01304020014008828f001a000400e80d90d6614dc04b87fb073628dc2368344803b00140068201002200e405a863f0d1e11a447d800d0a520e6c1478013040200140088039016a18fc3478a2301b228dc03d8001065e15b4018401b8c7e1a3c1aa8a24801b0a3400e813f001a004c0528201000a004401c80b50c7e1824234837d008a011c02f801b183628fc045401384020014008807b00261a9c579801f0f26001426e8abc803f0804002846915a22c0c56280ff132205b44388aed00660ea40868b0b098a2c3a009c201000a004401c80b50c7e1a3c234801311f6137458c4013851a007409f8012803b2e34008c00b001e229a004c13f03550016014805d00120a3414480050016007401280a7018a20ec71b86810c321dd44324009865a00a40138287064a0ca4005801f003201ec00484d50022016c00188c080230ca4008401f8052009c00580990c6e19342fa820d11ea2034359802301a600b40158e43003e0f5402a40238016083401486b301a630a40118be6805b) (q (ReplayFast.packedGroup 3 0x4c1488005001e0052004c00700160064001877118c621aa003c28d0002002c03d8017003e0a3c003800308c2377c2a5802111820834192859900120ec400e4009803e004400d800d09a20022002c0050ee209fc14786948043004c1cd813f0042008c42280ff0035000e0018bc88047000c5df401f80062dea00ec003178d006e0018bba802f000c5de401380062b6a008c003176500360018bc08013000c5e24005851e009a001c07b0002001c234800b0022001412d8013006e03fc0f0863f0c42000c02d801b02ca07a43ca40038016001c2348013006e078431f8621000a096c07f871b0032003407d81f90356) (ReplayFast.packedGroup 0 0x40058019000600146318007004d0016003800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19837 : (runProg 6 (evenMask 217) (s19837,get4 s19837 0) p19837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u92 (R u90 Z1318 90) 92) 122)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u82 := (R u122 (R u92 (R u90 Z1329 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19837 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5001,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z970,(R (R Z6182 u82 82) u89 89),Z970,Z970⟩,⟨Z2353,(R (R Z7407 u24 24) u88 88),Z2353,Z2353⟩,Z3327⟩,⟨⟨(R u100 Z186 100),(R (R Z5307 u48 48) u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u92 Z1426 92),Z6547,(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R u49 Z2609 49),Z3618⟩,⟨⟨(R u1 Z415 1),(R (R Z5743 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u100 Z1753 100),(R (R Z6804 u24 24) u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u127 Z2841 127),Z3874⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z6007,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z2105,(R (R Z7051 u74 74) u82 82),Z2105,Z2105⟩,(R u127 Z3152 127),Z4542⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5045,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1069,(R Z6252 u94 94),Z1069,Z1069⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R (R Z7516 u24 24) u88 88) u94 94),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3418⟩,⟨⟨(R u65 Z239 65),(R Z5366 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1471,Z6596,Z1471,Z1471⟩,Z2678,Z3677⟩,⟨⟨(R u15 Z518 15),(R (R Z5824 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u100 Z1848 100),(R Z6899 u74 74),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u104 Z2899 104),(R Z4060 u86 86)⟩,⟨⟨(R u79 Z747 79),(R (R Z6048 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 Z2140 44),(R Z7133 u74 74),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3201,Z4751⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5129 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1100 u24 24),(R (R Z6362 u24 24) u88 88),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u113 Z2525 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3496⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z5414 u48 48) u86 86) u112 112),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1522 u26 26),Z6716,(R Z1522 u26 26),(R Z1522 u26 26)⟩,(R u113 Z2731 113),Z3737⟩,⟨⟨(R Z586 u28 28),(R (R Z5864 u48 48) u112 112),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R Z1918 u102 102),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u122 Z3002 122),(R Z4192 u86 86)⟩,⟨⟨(R u79 Z786 79),Z6094,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2229,(R (R (R Z7206 u24 24) u82 82) u88 88),Z2229,Z2229⟩,(R u127 Z3250 127),(R (R Z4879 u48 48) u112 112)⟩⟩,⟨⟨⟨Z147,(R Z5196 u86 86),Z147,Z147⟩,⟨Z1248,(R Z6414 u89 89),Z1248,Z1248⟩,⟨(R u49 Z2542 49),(R Z7706 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3572⟩,⟨⟨(R u79 Z343 79),(R (R Z5659 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z6756 u82 82),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,Z2776,Z3826⟩,⟨⟨(R u79 Z660 79),Z5968,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1999 u40 40),Z6995,(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u127 Z3061 127),(R Z4308 u86 86)⟩,⟨⟨(R Z889 u26 26),(R Z6136 u74 74),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2295,(R (R Z7293 u24 24) u88 88),Z2295,Z2295⟩,(R u63 Z3269 63),(R (R Z4933 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5022 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,(R Z6199 u82 82),Z986,Z986⟩,⟨Z2357,Z7477,Z2357,Z2357⟩,Z3357⟩,⟨⟨(R u1 Z200 1),(R Z5316 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z6563,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,(R u113 Z2623 113),Z3633⟩,⟨⟨(R u65 Z450 65),Z5752,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1786 u36 36),(R Z6837 u94 94),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z2850 127),Z3879⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z6016,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z2110,(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),Z2110,Z2110⟩,(R u127 Z3163 127),(R (R Z4636 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5053 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u86 86),Z6280,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7522 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3456⟩,⟨⟨Z251,(R (R Z5387 u86 86) u102 102),Z251,Z251⟩,⟨(R Z1497 u94 94),Z6623,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u100 Z2685 100),Z3686⟩,⟨⟨(R u79 Z539 79),Z5838,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6909 u82 82),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u49 Z2927 49),Z4122⟩,⟨⟨(R u79 Z751 79),Z6063,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 Z2149 44),(R Z7148 u74 74),(R u44 Z2149 44),(R u44 Z2149 44)⟩,(R u122 Z3215 122),(R (R Z4780 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5141,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1142,(R (R Z6368 u24 24) u88 88),Z1142,Z1142⟩,⟨(R u113 Z2529 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3512⟩,⟨⟨Z300,Z5463,Z300,Z300⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6728,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2739 113),Z3742⟩,⟨⟨Z618,(R (R Z5871 u48 48) u112 112),Z618,Z618⟩,⟨Z1929,(R (R Z6953 u24 24) u88 88),Z1929,Z1929⟩,(R u122 (R u90 Z3009 90) 122),(R Z4266 u86 86)⟩,⟨⟨(R u79 Z792 79),(R (R Z6104 u74 74) u82 82),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2237 u108 108),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3254 127),(R (R Z4894 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5202 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1341,(R Z6428 u89 89),Z1341,Z1341⟩,⟨(R u49 Z2548 49),(R Z7728 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3578⟩,⟨⟨(R Z374 u24 24),(R (R Z5694 u48 48) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6779 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2800 u102 102),Z3830⟩,⟨⟨Z683,(R (R Z5976 u24 24) u88 88),Z683,Z683⟩,⟨(R u104 Z2006 104),Z7001,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3071,Z4440⟩,⟨⟨Z935,(R Z6147 u74 74),Z935,Z935⟩,⟨Z2326,(R (R Z7311 u24 24) u88 88),Z2326,Z2326⟩,(R u127 Z3294 127),(R Z4941 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5027 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1016 92),(R Z6210 u82 82),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2367,(R (R (R Z7491 u24 24) u88 88) u89 89),Z2367,Z2367⟩,Z3380⟩,⟨⟨(R u65 Z221 65),(R Z5326 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z6578,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,(R u113 Z2634 113),Z3641⟩,⟨⟨Z472,(R Z5800 u102 102),Z472,Z472⟩,⟨Z1791,Z6846,Z1791,Z1791⟩,(R Z2881 u24 24),Z3885⟩,⟨⟨(R u15 Z734 15),(R Z6030 u74 74),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2130,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2130,Z2130⟩,Z3175,(R (R Z4696 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5057 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1083,Z6314,Z1083,Z1083⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7529 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3464⟩,⟨⟨Z267,(R Z5395 u86 86),Z267,Z267⟩,⟨Z1508,Z6663,Z1508,Z1508⟩,(R u100 Z2692 100),Z3703⟩,⟨⟨(R u79 Z550 79),(R (R Z5848 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1871,(R Z6915 u82 82),Z1871,Z1871⟩,(R u122 (R u113 Z2943 113) 122),Z4142⟩,⟨⟨(R u79 Z757 79),Z6068,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u122 Z2168 122),(R Z7170 u74 74),(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u63 Z3235 63),(R (R (R Z4795 u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5168 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R (R Z6386 u24 24) u88 88),Z1168,Z1168⟩,⟨(R u113 Z2533 113),(R Z7591 u89 89),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3528⟩,⟨⟨(R u15 Z315 15),(R (R Z5495 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6738 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2756,Z3774⟩,⟨⟨(R u79 Z645 79),Z5955,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1933,(R Z6982 u94 94),Z1933,Z1933⟩,Z3018,(R Z4290 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2245 44),(R Z7253 u82 82),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3259 127),Z4910⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5247,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1366 u28 28),(R Z6499 u94 94),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7742,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3594⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5703 u48 48) u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6793 u24 24) u88 88) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2804 u86 86) u102 102),Z3858⟩,⟨⟨Z690,Z5992,Z690,Z690⟩,⟨(R u104 (R u100 Z2062 100) 104),Z7012,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u122 (R u92 Z3110 92) 122),Z4468⟩,⟨⟨Z949,(R Z6159 u74 74),Z949,Z949⟩,⟨Z2338,Z7353,Z2338,Z2338⟩,(R Z3316 u112 112),(R Z4950 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5036,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1045,(R Z6222 u82 82),Z1045,Z1045⟩,⟨Z2381,(R (R (R Z7499 u24 24) u88 88) u89 89),Z2381,Z2381⟩,Z3397⟩,⟨⟨(R u65 Z232 65),(R Z5356 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1452,Z6588,Z1452,Z1452⟩,Z2647,Z3647⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5811 u48 48) u102 102) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1808,(R (R (R Z6887 u24 24) u74 74) u88 88),Z1808,Z1808⟩,(R (R Z2885 u24 24) u40 40),Z4002⟩,⟨⟨(R u79 Z743 79),(R Z6035 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2135,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2135,Z2135⟩,Z3197,(R (R Z4718 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5081 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1093,(R (R (R Z6350 u24 24) u88 88) u89 89),Z1093,Z1093⟩,⟨(R u49 Z2514 49),(R (R Z7537 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3489⟩,⟨⟨Z275,(R Z5406 u86 86),Z275,Z275⟩,⟨Z1515,Z6695,Z1515,Z1515⟩,(R u49 Z2706 49),Z3725⟩,⟨⟨(R u79 Z557 79),(R (R Z5858 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1893,(R (R Z6932 u24 24) u88 88),Z1893,Z1893⟩,(R u122 Z2992 122),(R (R Z4176 u48 48) u112 112)⟩,⟨⟨(R u15 Z763 15),Z6086,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2189,(R Z7198 u82 82),Z2189,Z2189⟩,(R u63 Z3244 63),Z4848⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5183 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),(R (R Z6391 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2537 113),(R Z7691 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3543⟩,⟨⟨(R u79 Z331 79),(R (R Z5643 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z6749 u82 82),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,Z2769,Z3800⟩,⟨⟨(R u79 Z656 79),(R Z5960 u74 74),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1943,(R Z6988 u94 94),Z1943,Z1943⟩,(R u127 Z3049 127),(R (R (R Z4300 u48 48) u86 86) u112 112)⟩,⟨⟨(R Z885 u26 26),(R Z6131 u74 74),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z7270 u82 82),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,Z3264,Z4920⟩⟩,⟨⟨⟨Z181,(R (R Z5288 u48 48) u112 112),Z181,Z181⟩,⟨(R u92 (R u90 Z1421 90) 92),Z6535,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2595 49),Z7774,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3614⟩,⟨⟨(R u104 Z397 104),(R (R Z5728 u48 48) u112 112),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1733 u36 36),(R (R Z6798 u24 24) u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u63 Z2815 63),Z3862⟩,⟨⟨Z696,Z5998,Z696,Z696⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z7038 u74 74) u82 82),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,(R u63 Z3127 63),(R (R Z4500 u48 48) u112 112)⟩,⟨⟨Z965,(R Z6172 u82 82),Z965,Z965⟩,⟨Z2344,(R (R (R Z7400 u24 24) u88 88) u94 94),Z2344,Z2344⟩,Z3320,Z4991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5008 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R (R Z6190 u82 82) u94 94),Z973,Z973⟩,⟨Z2354,(R (R Z7408 u24 24) u88 88),Z2354,Z2354⟩,Z3328⟩,⟨⟨(R u100 Z187 100),(R (R Z5308 u48 48) u112 112),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u92 Z1427 92),Z6548,(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R u49 Z2610 49),Z3619⟩,⟨⟨(R u1 Z423 1),(R (R Z5747 u48 48) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u100 Z1754 100),(R Z6808 u89 89),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u127 Z2846 127),Z3875⟩,⟨⟨(R Z719 u74 74),Z6008,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z2107,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2107,Z2107⟩,(R u127 Z3153 127),(R Z4596 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5047 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),Z6256,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2397 u112 112),(R (R (R Z7518 u24 24) u88 88) u94 94),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3420⟩,⟨⟨Z244,(R (R (R Z5369 u48 48) u86 86) u112 112),Z244,Z244⟩,⟨(R (R Z1494 u89 89) u94 94),Z6606,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R u100 Z2679 100),Z3680⟩,⟨⟨(R u15 Z519 15),(R (R Z5828 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R u104 Z2902 104),Z4072⟩,⟨⟨(R u79 Z748 79),(R Z6050 u89 89),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2143,(R Z7134 u74 74),Z2143,Z2143⟩,(R u122 Z3208 122),(R (R Z4764 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R (R Z5134 u48 48) u112 112),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R Z1102 u24 24),(R (R Z6363 u24 24) u88 88),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u113 Z2526 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3498⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5415 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1525 u26 26),(R (R Z6717 u24 24) u88 88),(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R u113 Z2732 113),Z3738⟩,⟨⟨(R u92 Z599 92),(R (R Z5865 u48 48) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1919 u102 102),(R (R Z6949 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u122 (R u90 Z3004 90) 122),Z4204⟩,⟨⟨(R u79 Z787 79),Z6096,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2230,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2230,Z2230⟩,(R u127 Z3251 127),Z4883⟩⟩,⟨⟨⟨Z158,(R Z5197 u86 86),Z158,Z158⟩,⟨(R Z1256 u26 26),(R Z6416 u89 89),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2544 49),(R Z7708 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3574⟩,⟨⟨(R u79 Z344 79),Z5661,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1659,(R Z6762 u82 82),Z1659,Z1659⟩,Z2778,Z3827⟩,⟨⟨Z669,Z5970,Z669,Z669⟩,⟨(R Z2001 u40 40),Z6997,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3062 127),(R Z4310 u86 86)⟩,⟨⟨Z917,(R Z6138 u74 74),Z917,Z917⟩,⟨Z2300,(R (R (R Z7307 u24 24) u88 88) u89 89),Z2300,Z2300⟩,(R u63 Z3271 63),(R Z4937 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5023 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z6200 u82 82),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2358,Z7484,Z2358,Z2358⟩,Z3359⟩,⟨⟨(R u1 Z201 1),(R Z5319 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z6564,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,(R u113 Z2624 113),Z3635⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R (R Z5792 u48 48) u102 102) u112 112),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1787 u36 36),Z6840,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z2852 127),Z3880⟩,⟨⟨(R u15 Z726 15),Z6018,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2112,(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),Z2112,Z2112⟩,(R u127 Z3164 127),(R (R Z4660 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5054,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z6283,Z1075,Z1075⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7523 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3458⟩,⟨⟨Z261,(R (R Z5388 u86 86) u102 102),Z261,Z261⟩,⟨Z1502,Z6624,Z1502,Z1502⟩,Z2686,Z3688⟩,⟨⟨(R u79 Z543 79),(R (R Z5839 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u100 Z1860 100),(R Z6911 u82 82),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u49 Z2930 49),(R Z4126 u86 86)⟩,⟨⟨(R u79 Z752 79),Z6064,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z2151 44),(R Z7150 u74 74),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u122 Z3220 122),(R Z4787 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5144 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),(R (R Z6372 u24 24) u88 88),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u113 Z2530 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3517⟩,⟨⟨(R u15 Z308 15),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6729,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2744 113),Z3756⟩,⟨⟨(R u15 Z622 15),Z5872,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1930,(R (R Z6955 u24 24) u88 88),Z1930,Z1930⟩,(R u122 (R u90 Z3010 90) 122),(R Z4270 u86 86)⟩,⟨⟨Z811,(R Z6108 u74 74),Z811,Z811⟩,⟨(R Z2238 u108 108),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3255 127),(R (R Z4899 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5204 u48 48) u86 86) u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1355,(R Z6438 u89 89),Z1355,Z1355⟩,⟨(R u49 Z2551 49),(R Z7730 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3579⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z5696,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6782 u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2801 u86 86),Z3831⟩,⟨⟨Z685,(R Z5978 u89 89),Z685,Z685⟩,⟨(R u104 Z2007 104),Z7006,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R (R Z3093 u28 28) u58 58),(R (R Z4456 u48 48) u112 112)⟩,⟨⟨Z940,(R Z6148 u74 74),Z940,Z940⟩,⟨Z2327,(R (R Z7316 u24 24) u88 88),Z2327,Z2327⟩,(R u127 Z3295 127),(R Z4944 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5028 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z6211 u82 82),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2368,(R (R (R Z7495 u24 24) u88 88) u89 89),Z2368,Z2368⟩,Z3392⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1439 92),Z6579,(R u92 Z1439 92),(R u92 Z1439 92)⟩,(R u113 Z2635 113),Z3642⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5803 u48 48) u102 102) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u100 Z1796 100),Z6861,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2882 u24 24) u40 40),Z3886⟩,⟨⟨(R u15 Z739 15),(R Z6031 u74 74),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2131,(R (R (R Z7089 u24 24) u74 74) u88 88),Z2131,Z2131⟩,Z3177,(R (R Z4710 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5064 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1084,Z6318,Z1084,Z1084⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7531 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3465⟩,⟨⟨Z269,(R (R (R Z5399 u48 48) u86 86) u112 112),Z269,Z269⟩,⟨Z1509,Z6667,Z1509,Z1509⟩,(R u100 Z2693 100),Z3704⟩,⟨⟨(R u79 Z551 79),(R (R Z5849 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1873,(R (R Z6918 u24 24) u88 88),Z1873,Z1873⟩,(R u122 (R u113 Z2946 113) 122),Z4146⟩,⟨⟨(R u15 Z759 15),Z6070,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u122 Z2170 122),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u63 Z3238 63),(R Z4798 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5174 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R (R Z6387 u24 24) u88 88),Z1171,Z1171⟩,⟨(R u113 Z2534 113),(R Z7606 u89 89),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨(R u15 Z318 15),(R (R Z5504 u48 48) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6740 u74 74),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2765,Z3793⟩,⟨⟨(R u79 Z646 79),Z5956,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1934,(R Z6983 u94 94),Z1934,Z1934⟩,(R u63 Z3024 63),(R Z4294 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6118 u74 74) u89 89),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2246 44),(R Z7254 u82 82),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3260 127),Z4915⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5254 u48 48) u112 112),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u92 Z1375 92),(R Z6500 u94 94),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2573 113),Z7755,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3598⟩,⟨⟨(R u104 Z383 104),(R (R Z5704 u48 48) u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2805 u86 86) u102 102),Z3859⟩,⟨⟨Z691,Z5994,Z691,Z691⟩,⟨(R u104 (R u100 Z2063 100) 104),Z7014,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,(R u122 (R u92 Z3112 92) 122),Z4470⟩,⟨⟨Z950,(R Z6163 u74 74),Z950,Z950⟩,⟨Z2339,Z7354,Z2339,Z2339⟩,Z3317,(R Z4951 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5038 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,(R Z6223 u82 82),Z1046,Z1046⟩,⟨Z2384,(R (R (R Z7512 u24 24) u88 88) u94 94),Z2384,Z2384⟩,Z3399⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1454,Z6590,Z1454,Z1454⟩,Z2665,Z3651⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5812 u48 48) u102 102) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1817,(R Z6891 u74 74),Z1817,Z1817⟩,(R u104 Z2888 104),(R (R Z4036 u48 48) u112 112)⟩,⟨⟨(R u79 Z744 79),Z6040,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2136,(R (R Z7097 u74 74) u89 89),Z2136,Z2136⟩,(R Z3198 u58 58),(R (R Z4720 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1094,(R (R (R Z6358 u24 24) u88 88) u94 94),Z1094,Z1094⟩,⟨(R u49 Z2515 49),(R (R Z7540 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3491⟩,⟨⟨Z284,(R (R (R Z5408 u48 48) u86 86) u112 112),Z284,Z284⟩,⟨Z1516,Z6703,Z1516,Z1516⟩,(R u49 Z2707 49),Z3726⟩,⟨⟨Z562,(R (R Z5859 u48 48) u112 112),Z562,Z562⟩,⟨Z1896,Z6937,Z1896,Z1896⟩,(R u122 (R u90 Z2995 90) 122),Z4178⟩,⟨⟨(R u15 Z764 15),Z6088,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2191 44),(R (R (R (R Z7202 u24 24) u82 82) u88 88) u89 89),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3247 63),(R (R Z4855 u48 48) u112 112)⟩⟩,⟨⟨⟨Z139,(R (R Z5187 u48 48) u112 112),Z139,Z139⟩,⟨(R Z1179 u88 88),(R (R Z6392 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2538 113),(R Z7693 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3553⟩,⟨⟨(R u79 Z334 79),(R (R Z5647 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1629 u28 28),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z1629 u28 28),(R Z1629 u28 28)⟩,Z2773,Z3813⟩,⟨⟨(R u79 Z657 79),(R Z5962 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1944,(R Z6990 u94 94),Z1944,Z1944⟩,(R u127 Z3050 127),(R Z4302 u86 86)⟩,⟨⟨(R Z886 u26 26),(R Z6132 u74 74),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z7287 u82 82),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,(R u63 Z3265 63),(R Z4921 u86 86)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5294 u48 48) u112 112),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z6536,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2596 49),Z7806,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3615⟩,⟨⟨(R Z400 u88 88),(R (R Z5734 u48 48) u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1735 u36 36),(R (R Z6800 u24 24) u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u63 Z2826 63),Z3864⟩,⟨⟨Z697,Z5999,Z697,Z697⟩,⟨Z2083,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z2083,Z2083⟩,(R u63 Z3128 63),Z4502⟩,⟨⟨Z966,(R Z6174 u82 82),Z966,Z966⟩,⟨Z2345,(R (R Z7401 u24 24) u88 88),Z2345,Z2345⟩,Z3323,(R Z4993 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5010,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,(R Z6196 u82 82),Z974,Z974⟩,⟨Z2355,(R (R Z7409 u24 24) u88 88),Z2355,Z2355⟩,Z3351⟩,⟨⟨Z188,(R (R Z5309 u48 48) u112 112),Z188,Z188⟩,⟨(R u92 Z1430 92),Z6555,(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨(R u1 Z426 1),(R (R Z5748 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1763 u102 102),(R Z6814 u89 89),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 Z2847 127),Z3876⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z6014,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z2108,(R (R (R Z7068 u24 24) u74 74) u88 88),Z2108,Z2108⟩,(R u127 Z3154 127),(R (R (R Z4606 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5051 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1071 u86 86),Z6260,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R Z7519 u24 24) u88 88) u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3434⟩,⟨⟨Z247,(R Z5371 u86 86),Z247,Z247⟩,⟨(R (R Z1495 u89 89) u94 94),Z6615,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,Z2680,Z3682⟩,⟨⟨(R u15 Z524 15),(R (R Z5833 u48 48) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6907 u82 82),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R Z2907 u88 88),(R Z4085 u102 102)⟩,⟨⟨(R u79 Z749 79),(R Z6058 u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2145,(R Z7135 u74 74),Z2145,Z2145⟩,(R u122 Z3209 122),(R Z4768 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5136,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,(R (R Z6364 u24 24) u88 88),Z1129,Z1129⟩,⟨(R u113 Z2527 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3506⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5417 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1553,Z6721,Z1553,Z1553⟩,(R u113 Z2733 113),Z3739⟩,⟨⟨(R u92 Z608 92),(R (R Z5869 u48 48) u112 112),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1920 u102 102),(R (R Z6950 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u122 (R u90 Z3006 90) 122),(R (R Z4240 u48 48) u112 112)⟩,⟨⟨(R u79 Z789 79),(R (R Z6102 u74 74) u82 82),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2235,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2235,Z2235⟩,(R u127 Z3252 127),(R (R Z4885 u48 48) u112 112)⟩⟩,⟨⟨⟨Z162,(R (R Z5199 u86 86) u102 102),Z162,Z162⟩,⟨(R Z1259 u26 26),(R Z6418 u89 89),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2545 49),(R Z7710 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3575⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5676 u48 48) u102 102) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6765 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2781,Z3828⟩,⟨⟨Z671,(R (R Z5974 u24 24) u88 88),Z671,Z671⟩,⟨(R Z2002 u40 40),Z6998,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3063 127),(R (R Z4354 u48 48) u112 112)⟩,⟨⟨Z922,(R Z6139 u74 74),Z922,Z922⟩,⟨Z2317,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2317,Z2317⟩,(R u63 Z3273 63),(R Z4939 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1004 92),(R Z6202 u82 82),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2365,Z7486,Z2365,Z2365⟩,Z3372⟩,⟨⟨(R u1 Z211 1),(R (R (R Z5323 u48 48) u86 86) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z6570,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,(R u113 Z2632 113),Z3637⟩,⟨⟨Z463,(R Z5796 u102 102),Z463,Z463⟩,⟨(R Z1788 u36 36),Z6842,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2855,Z3881⟩,⟨⟨(R u15 Z728 15),Z6019,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2113,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2113,Z2113⟩,(R u127 Z3165 127),(R (R Z4679 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5055,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1081,(R (R Z6294 u24 24) u88 88),Z1081,Z1081⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7527 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3460⟩,⟨⟨Z262,(R (R Z5389 u86 86) u102 102),Z262,Z262⟩,⟨Z1503,Z6660,Z1503,Z1503⟩,(R u100 Z2689 100),Z3697⟩,⟨⟨(R u79 Z544 79),(R (R Z5843 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6913 u82 82),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u49 Z2932 49),Z4138⟩,⟨⟨(R u79 Z753 79),Z6066,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2154,(R Z7159 u74 74),Z2154,Z2154⟩,(R Z3227 u94 94),(R Z4788 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5146,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R (R Z6379 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2531 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3521⟩,⟨⟨(R u15 Z309 15),(R (R Z5484 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6731 u74 74) u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2745 113),Z3763⟩,⟨⟨(R u15 Z634 15),Z5879,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1931,(R (R Z6956 u24 24) u88 88),Z1931,Z1931⟩,(R u122 (R u90 Z3011 90) 122),(R (R Z4278 u86 86) u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6110 u74 74),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2240 u108 108),(R (R Z7244 u82 82) u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3256 127),(R (R Z4900 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5207 u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1356,(R Z6495 u94 94),Z1356,Z1356⟩,⟨(R u113 Z2568 113),Z7733,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3589⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5698 u48 48) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6783,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R Z2802 u86 86) u102 102),Z3832⟩,⟨⟨Z688,(R Z5987 u94 94),Z688,Z688⟩,⟨(R u104 Z2009 104),Z7007,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u122 (R u92 Z3101 92) 122),Z4460⟩,⟨⟨Z941,(R Z6155 u74 74),Z941,Z941⟩,⟨Z2328,(R (R Z7317 u24 24) u88 88),Z2328,Z2328⟩,(R u127 Z3297 127),(R (R (R Z4948 u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5030,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z6212 u82 82),Z1023,Z1023⟩,⟨(R Z2370 u48 48),(R (R (R Z7497 u24 24) u88 88) u89 89),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3394⟩,⟨⟨(R u65 Z226 65),(R Z5350 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1445 92),Z6580,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u113 Z2636 113),Z3644⟩,⟨⟨Z481,(R Z5805 u102 102),Z481,Z481⟩,⟨(R u100 Z1799 100),Z6881,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2883 u24 24) u40 40),(R Z3911 u86 86)⟩,⟨⟨(R u15 Z741 15),(R Z6032 u74 74),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2133,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2133,Z2133⟩,Z3186,(R (R Z4712 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5069 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1085,Z6326,Z1085,Z1085⟩,⟨(R u49 Z2509 49),(R (R Z7533 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3467⟩,⟨⟨Z270,(R Z5402 u86 86),Z270,Z270⟩,⟨Z1510,Z6668,Z1510,Z1510⟩,Z2695,Z3706⟩,⟨⟨(R u79 Z555 79),(R (R Z5853 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1875,Z6922,Z1875,Z1875⟩,(R u113 Z2952 113),(R (R Z4173 u48 48) u112 112)⟩,⟨⟨(R u15 Z760 15),Z6078,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u122 Z2179 122),(R Z7186 u82 82),(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u63 Z3239 63),Z4838⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5177,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1174,(R (R Z6388 u24 24) u88 88),Z1174,Z1174⟩,⟨(R u113 Z2535 113),(R Z7688 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3540⟩,⟨⟨(R u15 Z320 15),Z5607,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6742 u74 74),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2767,Z3794⟩,⟨⟨(R u79 Z647 79),(R Z5958 u74 74),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1941,(R Z6984 u94 94),Z1941,Z1941⟩,(R u63 Z3025 63),(R (R (R Z4297 u48 48) u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6119 u74 74) u89 89),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2252 44),(R Z7255 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3261 127),(R (R Z4917 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5264 u48 48) u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u92 Z1376 92),(R Z6512 u94 94),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7757,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3602⟩,⟨⟨(R u104 Z392 104),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1712,(R (R Z6796 u24 24) u88 88),Z1712,Z1712⟩,Z2806,Z3860⟩,⟨⟨Z694,Z5995,Z694,Z694⟩,⟨(R u104 Z2066 104),Z7025,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u92 Z3115 92),(R Z4478 u102 102)⟩,⟨⟨Z960,(R Z6164 u74 74),Z960,Z960⟩,⟨Z2342,Z7360,Z2342,Z2342⟩,Z3318,(R Z4957 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5042,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1048,(R (R Z6238 u24 24) u88 88),Z1048,Z1048⟩,⟨Z2393,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2393,Z2393⟩,Z3412⟩,⟨⟨(R u65 Z237 65),(R Z5361 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1464,Z6591,Z1464,Z1464⟩,(R Z2670 u36 36),Z3661⟩,⟨⟨(R Z485 u26 26),(R (R (R Z5813 u48 48) u102 102) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6893 u74 74),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u104 Z2891 104),Z4050⟩,⟨⟨(R u79 Z745 79),Z6042,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u44 Z2137 44),(R Z7129 u74 74),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R Z3199 u58 58),(R Z4735 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5086 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R (R Z6359 u24 24) u88 88) u94 94),Z1095,Z1095⟩,⟨(R u49 Z2522 49),(R (R Z7542 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3493⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1520,(R Z6713 u74 74),Z1520,Z1520⟩,(R u49 Z2719 49),Z3729⟩,⟨⟨Z565,Z5862,Z565,Z565⟩,⟨Z1911,Z6940,Z1911,Z1911⟩,(R u122 (R u90 Z2998 90) 122),Z4182⟩,⟨⟨(R u15 Z766 15),Z6090,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2193 44),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u127 Z3248 127),Z4858⟩⟩,⟨⟨⟨Z141,(R (R Z5188 u48 48) u112 112),Z141,Z141⟩,⟨(R Z1180 u88 88),(R (R Z6394 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2539 113),(R Z7695 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3557⟩,⟨⟨(R u79 Z340 79),(R (R Z5649 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1630 u24 24),(R (R Z6753 u82 82) u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2774,Z3817⟩,⟨⟨(R u79 Z658 79),(R Z5963 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1950 u40 40),Z6992,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u127 Z3056 127),(R Z4304 u86 86)⟩,⟨⟨Z887,(R Z6134 u74 74),Z887,Z887⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),(R Z7288 u82 82),(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,(R u63 Z3266 63),(R Z4928 u102 102)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5299 u48 48) u112 112),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z6539,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,(R u49 Z2597 49),Z3616⟩,⟨⟨Z406,Z5737,Z406,Z406⟩,⟨(R Z1736 u36 36),(R (R Z6802 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u127 Z2834 127),Z3866⟩,⟨⟨Z706,Z6000,Z706,Z706⟩,⟨Z2084,(R (R Z7043 u74 74) u82 82),Z2084,Z2084⟩,(R u63 Z3140 63),(R (R Z4538 u48 48) u112 112)⟩,⟨⟨Z967,(R (R (R Z6178 u24 24) u82 82) u88 88),Z967,Z967⟩,⟨Z2347,(R (R Z7402 u24 24) u88 88),Z2347,Z2347⟩,Z3324,(R (R Z4998 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5011,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R Z6198 u82 82),Z980,Z980⟩,⟨Z2356,(R Z7440 u94 94),Z2356,Z2356⟩,Z3352⟩,⟨⟨Z194,(R Z5315 u86 86),Z194,Z194⟩,⟨(R u92 (R u90 Z1431 90) 92),Z6559,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,(R u113 Z2622 113),Z3632⟩,⟨⟨(R u65 Z447 65),(R (R Z5749 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,(R Z6816 u89 89),Z1765,Z1765⟩,(R u127 Z2849 127),Z3878⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z6015,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z2109,(R Z7080 u74 74),Z2109,Z2109⟩,(R u127 Z3162 127),(R (R (R Z4608 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R Z5052 u48 48) u112 112),Z35,Z35⟩,⟨(R Z1072 u86 86),Z6272,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R (R Z7520 u24 24) u88 88) u94 94),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3446⟩,⟨⟨Z249,(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),Z249,Z249⟩,⟨(R (R Z1496 u89 89) u94 94),Z6616,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u100 Z2683 100),Z3684⟩,⟨⟨(R u15 Z531 15),(R (R Z5834 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6908 u82 82),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,Z2912,(R (R Z4108 u48 48) u112 112)⟩,⟨⟨(R u79 Z750 79),Z6062,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 Z2147 44),(R Z7146 u74 74),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u122 Z3214 122),(R Z4775 u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5139 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,(R (R Z6367 u24 24) u88 88),Z1141,Z1141⟩,⟨(R u113 Z2528 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3510⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5460 u48 48) u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6723,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2738 113),Z3741⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z5870 u48 48) u112 112),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1922 u102 102),(R (R Z6951 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u122 (R u90 Z3007 90) 122),(R Z4262 u86 86)⟩,⟨⟨(R u79 Z790 79),(R (R Z6103 u74 74) u82 82),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2236 u108 108),(R (R (R Z7211 u24 24) u82 82) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3253 127),(R (R Z4890 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5201 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1260 u26 26),(R Z6426 u89 89),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2547 49),(R Z7721 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3577⟩,⟨⟨Z353,(R Z5679 u102 102),Z353,Z353⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6777,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2790,Z3829⟩,⟨⟨Z677,(R (R Z5975 u24 24) u88 88),Z677,Z677⟩,⟨(R u104 Z2004 104),Z6999,(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3068,(R (R Z4356 u48 48) u112 112)⟩,⟨⟨Z934,(R Z6146 u74 74),Z934,Z934⟩,⟨Z2319,(R (R Z7310 u24 24) u88 88),Z2319,Z2319⟩,(R u127 Z3292 127),(R Z4940 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5026 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1005 92),(R Z6203 u82 82),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2366,(R (R (R (R Z7490 u24 24) u88 88) u89 89) u94 94),Z2366,Z2366⟩,Z3378⟩,⟨⟨(R u1 Z213 1),(R Z5325 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z6571,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,(R u113 Z2633 113),Z3639⟩,⟨⟨Z466,(R (R (R Z5798 u48 48) u102 102) u112 112),Z466,Z466⟩,⟨(R Z1789 u36 36),Z6844,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2859,Z3882⟩,⟨⟨(R u15 Z730 15),Z6023,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2122,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2122,Z2122⟩,(R u127 Z3166 127),(R (R Z4680 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5056,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1082,(R (R Z6295 u24 24) u88 88),Z1082,Z1082⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7528 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3463⟩,⟨⟨Z263,(R (R (R Z5393 u48 48) u86 86) u112 112),Z263,Z263⟩,⟨Z1504,Z6662,Z1504,Z1504⟩,(R u100 Z2690 100),Z3699⟩,⟨⟨(R u79 Z545 79),(R (R Z5847 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z6914 u82 82),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u122 (R u113 Z2940 113) 122),Z4140⟩,⟨⟨(R u79 Z755 79),Z6067,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2167,(R Z7168 u74 74),Z2167,Z2167⟩,(R u63 Z3234 63),(R (R Z4790 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),(R (R Z6380 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2532 113),(R (R Z7582 u89 89) u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3522⟩,⟨⟨(R u15 Z314 15),Z5486,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2753,Z3765⟩,⟨⟨Z643,Z5954,Z643,Z643⟩,⟨Z1932,(R (R Z6957 u24 24) u88 88),Z1932,Z1932⟩,(R u122 Z3012 122),(R Z4282 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2241,(R Z7249 u82 82),Z2241,Z2241⟩,(R u127 Z3257 127),Z4909⟩⟩,⟨⟨⟨Z173,(R (R Z5243 u48 48) u112 112),Z173,Z173⟩,⟨(R Z1364 u28 28),(R Z6496 u94 94),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z7739,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3591⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5702 u48 48) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6791,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2803 u86 86) u102 102),Z3854⟩,⟨⟨Z689,Z5991,Z689,Z689⟩,⟨Z2029,Z7010,Z2029,Z2029⟩,(R u92 Z3106 92),Z4464⟩,⟨⟨Z948,(R Z6158 u74 74),Z948,Z948⟩,⟨Z2330,(R (R Z7318 u24 24) u88 88),Z2330,Z2330⟩,(R u127 Z3299 127),(R Z4949 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5032 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R Z6219 u82 82),Z1025,Z1025⟩,⟨Z2380,(R (R (R Z7498 u24 24) u88 88) u89 89),Z2380,Z2380⟩,Z3395⟩,⟨⟨(R u65 Z227 65),(R (R Z5354 u86 86) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1447,Z6587,Z1447,Z1447⟩,Z2645,Z3645⟩,⟨⟨(R Z482 u26 26),(R (R (R Z5807 u48 48) u102 102) u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u100 Z1800 100),(R (R Z6884 u74 74) u82 82),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R (R Z2884 u24 24) u40 40),(R Z3986 u86 86)⟩,⟨⟨(R u79 Z742 79),(R Z6034 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2134,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2134,Z2134⟩,Z3192,(R (R Z4716 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5079 u86 86) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1086,Z6338,Z1086,Z1086⟩,⟨(R u49 Z2511 49),(R (R Z7536 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3488⟩,⟨⟨Z272,(R (R (R Z5404 u48 48) u86 86) u112 112),Z272,Z272⟩,⟨Z1514,Z6691,Z1514,Z1514⟩,Z2700,Z3719⟩,⟨⟨(R u79 Z556 79),(R (R Z5857 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1892,Z6930,Z1892,Z1892⟩,(R u113 Z2955 113),(R (R Z4174 u48 48) u112 112)⟩,⟨⟨(R u15 Z761 15),Z6080,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R (R Z7188 u24 24) u82 82) u88 88),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,(R u63 Z3241 63),(R (R Z4845 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5179 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),(R (R Z6390 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2536 113),(R Z7689 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3542⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1606,(R Z6744 u74 74),Z1606,Z1606⟩,Z2768,Z3799⟩,⟨⟨(R u79 Z648 79),(R Z5959 u74 74),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1942,(R Z6986 u94 94),Z1942,Z1942⟩,(R u63 Z3037 63),(R (R (R Z4298 u48 48) u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6128 u74 74) u94 94),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2258 44),(R Z7268 u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3263 127),Z4919⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R (R Z5281 u48 48) u102 102) u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1393 u89 89),(R Z6522 u94 94),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2594,Z7766,Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u104 Z394 104),(R Z5724 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1729,(R (R Z6797 u24 24) u88 88),Z1729,Z1729⟩,(R u63 Z2814 63),Z3861⟩,⟨⟨Z695,Z5996,Z695,Z695⟩,⟨(R u104 (R u100 Z2075 100) 104),Z7032,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3124,(R (R Z4498 u48 48) u112 112)⟩,⟨⟨Z964,(R Z6171 u82 82),Z964,Z964⟩,⟨Z2343,Z7395,Z2343,Z2343⟩,Z3319,(R (R Z4962 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5043 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,(R (R Z6240 u24 24) u88 88),Z1064,Z1064⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R (R Z7514 u24 24) u88 88) u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3417⟩,⟨⟨(R u65 Z238 65),(R (R Z5364 u86 86) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1465,Z6595,Z1465,Z1465⟩,(R Z2671 u36 36),Z3665⟩,⟨⟨Z512,(R (R Z5819 u48 48) u112 112),Z512,Z512⟩,⟨(R u100 Z1847 100),(R Z6898 u74 74),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u104 Z2897 104),(R Z4058 u86 86)⟩,⟨⟨(R u79 Z746 79),(R (R Z6046 u24 24) u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u44 Z2138 44),(R Z7131 u74 74),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R Z3200 u58 58),(R (R Z4747 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5094,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R (R Z6361 u24 24) u88 88),Z1096,Z1096⟩,⟨(R u49 Z2524 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3495⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1521 u26 26),(R Z6714 u82 82),(R Z1521 u26 26),(R Z1521 u26 26)⟩,(R u113 Z2727 113),Z3735⟩,⟨⟨(R u44 Z580 44),(R (R Z5863 u48 48) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1912,Z6942,Z1912,Z1912⟩,(R u122 (R u90 Z3001 90) 122),(R Z4190 u86 86)⟩,⟨⟨(R u79 Z785 79),Z6091,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2215,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2215,Z2215⟩,(R u127 Z3249 127),(R (R (R Z4872 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨Z146,(R (R Z5189 u48 48) u112 112),Z146,Z146⟩,⟨Z1181,(R (R Z6395 u24 24) u88 88),Z1181,Z1181⟩,⟨(R u113 Z2540 113),(R Z7697 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3559⟩,⟨⟨(R u79 Z341 79),(R Z5654 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z6754 u82 82),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,Z2775,Z3823⟩,⟨⟨(R u79 Z659 79),(R Z5964 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1977,Z6993,Z1977,Z1977⟩,(R u127 Z3057 127),(R Z4306 u86 86)⟩,⟨⟨(R Z888 u26 26),(R Z6135 u74 74),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),(R Z7290 u82 82),(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,(R u63 Z3268 63),Z4930⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z5303 u48 48) u112 112),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z6540,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,(R u49 Z2598 49),Z3617⟩,⟨⟨(R u1 Z414 1),(R (R Z5739 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1737,(R (R Z6803 u24 24) u88 88),Z1737,Z1737⟩,(R u127 Z2837 127),Z3868⟩,⟨⟨Z712,Z6006,Z712,Z712⟩,⟨Z2104,(R (R Z7045 u74 74) u82 82),Z2104,Z2104⟩,(R u127 Z3151 127),(R (R Z4540 u48 48) u112 112)⟩,⟨⟨Z969,(R (R (R Z6180 u24 24) u82 82) u88 88),Z969,Z969⟩,⟨Z2348,(R (R Z7405 u24 24) u88 88),Z2348,Z2348⟩,Z3325,Z5000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19837 ok19837)
