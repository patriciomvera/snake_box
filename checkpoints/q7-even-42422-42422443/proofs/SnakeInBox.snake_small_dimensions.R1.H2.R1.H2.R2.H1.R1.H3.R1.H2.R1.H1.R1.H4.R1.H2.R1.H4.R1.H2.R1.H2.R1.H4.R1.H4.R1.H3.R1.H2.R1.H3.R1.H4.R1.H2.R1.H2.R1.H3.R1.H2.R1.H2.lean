import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s31844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 7231889380094826070054) (lf 57349)) (node (lf 2214830105) (lf 8265069165716397735952) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 113263120072780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 1044957722250641476) (lf 16040911023) (lf 16040911023))) (node (node (lf 1188963496839159814) (lf 1080971123154092056) (lf 1044938474622779448) (lf 1188963496839159814)) (node (lf 1053944579064422562) (lf 1008916277895102488) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852302357) (lf 630578720997998600) (lf 7852302357) (lf 7852302357)) (node (lf 140754200461544) (lf 6936741458422261956616) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1224996691971768328) (lf 927847087293972544) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 30239992635415) (lf 1116978477548535836) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218715) (lf 81368088772628) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034753) (lf 909804095509299212) (lf 8658034753) (lf 8658034753))) (node (node (lf 3959660571) (lf 1135030264486920288) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 1080973873946427446) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 860285396771553322) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 8560136008302017871892) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597575) (lf 3391869) (lf 9002893904764476096550) (lf 1597575)) (node (lf 15100813465) (lf 6715317487938654404632) (lf 15100813465) (lf 15100813465)) (node (lf 16040714443) (lf 1080983770759037018) (lf 16040714443) (lf 16040714443)) (node (lf 16577896691) (lf 945866978798223434) (lf 16577896691) (lf 16577896691))) (node (node (lf 9597722763) (lf 981874339434151964) (lf 7305793462074738245692) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 8855401009271242670104) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 712729) (lf 1004413776705437704) (lf 712729) (lf 712729)) (node (lf 2072701) (lf 8117450172732132589576) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 117661167542358) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 6863008546213539004462) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1004418175557320724) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 8560172032700990390284) (lf 3187075) (lf 3187075))) (node (node (lf 85835946946058649289785356) (lf 9297843639466133225488) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 9298023806540972556346) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 882810542271004722) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522881) (lf 747687701855387684) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 109962102702096) (lf 7453367404769078444074) (lf 4630683653)) (node (lf 1351813) (lf 8264925054926368129048) (lf 1351813) (lf 1351813)) (node (lf 123159128375440) (lf 1135024762163740748) (lf 123159128375440) (lf 123159128375440)) (node (lf 16980549875) (lf 1044956066809110620) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321394720907) (lf 963865988708352046) (lf 7453376426261984362564) (lf 86321394720907)) (node (lf 131954281660560) (lf 9150368772665060474908) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139091) (lf 1004393985764278284) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548161054572732) (lf 6936714439023520940044) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10537345173) (lf 123158389325900) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150620029082) (lf 963880283097710638) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 1004406082002976804) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 7231862348601457147924) (lf 3522833) (lf 3522833))) (node (node (lf 121506840682637) (lf 9150368766067990708240) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 9298167921729048674362) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175145161) (lf 115455096930360) (lf 16175145161) (lf 16175145161)) (node (lf 3260747) (lf 8117369123332002562084) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4765048839) (lf 878287699444989976) (lf 7748524321546269409330) (lf 4765048839)) (node (lf 15637733541) (lf 8855274908481676066840) (lf 15637733541) (lf 15637733541)) (node (lf 679957) (lf 9298276019115222040654) (lf 679957) (lf 679957)) (node (lf 16577781943) (lf 9002641686692668473352) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 1135007172595253302) (lf 9731956871) (lf 9731956871)) (node (lf 12013838485) (lf 8855301932278463594524) (lf 12013838485) (lf 12013838485)) (node (lf 6241869901) (lf 990868890211549196) (lf 6241869901) (lf 6241869901)) (node (lf 2056431) (lf 6567806579146423091212) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 981902379597906006) (lf 14429905047) (lf 14429905047)) (node (lf 139101174472891) (lf 9298239972726016966702) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258149) (lf 1098968476817285156) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 7231925398996240449556) (lf 3211559) (lf 3211559))) (node (node (lf 778267) (lf 927851484065415184) (lf 778267) (lf 778267)) (node (lf 15638012041) (lf 1080969471202000960) (lf 15638012041) (lf 15638012041)) (node (lf 1024113) (lf 1044957721713770556) (lf 1024113) (lf 1024113)) (node (lf 3539291) (lf 9002857874867945439268) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548869) (lf 3457393) (lf 882796790993584166) (lf 548869)) (node (lf 2214797329) (lf 8265105194513416765456) (lf 2214797329) (lf 2214797329)) (node (lf 6241755211) (lf 131954818023500) (lf 6241755211) (lf 6241755211)) (node (lf 7584211049) (lf 909835989198389318) (lf 7584211049) (lf 7584211049))) (node (node (lf 110511187370119) (lf 837759151358033948) (lf 945863679390810168) (lf 110511187370119)) (node (lf 4093992997) (lf 927825091357147160) (lf 4093992997) (lf 4093992997)) (node (lf 5839052823) (lf 860277697908342792) (lf 5839052823) (lf 5839052823)) (node (lf 8255332443) (lf 846751500763332616) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731940489) (lf 981891934036115520) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730988573316399126) (lf 8265069172313467502620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553499295962) (lf 860290892853379092) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050873) (lf 1098955282677432332) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 1135043458626453624) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 1116992771199696950) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 882810541734133802) (lf 16577798375) (lf 16577798375)) (node (lf 3309881) (lf 8117450179329202356244) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335443) (lf 3383707) (lf 7231925411090868355114) (lf 1335443)) (node (lf 8265006124671490523280) (lf 7895909108658213191704) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16040714383) (lf 1135030264822464608) (lf 16040714383) (lf 16040714383)) (node (lf 16577880275) (lf 1044946177043005514) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 1080953531236483100) (lf 8560172059089269456956) (lf 11476787339)) (node (lf 11745419407) (lf 9150566928849641881624) (lf 11745419407) (lf 11745419407)) (node (lf 991329) (lf 1004423672310235144) (lf 991329) (lf 991329)) (node (lf 114852675792889672658288700) (lf 6272559594774731063308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12013756563) (lf 123158725681248) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058732695576) (lf 837765193303277614) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 12987084341976450695200) (lf 1044940126843371540) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 7748542315054057996300) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663780156267462668) (lf 702640711807500304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 109964384813188) (lf 1080973874214862906) (lf 109964384813188) (lf 109964384813188)) (node (lf 1621361844068098150) (lf 945860937054306354) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3227973) (lf 6936741473815424745508) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 927831143100301328) (lf 1098976173398360114) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 6863008534118911098904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107619411) (lf 1080987063388209228) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 1099005865245966440) (lf 16980549861) (lf 16980549861))) (node (node (lf 79174300680324) (lf 1116988376039227438) (lf 9002920942854914785348) (lf 79174300680324)) (node (lf 11289920815357227327522) (lf 819740899189112860) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 138003407855819) (lf 122604942196748) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056863) (lf 7748371178268217606156) (lf 1056863) (lf 1056863))) (node (node (lf 1237015) (lf 136352529055820) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 1135017068938100782) (lf 4362575931) (lf 4362575931)) (node (lf 1892515) (lf 891817740586237988) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 8560027921910960783380) (lf 3490077) (lf 3490077))) (node (node (lf 121508719730837) (lf 9150404794865009737744) (lf 121508719730837) (lf 121508719730837)) (node (lf 8486430125394151096454) (lf 109964048302144) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876619) (lf 127556167467064) (lf 876619) (lf 876619)) (node (lf 3457359) (lf 882795691481956388) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355786375) (lf 878307490654584856) (lf 8560199075189475590194) (lf 13355786375)) (node (lf 1351817) (lf 864774696439644184) (lf 1351817) (lf 1351817)) (node (lf 7852417093) (lf 9298167937122211463254) (lf 7852417093) (lf 7852417093)) (node (lf 8121131113) (lf 6936642379230459625480) (lf 8121131113) (lf 8121131113))) (node (node (lf 11745222791) (lf 102265520750650) (lf 11745222791) (lf 11745222791)) (node (lf 16443220133) (lf 927851484870721564) (lf 16443220133) (lf 16443220133)) (node (lf 51133398229021) (lf 1044957718492545036) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023647) (lf 7305676342096147333132) (lf 2023647) (lf 2023647))) (node (node (lf 1677893641) (lf 1135024766928781398) (lf 1677893641) (lf 1677893641)) (node (lf 12953559197) (lf 8264979114614571089974) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 105014500982822) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 9002812830075578630164) (lf 3408175) (lf 3408175))) (node (node (lf 1319063) (lf 1080973871396290576) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 9150512907644345892928) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594113032268) (lf 1004411581708681284) (lf 13429788193594113032268) (lf 13429788193594113032268)) (node (lf 3473761) (lf 8560172045895129923620) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 7231970444888118886438) (lf 1106053)) (node (lf 6509830161) (lf 8265123208911926280208) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 1008919579651211342) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974511) (lf 1004418178912763974) (lf 1974511) (lf 1974511))) (node (node (lf 10268844169) (lf 109964250284060) (lf 945864778902454328) (lf 10268844169)) (node (lf 352269) (lf 1080947480969445400) (lf 352269) (lf 352269)) (node (lf 135804116066455) (lf 860285394489851912) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 7305757404690416893960) (lf 16980599003) (lf 16980599003))) (node (node (lf 1187977) (lf 1080971125838446656) (lf 1187977) (lf 1187977)) (node (lf 135801968320663) (lf 8265123215508996046876) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297944732) (lf 1004410478975811604) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249018097) (lf 7748479264659274694668) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 7084234350616960499728) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 9150593966940080570422) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 891806191083634730) (lf 16040911015) (lf 16040911015)) (node (lf 3473723) (lf 7748542319452104507412) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 89619861889040) (lf 891806189405798442) (lf 872488965)) (node (lf 352291) (lf 9150287705672744402968) (lf 352291) (lf 352291)) (node (lf 13893181585) (lf 963883575726948428) (lf 13893181585) (lf 13893181585)) (node (lf 16309182643) (lf 1099000918181838922) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 1135014318951071772) (lf 7748542341442337062972) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 9298167903037351002136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956272664) (lf 1098983321566609416) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 141304224719069) (lf 7453151215494289850380) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1220629) (lf 138551888470140) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 9297996778346138517550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 1099000914557960212) (lf 843877) (lf 843877)) (node (lf 3260681) (lf 9002956940865608237068) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230805) (lf 9150287701274697891856) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 963872580610654266) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 1099000916571226162) (lf 16712016103) (lf 16712016103)) (node (lf 3211591) (lf 7748398213060121411620) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 981874338628845584) (lf 8560136024794692288562) (lf 11074183301)) (node (lf 15503581351) (lf 8264961083723387158552) (lf 15503581351) (lf 15503581351)) (node (lf 1089990970954113218) (lf 1135039055815114828) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 6272523563778688778248) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973579) (lf 864791194952532022) (lf 9003002007648207601732) (lf 1140973579)) (node (lf 12282388627) (lf 837755297698627612) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 1004410478438940684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 909407) (lf 6272640659568023879692) (lf 909407) (lf 909407))) (node (node (lf 10268893331) (lf 981897981551394894) (lf 10268893331) (lf 10268893331)) (node (lf 8389107771) (lf 8265069182209072152622) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 945860936114782244) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 7231871355800711905300) (lf 3490079) (lf 3490079))) (node (node (lf 8117414157133615939732) (lf 8855274904083629555728) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128106595147973) (lf 1008916280579457088) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 882810542942093372) (lf 16040943787) (lf 16040943787)) (node (lf 3227987) (lf 1044925280483213348) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355901063) (lf 89620398833688) (lf 9002956961756329164850) (lf 13355901063)) (node (lf 127554490237064) (lf 8265006119719660945432) (lf 127554490237064) (lf 127554490237064)) (node (lf 958557) (lf 9298167939321234718810) (lf 958557) (lf 958557)) (node (lf 113643749955258445950943288) (lf 6272631650169745866760) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187857) (lf 1008908582051905594) (lf 1187857) (lf 1187857)) (node (lf 134153036513444) (lf 1080973872201596956) (lf 134153036513444) (lf 134153036513444)) (node (lf 6510321693) (lf 860277698713649172) (lf 6510321693) (lf 6510321693)) (node (lf 9445859000902036996286) (lf 6936777489418304241676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88520954912905) (lf 1080983770423492698) (lf 88520954912905) (lf 88520954912905)) (node (lf 1135012671898730652) (lf 864791189114060854) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638241477) (lf 909818390569893926) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 945837291111645204) (lf 3522863) (lf 3522863))) (node (node (lf 1269911) (lf 963849490866470928) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 8265123235300205346880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 945863686705791044) (lf 7449731119) (lf 7449731119)) (node (lf 3162467) (lf 8117477209723059650596) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 8560136018197622521894) (lf 1597573)) (node (lf 12953329821) (lf 9150666003643397701648) (lf 12953329821) (lf 12953329821)) (node (lf 12322848423038629232654) (lf 1080981571735781462) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1990771) (lf 1044957722384859206) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 107212853313564) (lf 990907372917112888) (lf 1138699)) (node (lf 499725) (lf 8265069170114444247064) (lf 499725) (lf 499725)) (node (lf 1108007568553853078) (lf 1004410478170505224) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250203) (lf 9002857859474782650376) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422773267) (lf 13423108172) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974220062870) (lf 9298167905236374257692) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778327) (lf 909808494965243924) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 7305793435686459179020) (lf 17248952513) (lf 17248952513))) (node (node (lf 8043618171440365453450) (lf 7895891089861657165840) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1614019) (lf 864793388137316410) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1044940128319766570) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 9002956945263654748180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 819744752043212816) (lf 7231970447087142141994) (lf 1409392645)) (node (lf 1400995) (lf 7084333434206809341976) (lf 1400995) (lf 1400995)) (node (lf 15101141137) (lf 1135020364117164108) (lf 15101141137) (lf 15101141137)) (node (lf 8389599349) (lf 1044950569250971730) (lf 8389599349) (lf 8389599349))) (node (node (lf 42333143965709) (lf 878307492130979886) (lf 9002956967253887303740) (lf 42333143965709)) (node (lf 1581201) (lf 7084333436405832597532) (lf 1581201) (lf 1581201)) (node (lf 51133398212635) (lf 1004384090159480844) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975708) (lf 6125057699778824273932) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86321931657363) (lf 117660831105100) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816351084699) (lf 9150449847353957941294) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 860285396368900132) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 6272631656766815633428) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 783705505100316688) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504384708614) (lf 1135009369000869946) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 122608700391480) (lf 16712016101) (lf 16712016101)) (node (lf 3342663) (lf 7231925407792333471780) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 1080971122617221136) (lf 7748515314347014651954) (lf 1105927)) (node (lf 127005875364007) (lf 837753098675372056) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 9150548944137946316878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 7453115184498247565320) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239499) (lf 100066497495094) (lf 8560280153176907939914) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 900825489059872796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321755) (lf 1004413776973873164) (lf 6510321755) (lf 6510321755)) (node (lf 2105583) (lf 7305658327697637818380) (lf 2105583) (lf 2105583))) (node (node (lf 12282159251) (lf 1080977173353726030) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 8855446057362144362542) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 1004423674189283364) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 765693304271880212) (lf 3260709) (lf 3260709))) (node (node (lf 270363) (lf 8265006115321614434320) (lf 270363) (lf 270363)) (node (lf 128106595147913) (lf 927847081589702720) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764498567338) (lf 1004418178241675324) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293529) (lf 7453331372673524531236) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13745036271621) (lf 963877532842246168) (lf 882808885621522488) (lf 13745036271621)) (node (lf 129205167055019) (lf 109961363947544) (lf 129205167055019) (lf 129205167055019)) (node (lf 958485) (lf 9298240000213807661152) (lf 958485) (lf 958485)) (node (lf 1153058410315284712) (lf 7231862342004387381256) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10035172900632860393480) (lf 109964049014848) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 963856087936237596) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 1004393986301149204) (lf 8389369933) (lf 8389369933)) (node (lf 8658067553) (lf 9002812825677532119052) (lf 8658067553) (lf 8658067553))) (node (node (lf 84122707067016) (lf 1080987066810892384) (lf 84122707067016) (lf 84122707067016)) (node (lf 516143) (lf 9298023804341949300790) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 1004423674323501094) (lf 15369543845) (lf 15369543845)) (node (lf 3309875) (lf 7231970434992514236436) (lf 3309875) (lf 3309875))) (node (node (lf 1237135) (lf 1116971880478769168) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212802) (lf 9298167925027583557696) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 990899676537126980) (lf 16175194287) (lf 16175194287)) (node (lf 3178857) (lf 9003056033251550101540) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 7231925408891845099558) (lf 90117)) (node (lf 2214830097) (lf 8855364976076177129488) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688581) (lf 117661166649420) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 1098986074036666436) (lf 16040714415) (lf 16040714415))) (node (node (lf 1188963496839159812) (lf 1116999920173121560) (lf 1098981670956531768) (lf 1188963496839159812)) (node (lf 1053937981793255562) (lf 1080973871933161496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 860268901815189512) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 7231925392399170682888) (lf 2056315) (lf 2056315))) (node (node (lf 9731956877) (lf 927848738507571264) (lf 9731956877) (lf 9731956877)) (node (lf 65424633159703) (lf 1134992876326453276) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709890977949) (lf 105013293023252) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 945832893065134092) (lf 8657969249) (lf 8657969249))) (node (node (lf 6107144219) (lf 1117024662070427760) (lf 6107144219) (lf 6107144219)) (node (lf 1581121) (lf 1117002670965456950) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 801734198536060970) (lf 7047274535) (lf 7047274535)) (node (lf 3178809) (lf 9002857866071852417044) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204363) (lf 3416479) (lf 7748524314949199642662) (lf 1204363)) (node (lf 12953329809) (lf 7084252369413516525592) (lf 12953329809) (lf 12953329809)) (node (lf 13893197967) (lf 1117012567778066522) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 1004418179181199434) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403029131) (lf 981891931620196380) (lf 7453367414664683094076) (lf 10403029131)) (node (lf 11745452199) (lf 9150548914451132366872) (lf 11745452199) (lf 11745452199)) (node (lf 8120967255) (lf 945860934235734024) (lf 8120967255) (lf 8120967255)) (node (lf 8389566557) (lf 9002956938666584981512) (lf 8389566557) (lf 8389566557))) (node (node (lf 14161191059) (lf 119860190535770) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023577) (lf 7084369475098456277038) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 990896931314827284) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 9002893890470824935436) (lf 3195139) (lf 3195139))) (node (node (lf 85837127537679366701088780) (lf 6420169578360718196752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5167947781) (lf 109963645648954) (lf 5167947781) (lf 5167947781)) (node (lf 13282196226605860044900) (lf 882803389875388466) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 6936723459416915230756) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 109964250185744) (lf 8560172049193664806954) (lf 4630814725)) (node (lf 1876133) (lf 8855220865286147522584) (lf 1876133) (lf 1876133)) (node (lf 131955221397648) (lf 1008926169741606988) (lf 131955221397648) (lf 131955221397648)) (node (lf 139104933028069) (lf 1044957723861254236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321394720901) (lf 1008901984982138926) (lf 7748542345840383574084) (lf 86321394720901)) (node (lf 1466419) (lf 9297942725255005323292) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 765688908842614796) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609204125884) (lf 7231862344203410636812) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10268876933) (lf 131952334995532) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150619963546) (lf 1008916279371497518) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 882810541331480612) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 7305649324896429572116) (lf 3277077) (lf 3277077))) (node (node (lf 121508719763613) (lf 9297942718657935556624) (lf 121508719763613) (lf 121508719763613)) (node (lf 118211393151111) (lf 9150666026733141884986) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016073) (lf 122609640030264) (lf 16712016073) (lf 16712016073)) (node (lf 3342667) (lf 8560090981101837107236) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9597689991) (lf 783715955561054232) (lf 8117459203021131530290) (lf 9597689991)) (node (lf 1368201) (lf 9150422813661565763608) (lf 1368201) (lf 1368201)) (node (lf 6241804357) (lf 8265123247394833252438) (lf 6241804357) (lf 6241804357)) (node (lf 16577650871) (lf 6051198663690790535176) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892722831) (lf 864793393975787578) (lf 13892722831) (lf 13892722831)) (node (lf 16443138213) (lf 9150449837458353291292) (lf 16443138213) (lf 16443138213)) (node (lf 8389369947) (lf 1004423672578670604) (lf 8389369947) (lf 8389369947)) (node (lf 2056415) (lf 765688906225369100) (lf 2056415) (lf 2056415))) (node (node (lf 7896026202252887867526) (lf 1008923977362178134) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 9298276001523035996206) (lf 12685107357) (lf 12685107357)) (node (lf 958565) (lf 860280998456541222) (lf 958565) (lf 958565)) (node (lf 3260711) (lf 7305712375291212873748) (lf 3260711) (lf 3260711))) (node (node (lf 778255) (lf 963880281084444688) (lf 778255) (lf 778255)) (node (lf 1044945627757707400) (lf 1116998268757835840) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 925773) (lf 1099000917242314812) (lf 925773) (lf 925773)) (node (lf 3318163) (lf 7453367401470543560740) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3482023) (lf 891803990382542886) (lf 90119)) (node (lf 4362346521) (lf 8855401004873196158992) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688525) (lf 136352864600140) (lf 51132458688525) (lf 51132458688525)) (node (lf 8657969257) (lf 1004413780866187334) (lf 8657969257) (lf 8657969257))) (node (node (lf 13490004103) (lf 878304192388087836) (lf 990899676335603768) (lf 13490004103)) (node (lf 2885984269) (lf 963853888912982040) (lf 2885984269) (lf 2885984269)) (node (lf 135804116164807) (lf 738665112055087112) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255135803) (lf 882780298319167496) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 1008911880586788928) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 8265105201110486532124) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160135155868) (lf 1004406080929234964) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249050865) (lf 7231970430594467725324) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 5756068777307456864272) (lf 12550643867) (lf 12550643867)) (node (lf 12953559201) (lf 1135007169977614390) (lf 12953559201) (lf 12953559201)) (node (lf 15638257863) (lf 882798991828877354) (lf 15638257863) (lf 15638257863)) (node (lf 3326265) (lf 8560172037099036901396) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597587) (lf 3408255) (lf 9002812842170206535722) (lf 1597587)) (node (lf 1335331) (lf 8043483061248158040088) (lf 1335331) (lf 1335331)) (node (lf 8781650092016033906830) (lf 1117024662405972080) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1044946171204460618) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 1080971123422527516) (lf 9002893916859104002108) (lf 13624270987)) (node (lf 16040452263) (lf 9298140881439586730008) (lf 16040452263) (lf 16040452263)) (node (lf 794649) (lf 1044940126038065160) (lf 794649) (lf 794649)) (node (lf 139105067245789) (lf 666609714423037964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14161240211) (lf 131954818441328) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 8264979110216524578862) (lf 1531963) (lf 1531963)) (node (lf 17248821469) (lf 1044916484390510612) (lf 17248821469) (lf 17248821469)) (node (lf 3350935) (lf 8117477196528920117260) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736230924) (lf 7600761199080276983824) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026930679425286276) (lf 1117002671233892410) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621361844068098148) (lf 1004423675128807474) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293509) (lf 7231889378995314442276) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 927848735286345744) (lf 7231970451485188653106) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 900819991233216536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438020456222074355730) (lf 1117015860944044108) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 1099005867393450088) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85771571798154) (lf 1116999921649516590) (lf 8117513256112264724548) (lf 85771571798154)) (node (lf 11289920813158002606098) (lf 9150404801462079504412) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120410684874907) (lf 860290892316508172) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 8117306059743079727116) (lf 1007727) (lf 1007727))) (node (node (lf 3691192343) (lf 138549404860492) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 1008901980485681198) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 891802892548751396) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 9002749779680795328532) (lf 3522845) (lf 3522845))) (node (node (lf 121508719730829) (lf 900822189719633936) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466154191170060422) (lf 927851487286640704) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876587) (lf 127558314950712) (lf 876587) (lf 876587)) (node (lf 3490127) (lf 891802890870915108) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 109962102767640) (lf 9002920932959310135346) (lf 11208351879)) (node (lf 1908901) (lf 7600923333064909127704) (lf 1908901) (lf 1908901)) (node (lf 5570600981) (lf 9150666042126304673878) (lf 5570600981) (lf 5570600981)) (node (lf 66528306077753) (lf 7231790284410349322248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 107214866579514) (lf 13892706439) (lf 13892706439)) (node (lf 16443220117) (lf 963880281889751068) (lf 16443220117) (lf 16443220117)) (node (lf 68725718605853) (lf 1098983321835044876) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 8560054939110678544396) (lf 2023615) (lf 2023615))) (node (node (lf 3825410069) (lf 1008926174237950042) (lf 3825410069) (lf 3825410069)) (node (lf 16980123837) (lf 9150422830154240180278) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 860290894061338662) (lf 7852564517) (lf 7852564517)) (node (lf 3440943) (lf 846758097833099284) (lf 3440943) (lf 3440943))) (node (node (lf 1319055) (lf 1117002668415320080) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 9298086860234290741312) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 909834889686761540) (lf 1957999) (lf 1957999)) (node (lf 3490145) (lf 9002893903664964468772) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 7305757421183091310630) (lf 1138821)) (node (lf 6510092321) (lf 8855446040869469945872) (lf 6510092321) (lf 6510092321)) (node (lf 5167947789) (lf 1117005970708299854) (lf 5167947789) (lf 5167947789)) (node (lf 17248952553) (lf 990900776048754758) (lf 17248952553) (lf 17248952553))) (node (node (lf 13490069641) (lf 85767007526940) (lf 990902974870536248) (lf 13490069641)) (node (lf 4093943821) (lf 1116976278525280280) (lf 4093943821) (lf 4093943821)) (node (lf 1108007568553951430) (lf 860290892048072712) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980598971) (lf 7453331357280361742344) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319057) (lf 1116999922857476160) (lf 1319057) (lf 1319057)) (node (lf 855784546461073558) (lf 9298140883638609985564) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138553499295900) (lf 891817739512496148) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249018081) (lf 8117414146134136815628) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627467) (lf 900803498021683216) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 9150666024534118629430) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 945860936517435434) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 8560199058696801173524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 878285499884830736) (lf 990885382684344362) (lf 1409359877)) (node (lf 417827) (lf 9297861658262689251352) (lf 417827) (lf 417827)) (node (lf 16175079631) (lf 981897974504865868) (lf 16175079631) (lf 16175079631)) (node (lf 9224480056519836713138) (lf 990907373118521426) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 819750800632234030) (lf 8117477222917199183932) (lf 7453250302387237781643)) (node (lf 1581231) (lf 9150666008041444212760) (lf 1581231) (lf 1581231)) (node (lf 1794139) (lf 1098953083654496264) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 8117234002149041668108) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1946329107) (lf 113260637044812) (lf 1946329107) (lf 1946329107)) (node (lf 103916399648939) (lf 900825490267832366) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 860278799299035172) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 8560280119092047478796) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186381) (lf 9297861653864642740240) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027736550504854511682) (lf 1008908577555447866) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257865) (lf 105015977410616) (lf 15638257865) (lf 15638257865)) (node (lf 3227975) (lf 8117333094534983532580) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 981891930814890000) (lf 9002857882564526833714) (lf 13221666949)) (node (lf 12282290311) (lf 8855256894083166552088) (lf 12282290311) (lf 12282290311)) (node (lf 981902380672499858) (lf 1135043453861691468) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 630578718380752904) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973575) (lf 878307492667850806) (lf 9003056050843736145988) (lf 1140973575)) (node (lf 16308953267) (lf 8264979100320919928860) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029609626) (lf 891789698409218060) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457138689183988937637950) (lf 747674507715854348) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893319) (lf 1008919577168183374) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 9150512897748741242926) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 945846088077295652) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 7305658332095684329492) (lf 3522847) (lf 3522847))) (node (node (lf 8117414157133615939724) (lf 900825488254566416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 110514274869385) (lf 1080973874617516096) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 882808887433527356) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 1098968476816965668) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13356032135) (lf 107212584878104) (lf 8560280139982768406578) (lf 13356032135)) (node (lf 1400875) (lf 8855301930079440338968) (lf 1400875) (lf 1400875)) (node (lf 761877) (lf 9150666044325327929434) (lf 761877) (lf 761877)) (node (lf 136905775554793) (lf 6567779555349635563528) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9346855575561) (lf 1008913531397734458) (lf 9346855575561) (lf 9346855575561)) (node (lf 134153036513428) (lf 1117002669220626460) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725987057741) (lf 738671709124853780) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105473) (lf 7231925394598193938444) (lf 2105473) (lf 2105473))) (node (node (lf 720660063086346376) (lf 1117012567442522202) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532543) (lf 7600923349557583544374) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 945847187588923430) (lf 15638241445) (lf 15638241445)) (node (lf 3162419) (lf 990873288056438804) (lf 3162419) (lf 3162419))) (node (node (lf 1269903) (lf 981863889644388368) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 9298140903429819285568) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 945863680263340100) (lf 16175194347) (lf 16175194347)) (node (lf 3195235) (lf 8560199067492894195748) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 9002857875967457067046) (lf 1138823)) (node (lf 15100813469) (lf 9298239956233342550032) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339945998) (lf 1117010368754810966) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 1098987173548294214) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885787659) (lf 927831143905607708) (lf 1098993765584617528) (lf 2885787659)) (node (lf 1433647) (lf 9150512885654113337368) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 891787499385962504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 7305793433487435923464) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570453523) (lf 13423370316) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 9150666010240467468316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1004413777510744084) (lf 778319) (lf 778319)) (node (lf 17248821441) (lf 7453367388276404027404) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 8264825971336519286800) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 7600923351756606799930) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1044957720505810986) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 9003001981259928535060) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 837759150552727568) (lf 8117414162626811232298) (lf 2483134469)) (node (lf 1466531) (lf 900815593186639896) (lf 1466531) (lf 1466531)) (node (lf 16174882961) (lf 981902372551442508) (lf 16174882961) (lf 16174882961)) (node (lf 13724936103172250681444) (lf 1044957723190165586) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5167521805) (lf 109962841055278) (lf 8560280145480326545468) (lf 5167521805)) (node (lf 1974465) (lf 900815593455075356) (lf 1974465) (lf 1974465)) (node (lf 104576584825608357357961242) (lf 860277698176778252) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975676) (lf 6272631652368769122316) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268876947) (lf 119857706909772) (lf 10268876947) (lf 10268876947)) (node (lf 138001260109995) (lf 9298023799943902789678) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 105014366765092) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 6567779561946705330196) (lf 3408145) (lf 3408145))) (node (node (lf 103914654638229) (lf 7895990169053459496976) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217821735768159698950) (lf 9150566947541339553850) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241481) (lf 108858027065400) (lf 15638241481) (lf 15638241481)) (node (lf 3162443) (lf 7305712384087305895972) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1543577607) (lf 1116999919636250640) (lf 8117450195821876772914) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 7896044216647034552344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 761939) (lf 8855419053356566134862) (lf 761939) (lf 761939)) (node (lf 16577880279) (lf 7748263089678137262088) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239495) (lf 107214598144054) (lf 9003056054142271029322) (lf 3154239495)) (node (lf 12685041829) (lf 864776895462899740) (lf 12685041829) (lf 12685041829)) (node (lf 53332555817037) (lf 945860934504169484) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105567) (lf 7453232280287582666764) (lf 2105567) (lf 2105567))) (node (node (lf 14429642899) (lf 1117005970372755534) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 9150593962542034059310) (lf 8389107741) (lf 8389107741)) (node (lf 860261) (lf 1044940127917113380) (lf 860261) (lf 860261)) (node (lf 3309861) (lf 6936741465019331723284) (lf 3309861) (lf 3309861))) (node (node (lf 270351) (lf 9150449830861283524624) (lf 270351) (lf 270351)) (node (lf 15638012101) (lf 963875879145537600) (lf 15638012101) (lf 15638012101)) (node (lf 7584178253) (lf 1004423675799896124) (lf 7584178253) (lf 7584178253)) (node (lf 3342681) (lf 7748479277853414228004) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9739988966106397196292) (lf 981891931351760920) (lf 909830483788398648) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 927851484602286104) (lf 129204361715851) (lf 129204361715851)) (node (lf 7852499013) (lf 9298276029010826690656) (lf 7852499013) (lf 7852499013)) (node (lf 140754200477940) (lf 6936723444023752441864) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1224988445433233416) (lf 109964250579008) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 981870486714155036) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241755165) (lf 860280997248581652) (lf 6241755165) (lf 6241755165)) (node (lf 8658067521) (lf 846753699786588172) (lf 8658067521) (lf 8658067521))) (node (node (lf 87971199107208) (lf 1080987068958376032) (lf 87971199107208) (lf 87971199107208)) (node (lf 1581247) (lf 109963377213494) (lf 1581247) (lf 1581247)) (node (lf 1099005867796758692) (lf 1044940128051331110) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3326259) (lf 7305757411287486660628) (lf 3326259) (lf 3326259))) (node (node (lf 1564823) (lf 1134986279256686608) (lf 1564823) (lf 1564823)) (node (lf 981897982089117834) (lf 9150666030031676768320) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 1004423676336767044) (lf 16040943823) (lf 16040943823)) (node (lf 3211625) (lf 6567806593440074252326) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 9002812839971183280166) (lf 155653)) (node (lf 4362346525) (lf 9150512881256066826256) (lf 4362346525) (lf 4362346525)) (node (lf 5167996997) (lf 119860189937740) (lf 5167996997) (lf 5167996997)) (node (lf 8855513644349823500462) (lf 1098986069003329604) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84122371432583) (lf 1135014318682636312) (lf 891820483057057848) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 1117002668952191000) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5839151175) (lf 666607518017028104) (lf 5839151175) (lf 5839151175)) (node (lf 8389615707) (lf 8117369107938839773192) (lf 8389615707) (lf 8389615707))) (node (node (lf 1187983) (lf 963877535526600768) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407855638) (lf 7896134290838605381660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 81370236256276) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 990868890009927692) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 1135039058432458864) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 1135017069474971702) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 105014769418282) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 7453367392674450538516) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335435) (lf 3539325) (lf 8560235097389424853030) (lf 1335435)) (node (lf 15100813457) (lf 900805697581842456) (lf 15100813457) (lf 15100813457)) (node (lf 16040714439) (lf 1080987069293920352) (lf 16040714439) (lf 16040714439)) (node (lf 16443662547) (lf 990902975072010314) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476770955) (lf 1008895937198424092) (lf 7748515319844572790844) (lf 11476770955)) (node (lf 11745452175) (lf 9298122867041077215256) (lf 11745452175) (lf 11745452175)) (node (lf 6510272537) (lf 945830694914506760) (lf 6510272537) (lf 6510272537)) (node (lf 8389566525) (lf 6051198665889813790732) (lf 8389566525) (lf 8389566525))) (node (node (lf 12013723795) (lf 119860190797914) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058262908952) (lf 9150404811357684154414) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1843297) (lf 990873288258060308) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 7453376395475658784780) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663781805736280084) (lf 7084252365015470014480) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940561512599404548) (lf 981894682412531770) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621357445551800420) (lf 1004410480989077554) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178821) (lf 7453232293481722200100) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 89619861962768) (lf 9002893906963499352106) (lf 9463472261)) (node (lf 1368103) (lf 9150368770466037219352) (lf 1368103) (lf 1368103)) (node (lf 131956429406352) (lf 1117012562409111628) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980582645) (lf 1098999263142862940) (lf 16980582645) (lf 16980582645))) (node (node (lf 702640716170477700) (lf 1008913530592428078) (lf 8117477227315245695044) (lf 702640716170477700)) (node (lf 63225878437907) (lf 7084369465202851627036) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 860285394758287372) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056891) (lf 7305649320498383061004) (lf 1056891) (lf 1056891))) (node (node (lf 10537312389) (lf 131954482479180) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 1080973873409556526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 882795693293994020) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 7453223277486374420500) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 7084369458605781860368) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466157489772093634) (lf 9298239979323086733370) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052579048063176) (lf 120952655151160) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359055) (lf 9002812838871671652388) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 878301993096364056) (lf 9002902918560800620594) (lf 10134560903)) (node (lf 1908903) (lf 9297996766251510611992) (lf 1908903) (lf 1908903)) (node (lf 7852499027) (lf 8855446079352376918102) (lf 7852499027) (lf 7852499027)) (node (lf 9150697582724241866934) (lf 6272559592575707807752) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222795) (lf 878307492936286266) (lf 11745222795) (lf 11745222795)) (node (lf 16443138197) (lf 9298023790048298139676) (lf 16443138197) (lf 16443138197)) (node (lf 6241869853) (lf 1044940126306500620) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 6936741460621285212172) (lf 2056383) (lf 2056383))) (node (node (lf 1253401) (lf 1080981571400237142) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 900822192269770806) (lf 16980091067) (lf 16980091067)) (node (lf 827461) (lf 765703202493775910) (lf 827461) (lf 827461)) (node (lf 3309863) (lf 7453286327881157722132) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614215221262) (lf 981894679593959440) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 1135012667535753280) (lf 1663051) (lf 1663051)) (node (lf 827469) (lf 891820491177246788) (lf 827469) (lf 827469)) (node (lf 3375457) (lf 7748515306650433257508) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155655) (lf 3506545) (lf 945847186716295206) (lf 155655)) (node (lf 6509830169) (lf 9150548910053085855760) (lf 6509830169) (lf 6509830169)) (node (lf 5167996941) (lf 138551887888460) (lf 5167996941) (lf 5167996941)) (node (lf 1657395039200723048) (lf 945864786217418822) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268778629) (lf 864780749122306076) (lf 1044942872669356088) (lf 10268778629)) (node (lf 352293) (lf 981868287690899480) (lf 352293) (lf 352293)) (node (lf 118211661586583) (lf 860278797419986952) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599027) (lf 990866690986672136) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715085) (lf 1008913531800387648) (lf 10805715085) (lf 10805715085)) (node (lf 135801968418983) (lf 8855401011470265925660) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 882810540257738772) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 7305757406889440149516) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698127515) (lf 6420151563962208682000) (lf 14698127515) (lf 14698127515)) (node (lf 17248559293) (lf 9150512902146787754038) (lf 17248559293) (lf 17248559293)) (node (lf 15638257831) (lf 1004410480452206634) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 9002893894868871446548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 846770192461004842) (lf 7158066364012550996100)) (node (lf 303139) (lf 8264843990133075312664) (lf 303139) (lf 303139)) (node (lf 15101190345) (lf 1135039060915486832) (lf 15101190345) (lf 15101190345)) (node (lf 16846315731) (lf 1044957722653294666) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 1116999920441557020) (lf 7453376421863937851452) (lf 11476885643)) (node (lf 96218744414351) (lf 8855446045267516456984) (lf 96218744414351) (lf 96218744414351)) (node (lf 991257) (lf 1044909887320743944) (lf 991257) (lf 991257)) (node (lf 139105067245757) (lf 6936642381429482881036) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161436819) (lf 131954818703472) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 8855274920576303972398) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304993) (lf 1044957719029415956) (lf 15101304993) (lf 15101304993)) (node (lf 3178761) (lf 8560199054298754662412) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 8264843985735028801552) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 1135017069743407162) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 1044940128856637490) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342661) (lf 7305676355290286866468) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 963859940119330832) (lf 7748479285549995622450) (lf 11074117765)) (node (lf 12282355879) (lf 819738700165857304) (lf 12282355879) (lf 12282355879)) (node (lf 133605361377491) (lf 1135030259721961548) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543))) (node (node (lf 85771370446980) (lf 1135002774548742190) (lf 9002956971651933814852) (lf 85771370446980)) (node (lf 11289920815357025861650) (lf 7084387479601361141788) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675210) (lf 882810539720867852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 8560027917512914272268) (lf 1007711) (lf 1007711))) (node (node (lf 5838675991) (lf 138551552344140) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 1080959575597350958) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 909832139095752740) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 747678905762365460) (lf 3359007) (lf 3359007))) (node (node (lf 6936696433977169445004) (lf 837748700628860944) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486466157489704943750) (lf 963880284305670208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 134153237332024) (lf 7181262891) (lf 7181262891)) (node (lf 3539279) (lf 945846087204667428) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355835527) (lf 109964250251288) (lf 8117513246216660074546) (lf 13355835527)) (node (lf 15637717129) (lf 7896071238244798824472) (lf 15637717129) (lf 15637717129)) (node (lf 7852417045) (lf 9298239994716249522262) (lf 7852417045) (lf 7852417045)) (node (lf 8121131065) (lf 7748299118475156291592) (lf 8121131065) (lf 8121131065))) (node (node (lf 13892968591) (lf 927843788759089210) (lf 13892968591) (lf 13892968591)) (node (lf 16443023509) (lf 981894680399265820) (lf 16443023509) (lf 16443023509)) (node (lf 6510321741) (lf 1098955282677751820) (lf 6510321741) (lf 6510321741)) (node (lf 1958111) (lf 9002776796880513089548) (lf 1958111) (lf 1958111))) (node (node (lf 3825410057) (lf 1008926176385433690) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472861) (lf 9297996782744185028662) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778560549) (lf 882796792805621798) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 882786895388934164) (lf 3457327) (lf 3457327))) (node (node (lf 1564833) (lf 1135017066924834832) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 8265105220901695832128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211023) (lf 909834883244310596) (lf 7584211023) (lf 7584211023)) (node (lf 3514795) (lf 8117459195324550135844) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 7748479278952925855782) (lf 1204357)) (node (lf 10805813401) (lf 9150593946049359642640) (lf 10805813401) (lf 10805813401)) (node (lf 6241755149) (lf 981902379933450326) (lf 6241755149) (lf 6241755149)) (node (lf 1974505) (lf 1004423676470984774) (lf 1974505) (lf 1974505))) (node (node (lf 13490135177) (lf 89620667269148) (lf 1044946171204288568) (lf 13490135177)) (node (lf 499749) (lf 1134990677303197720) (lf 499749) (lf 499749)) (node (lf 999917328870719638) (lf 882810539452432392) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315739) (lf 8117414143935113560072) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 1135012670153392192) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 8855446047466539712540) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794719) (lf 891794096455729172) (lf 794719) (lf 794719)) (node (lf 17249018049) (lf 8560136003903971360780) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111115) (lf 684626313297985552) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 9298276005921082507318) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1004418177033715754) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 9002920916466635718676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 734172510832263184) (lf 1044928579018096682) (lf 2483101701)) (node (lf 1351843) (lf 6715398552731947221016) (lf 1351843) (lf 1351843)) (node (lf 15101190289) (lf 1008919572671742028) (lf 15101190289) (lf 15101190289)) (node (lf 2007157) (lf 1004423677276291154) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 837765199141748782) (lf 8560199080687033729084) (lf 1155085)) (node (lf 1433745) (lf 9298239960631389061144) (lf 1433745) (lf 1433745)) (node (lf 51133398278219) (lf 860268902083624972) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224522429) (lf 8559955859918876213260) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1946361877) (lf 113262784528460) (lf 1946361877) (lf 1946361877)) (node (lf 103916399583387) (lf 7600923345159537033262) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 860280998322323492) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 9003001976861882023948) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 7084333429808762830864) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 1080966172667117626) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803301) (lf 107764957872184) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260743) (lf 8560054952304818077732) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 1008895936393117712) (lf 7305793456577180106802) (lf 13221798021)) (node (lf 15503646887) (lf 9297978751853001097240) (lf 15503646887) (lf 15503646887)) (node (lf 1089988771729391762) (lf 8043744299713359953998) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 6936606350433440595976) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 109963377033251) (lf 8117513257211776352326) (lf 3154255887)) (node (lf 12550824083) (lf 9150422815860589019164) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956382669815962) (lf 1004411577950584844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 6936723446222775697420) (lf 2105595) (lf 2105595))) (node (node (lf 12282175639) (lf 1008919579315667022) (lf 12282175639) (lf 12282175639)) (node (lf 4362575901) (lf 9298086850338686091310) (lf 4362575901) (lf 4362575901)) (node (lf 1597603) (lf 990896932388569124) (lf 1597603) (lf 1597603)) (node (lf 3178789) (lf 8560036929110215540756) (lf 3178789) (lf 3178789))) (node (node (lf 8117414155484147122316) (lf 864770298393133072) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638012103) (lf 1117002671636545600) (lf 15638012103) (lf 15638012103)) (node (lf 16846250155) (lf 1004410481660166204) (lf 16846250155) (lf 16846250155)) (node (lf 3178841) (lf 7231970443788607258660) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7305658333200028598407) (lf 927848735823216664) (lf 9003001997752602951730) (lf 7305658333200028598407)) (node (lf 3959808043) (lf 9150449835259330035736) (lf 3959808043) (lf 3959808043)) (node (lf 958533) (lf 9298276025712291807322) (lf 958533) (lf 958533)) (node (lf 141303956283625) (lf 738665109437841416) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143082815497) (lf 1080966176089964602) (lf 18143082815497) (lf 18143082815497)) (node (lf 134152365310100) (lf 1135017067730141212) (lf 134152365310100) (lf 134152365310100)) (node (lf 53332555702301) (lf 1004392886789505044) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067577) (lf 8117369110137863028748) (lf 8658067577) (lf 8658067577))) (node (node (lf 720660063086346376) (lf 1135026963804553306) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516155) (lf 8265006136212335362102) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 1004418176765280294) (lf 16443547845) (lf 16443547845)) (node (lf 3195187) (lf 1044916484390191124) (lf 3195187) (lf 3195187))) (node (node (lf 1564827) (lf 1008885487811264528) (lf 1564827) (lf 1564827)) (node (lf 120410416439435) (lf 8855446067257749012544) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 1004418178778546244) (lf 16175194343) (lf 16175194343)) (node (lf 3309923) (lf 9002956954059747770404) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 7305793449980110340134) (lf 1204359)) (node (lf 10805780625) (lf 9298275985030361579536) (lf 10805780625) (lf 10805780625)) (node (lf 12322920488879339913230) (lf 1135024767264325718) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 1098987168514957382) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033271307) (lf 927848736091652124) (lf 1044956066809086008) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 8043744270026546003992) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 794711) (lf 909832137216704520) (lf 794711) (lf 794711)) (node (lf 16846119099) (lf 7453367386077380771848) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 113263120769102) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 9298239962830412316700) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843423) (lf 945860935041040404) (lf 1843423) (lf 1843423)) (node (lf 9482761497348356702400) (lf 7748515293456293724172) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 33537050976269) (lf 8855121781696298680336) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 8265006138411358617658) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1098983323848310826) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473729) (lf 9003056024455457079316) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 864780748316999696) (lf 8560136020396645777450) (lf 4630618117)) (node (lf 1351717) (lf 783709903146827800) (lf 1351717) (lf 1351717)) (node (lf 16175079569) (lf 1008923970718318668) (lf 16175079569) (lf 16175079569)) (node (lf 139104933028083) (lf 1098993770618060882) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5167620109) (lf 95668450983982) (lf 9003002003250161090620) (lf 5167620109)) (node (lf 1974417) (lf 783712102170083356) (lf 1974417) (lf 1974417)) (node (lf 104576584825608357357895706) (lf 738667311078342668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 6567779557548658819084) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10537312403) (lf 119859854393420) (lf 10537312403) (lf 10537312403)) (node (lf 7010609527555859234970) (lf 109962840342574) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 860290893927120932) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 738671706507608084) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682645) (lf 8264925050528321617936) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 111057050353720) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195211) (lf 7453286336677250744356) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617319431) (lf 1134996725959720976) (lf 9002893911361545863218) (lf 2617319431)) (node (lf 1368229) (lf 8043618169236979400728) (lf 1368229) (lf 1368229)) (node (lf 680005) (lf 9298140911126400680014) (lf 680005) (lf 680005)) (node (lf 16577880247) (lf 8117197971152999383048) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 1080963977066709046) (lf 9003002015344788996178) (lf 5301985295)) (node (lf 12685041813) (lf 7600923335263932383260) (lf 12685041813) (lf 12685041813)) (node (lf 68725987057755) (lf 945832893937762316) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 8117315066942334484492) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 1135020366734786638) (lf 12282159239) (lf 12282159239)) (node (lf 12953559227) (lf 9298167915131978907694) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 1044925280483532836) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 7231889370199221420052) (lf 3326245) (lf 3326245))) (node (node (lf 778273) (lf 9298023783451228373008) (lf 778273) (lf 778273)) (node (lf 13490495625) (lf 981890277923455040) (lf 13490495625) (lf 13490495625)) (node (lf 876621) (lf 1044940129527726140) (lf 876621) (lf 876621)) (node (lf 3391835) (lf 8117414159328276348964) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188959098322862084) (lf 1008895936929988632) (lf 945859281344233528) (lf 1188959098322862084)) (node (lf 129205167022219) (lf 963880281621315608) (lf 129205167022219) (lf 129205167022219)) (node (lf 6241689621) (lf 9298276037806919712880) (lf 6241689621) (lf 6241689621)) (node (lf 136905708437736) (lf 7231871349203642138632) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1224996691971784716) (lf 105564055633984) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772796951) (lf 1008892084881031196) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369885) (lf 1004396185324437524) (lf 8389369885) (lf 8389369885)) (node (lf 8658034801) (lf 882782497342423052) (lf 8658034801) (lf 8658034801))) (node (node (lf 87971199090824) (lf 1117015865977405536) (lf 87971199090824) (lf 87971199090824)) (node (lf 1564859) (lf 927851486615552054) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 1098983323579875366) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 7453331363877431509012) (lf 3359031) (lf 3359031))) (node (node (lf 1826967) (lf 7896134284241535614992) (lf 1826967) (lf 1826967)) (node (lf 1053955576127045770) (lf 9298239982621621616704) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 1044942878508122180) (lf 16040943791) (lf 16040943791)) (node (lf 3309929) (lf 765703199876530214) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 846767993437749286) (lf 286725)) (node (lf 6509830173) (lf 9298086833846011674640) (lf 6509830173) (lf 6509830173)) (node (lf 42336231399437) (lf 123158724870220) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 1099000917779185732) (lf 1974385) (lf 1974385))) (node (node (lf 10268778631) (lf 783715955829489692) (lf 909834881834975288) (lf 10268778631)) (node (lf 8633913991695749628042) (lf 1135017067461705752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7986667591) (lf 1004384089891045384) (lf 7986667591) (lf 7986667591)) (node (lf 8389615675) (lf 9002812823478508863496) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940489) (lf 981890282822516800) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 8043708243428550230044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 122605479067668) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657838145) (lf 1044912086343680012) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361555) (lf 1135043456478969976) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601568) (lf 1008906378532192310) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 93464864161834) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 7748515297854340235284) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3359103) (lf 801734195918815274) (lf 1597579)) (node (lf 15101075617) (lf 702645109854011416) (lf 15101075617) (lf 15101075617)) (node (lf 13893165199) (lf 1117015866312949856) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 1004423676739420234) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 1008913529384468508) (lf 8117450201319434911804) (lf 13624254603)) (node (lf 16040452267) (lf 8265123213309972791320) (lf 16040452267) (lf 16040452267)) (node (lf 8120885273) (lf 990866691188293640) (lf 8120885273) (lf 8120885273)) (node (lf 8389369917) (lf 6124985642184786214924) (lf 8389369917) (lf 8389369917))) (node (node (lf 14161207443) (lf 123158725419104) (lf 14161207443) (lf 14161207443)) (node (lf 11511308769138242404376) (lf 7084387489496965791790) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 8657838173) (lf 1004423673115541524) (lf 8657838173) (lf 8657838173)) (node (lf 3285391) (lf 8560181039900245147660) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 900805697044971536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125357748953282) (lf 1008916280176803898) (lf 125357748953282) (lf 125357748953282)) (node (lf 1621361843598311524) (lf 891817741525762098) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195205) (lf 765702100364902436) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 107212048007184) (lf 8560280135584721895466) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 9297942723055982067736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131956429357200) (lf 1135026961187029068) (lf 131956429357200) (lf 131956429357200)) (node (lf 16712114405) (lf 1099000919389798492) (lf 16712114405) (lf 16712114405))) (node (node (lf 702640716170477700) (lf 1080959579020197934) (lf 8560199085085080240196) (lf 702640716170477700)) (node (lf 11289668611578869858322) (lf 900819991501651996) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733373595) (lf 105012756152332) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 7453223273088327909388) (lf 1056879) (lf 1056879))) (node (node (lf 702645114753925252) (lf 136350381572172) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1548349) (lf 1117002670428586030) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 1004410480049553444) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 7748371182666264117268) (lf 3473693) (lf 3473693))) (node (node (lf 121506572181645) (lf 900819990696345616) (lf 121506572181645) (lf 121506572181645)) (node (lf 7896134315035445444742) (lf 9298276008120105762874) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 122610311200824) (lf 1925227) (lf 1925227)) (node (lf 3408207) (lf 846766893926121508) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208302727) (lf 878304192119652376) (lf 7748542335944778924082) (lf 11208302727)) (node (lf 15637733513) (lf 900825488791437336) (lf 15637733513) (lf 15637733513)) (node (lf 6241804309) (lf 9150593984532266614870) (lf 6241804309) (lf 6241804309)) (node (lf 2039929) (lf 666607515399782408) (lf 2039929) (lf 2039929))) (node (node (lf 13892706443) (lf 109964250529850) (lf 13892706443) (lf 13892706443)) (node (lf 12684927125) (lf 109961632383004) (lf 12684927125) (lf 12684927125)) (node (lf 68725718605901) (lf 1044912086343999500) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 7231889365801174908940) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 1117010368419266646) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021021) (lf 837769591349788726) (lf 139100906021021) (lf 139100906021021)) (node (lf 827429) (lf 860285396503117862) (lf 827429) (lf 827429)) (node (lf 3359023) (lf 7748434233061047418900) (lf 3359023) (lf 3359023))) (node (node (lf 1319067) (lf 1008916277358231568) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 8265069192104676802624) (lf 50033081294923) (lf 50033081294923)) (node (lf 1024077) (lf 891820484734795844) (lf 1024077) (lf 1024077)) (node (lf 3408225) (lf 8117450188125295378468) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 990883183661088806) (lf 77978150488493595035746308)) (node (lf 4362346513) (lf 9298122862643030704144) (lf 4362346513) (lf 4362346513)) (node (lf 6241755205) (lf 963883583377424462) (lf 6241755205) (lf 6241755205)) (node (lf 16175194345) (lf 945864779774967878) (lf 16175194345) (lf 16175194345))) (node (node (lf 13490004101) (lf 878307490923020316) (lf 1098986069003108408) (lf 13490004101)) (node (lf 499755) (lf 1008889885857775640) (lf 499755) (lf 499755)) (node (lf 135804116164759) (lf 860280996443275272) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599019) (lf 7231970428395444469768) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187981) (lf 1080969474624847936) (lf 1187981) (lf 1187981)) (node (lf 135801968418967) (lf 9150548916650155622428) (lf 135801968418967) (lf 135801968418967)) (node (lf 1135030266232520860) (lf 882786897200971796) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050817) (lf 7453331359479384997900) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 6715299469142098378768) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151776) (lf 9298140897932261146678) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911047) (lf 891817740988891178) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 9002902902068126203924) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3539327) (lf 882798990016839722) (lf 1089541)) (node (lf 319523) (lf 8855139800492854706200) (lf 319523) (lf 319523)) (node (lf 16174932169) (lf 1135043458961997944) (lf 16174932169) (lf 16174932169)) (node (lf 16846315699) (lf 1098989367538212938) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 1134996726765027356) (lf 8560181066288524214332) (lf 13624369291)) (node (lf 131403384971431) (lf 9150593950447406153752) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967193) (lf 1044957718224109576) (lf 8120967193) (lf 8120967193)) (node (lf 139105067049149) (lf 7231790286609372577804) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7748434236364146507923) (lf 136352865214584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 9150422825756193669166) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1153045214564941984) (lf 1098983322371915796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 9002920912068589207564) (lf 3211529) (lf 3211529))) (node (node (lf 103914386186389) (lf 8855139796094808195088) (lf 103914386186389) (lf 103914386186389)) (node (lf 125357547602052) (lf 927843783054819386) (lf 125357547602052) (lf 125357547602052)) (node (lf 136904835915977) (lf 1098983324385181746) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162439) (lf 7453250307880231714852) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 963877532305375248) (lf 8117414167024857743410) (lf 13221601413)) (node (lf 11745419399) (lf 7600878297068635340824) (lf 11745419399) (lf 11745419399)) (node (lf 120410953375891) (lf 1117024657037197388) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 6051162634893771505672) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771571798148) (lf 837769590745808950) (lf 8560280149878373056580) (lf 85771571798148)) (node (lf 12550856883) (lf 900822190524940316) (lf 12550856883) (lf 12550856883)) (node (lf 8191345281055680184474) (lf 882782499154460684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 9002749775282748817420) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 963883583041880142) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 1116988373153185838) (lf 4094124061) (lf 4094124061)) (node (lf 1925283) (lf 909817291058266148) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 6936723450620822208532) (lf 3473695) (lf 3473695))) (node (node (lf 8117288054694580748428) (lf 8264979093723850162192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490512069) (lf 981894682815184960) (lf 13490512069) (lf 13490512069)) (node (lf 16040943819) (lf 134155384815672) (lf 16040943819) (lf 16040943819)) (node (lf 3195219) (lf 990882084149461028) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208417415) (lf 83567984271384) (lf 8560235103986494619698) (lf 11208417415)) (node (lf 1908873) (lf 8043645190834743672856) (lf 1908873) (lf 1908873)) (node (lf 761925) (lf 9150593986731289870426) (lf 761925) (lf 761925)) (node (lf 8121032761) (lf 9002677715489687502856) (lf 8121032761) (lf 8121032761))) (node (node (lf 7600842263877932630150) (lf 963877535123947578) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103366039732372) (lf 1008916278163537948) (lf 103366039732372) (lf 103366039732372)) (node (lf 8389402717) (lf 1099000914021089292) (lf 8389402717) (lf 8389402717)) (node (lf 1958079) (lf 801717703244398604) (lf 1958079) (lf 1958079))) (node (node (lf 84122774184073) (lf 1080983768276009050) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091037) (lf 900825490804703286) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 1004410480183771174) (lf 16443580645) (lf 16443580645)) (node (lf 3506479) (lf 909808493555810324) (lf 3506479) (lf 3506479))) (node (node (lf 1826977) (lf 927820693310636048) (lf 1826977) (lf 1826977)) (node (lf 99740291233316286277107722) (lf 9150548936441364922432) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584210991) (lf 1004413780731969604) (lf 7584210991) (lf 7584210991)) (node (lf 3539297) (lf 9002902910864219226148) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 8117414160427787976742) (lf 1335429)) (node (lf 10805813393) (lf 9298167898639304491024) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 1008923977697722454) (lf 1695823) (lf 1695823)) (node (lf 2105585) (lf 1044943972181205062) (lf 2105585) (lf 2105585))) (node (node (lf 7379382255801213173892) (lf 85767007789084) (lf 1098989367538040888) (lf 7379382255801213173892)) (node (lf 303117) (lf 7896134288639582126104) (lf 303117) (lf 303117)) (node (lf 1108007568553951382) (lf 882780300131205128) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846315707) (lf 8560136001704948105224) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 1135014321366990912) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974220161174) (lf 9150593952646429409308) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778331) (lf 1004411578487455764) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 9002857861673805905932) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698373275) (lf 7600743184681767469072) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 900825491073138746) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1004423674591936554) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 8117513229723985657876) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 783715955024183312) (lf 1098971775351849002) (lf 4630585349)) (node (lf 1368227) (lf 6862972505321892069400) (lf 1368227) (lf 1368227)) (node (lf 16175079625) (lf 1117005965339246668) (lf 16175079625) (lf 16175079625)) (node (lf 8121131123) (lf 1044950575089516626) (lf 8121131123) (lf 8121131123))) (node (node (lf 1946296333) (lf 864786796906020910) (lf 8117513251714218213436) (lf 1946296333)) (node (lf 1974447) (lf 9298275989428408090648) (lf 1974447) (lf 1974447)) (node (lf 67626206978123) (lf 666609717040283660) (lf 67626206978123) (lf 67626206978123)) (node (lf 139104664395965) (lf 9002677717688710758412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10182728842672787832836) (lf 117658683621452) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393259) (lf 8265006131814288850990) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 1004396186398179364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 9003056020057410568204) (lf 3326221) (lf 3326221))) (node (node (lf 121508719730843) (lf 900815592649768976) (lf 121508719730843) (lf 121508719730843)) (node (lf 12027736546106338197510) (lf 1116994970222952506) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899593) (lf 107758515421240) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293511) (lf 9002776810074652622884) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7231862348606289805445) (lf 1080953530431176720) (lf 7453367409167124955186) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 7084387477402337886232) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970752647314) (lf 8265105228598277226574) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130775) (lf 7231754255613330292744) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 109963377139766) (lf 9002956974950468698186) (lf 5301739535)) (node (lf 16308986035) (lf 9297996768450533867548) (lf 16308986035) (lf 16308986035)) (node (lf 1810525) (lf 909804096918732812) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 7231871351402665394188) (lf 2105591) (lf 2105591))) (node (node (lf 14429659287) (lf 1080977171206242382) (lf 14429659287) (lf 14429659287)) (node (lf 8389140541) (lf 9298122879135705120814) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 990882084351082532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 9002758786880050085908) (lf 3195173) (lf 3195173))) (node (node (lf 8117414157133615890572) (lf 7600923328666862616592) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490512009) (lf 1135017070146060352) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 891816086688284732) (lf 15772246187) (lf 15772246187)) (node (lf 3277145) (lf 7305757420083579682852) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122313) (lf 963859940656201752) (lf 9003056040948131495986) (lf 1122313)) (node (lf 102816082649227) (lf 9298023787849274884120) (lf 102816082649227) (lf 102816082649227)) (node (lf 565269) (lf 9150666047623862812768) (lf 565269) (lf 565269)) (node (lf 1153058410315284712) (lf 6936714436824497684488) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10035172900632860393480) (lf 1135009371618508858) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134153036398740) (lf 927827290380402716) (lf 134153036398740) (lf 134153036398740)) (node (lf 68725987057693) (lf 860278798225293332) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 8560090967907697573900) (lf 8658067569) (lf 8658067569))) (node (node (lf 87971199107220) (lf 1135026965952036954) (lf 87971199107220) (lf 87971199107220)) (node (lf 516151) (lf 8855301946572114755638) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 990883183862710310) (lf 16443547813) (lf 16443547813)) (node (lf 3277107) (lf 1098959680723943444) (lf 3277107) (lf 3277107))) (node (node (lf 1826971) (lf 1080943082922934288) (lf 1826971) (lf 1826971)) (node (lf 129206509461643) (lf 9150593972437638709312) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194319) (lf 990899682979577924) (lf 16175194319) (lf 16175194319)) (node (lf 3342691) (lf 8560280132286187012132) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 8560172046994641551398) (lf 1335431)) (node (lf 12953329817) (lf 6420169582758764707864) (lf 12953329817) (lf 12953329817)) (node (lf 13893198023) (lf 1008926176720978010) (lf 13893198023) (lf 13893198023)) (node (lf 7718199347) (lf 1099000917913403462) (lf 7718199347) (lf 7718199347))) (node (node (lf 5033517067) (lf 963877533110681628) (lf 1098999263142838328) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 8265105198911463276568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 991319) (lf 909801897895477256) (lf 991319) (lf 991319)) (node (lf 9298289549712696230074) (lf 7748515291257270468616) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 113263121031246) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 9298275991627431346204) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 945837291984273428) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 8117450174931155845132) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 9150269686876188377104) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 9150449853951027707962) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 1098971775352168490) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506497) (lf 6272640672762163413028) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 878307490117713936) (lf 9002857878166480322602) (lf 2483200005)) (node (lf 1315106069256880132) (lf 7600842268271616311320) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131956429406408) (lf 1117010363385823308) (lf 131956429406408) (lf 131956429406408)) (node (lf 16712114419) (lf 1099000918718709842) (lf 16712114419) (lf 16712114419))) (node (node (lf 81000833945388945089052676) (lf 107214061273134) (lf 9003056046445689634876) (lf 81000833945388945089052676)) (node (lf 16174817425) (lf 8855220867485170778140) (lf 16174817425) (lf 16174817425)) (node (lf 121510733439179) (lf 860278797688422412) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 738667308461096972) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86321931657349) (lf 123156241842252) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227824150620029098) (lf 927851486078681134) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 846766896274964516) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 6936714443421567451156) (lf 3490065) (lf 3490065))) (node (node (lf 103914654638221) (lf 8855220860888101011472) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023060679) (lf 9150593969139103825978) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712081641) (lf 115461539381304) (lf 16712081641) (lf 16712081641)) (node (lf 3244363) (lf 7748434241857140441124) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 1135014318145765392) (lf 7453376416366379712562) (lf 4764803079)) (node (lf 11208532105) (lf 8264979098121896673304) (lf 11208532105) (lf 11208532105)) (node (lf 958547) (lf 9150593980134220103758) (lf 958547) (lf 958547)) (node (lf 16577781975) (lf 8559919828922833928200) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 1116999922186387510) (lf 9003056064037875679324) (lf 9731956875)) (node (lf 16443220147) (lf 8265006121918684200988) (lf 16443220147) (lf 16443220147)) (node (lf 53332555816989) (lf 1004418175020449804) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 8560036924712169029644) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 1135020368882270286) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 9150666020136072118318) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258181) (lf 1098983323445657636) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 9002776801278559600660) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 109960827076624) (lf 221199) (lf 221199)) (node (lf 128106595131529) (lf 1008911876090331200) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389533773) (lf 1044938474623066172) (lf 8389533773) (lf 8389533773)) (node (lf 3490139) (lf 8560136017098110894116) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188963496369373188) (lf 1008913529116033048) (lf 990895278289027128) (lf 1188963496369373188)) (node (lf 837765199679471754) (lf 981894680130830360) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7852498965) (lf 860264503768612872) (lf 7852498965) (lf 7852498965)) (node (lf 140754200477928) (lf 765686707202113544) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1224996691971784712) (lf 107215269232704) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339772698647) (lf 1080949679992700956) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718491165) (lf 1004400583371014164) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034785) (lf 891789696731381772) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269787) (lf 1135030262339436640) (lf 1269787) (lf 1269787)) (node (lf 1564855) (lf 1008916279908368438) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 1099000915765919782) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 7748479269057321205780) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627507527822) (lf 8043708236831480463376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173196812426) (lf 9298276011418640646208) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 1044942872669577284) (lf 16040911055) (lf 16040911055)) (node (lf 3342697) (lf 6936741474914936373286) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p31844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c40e851c18246115a8dfc2d9005a09dc0c98342a37b147c29084508b2316542c886f0859708cc16551bb842a05ca8dcc34f06aa2e7a8dbc39f024611528dac6930681452e385914aa3671c3c1c751b1873e11528d7c58100be169c8d6c07f23571ff4399c7e30e6544ee1bd821f06d60e3a3b3c60d22761d9a8d4c0d505410d0e1be8342a34f0df43498342a34b175c0588284a347141c22351a18abe169a8cfc6010bfa155a8cec3e3084a0f328cdc9df016e2b9a8ccca15016e2c5a8cbc4a7094a309a8caca31016e267a795c16d02d23aaa78fcf2b232a101478f519588123cae795840f1e35464e73f81691eb1464636f86d50cfd463e37b86a8a31b055c24b518b86fa188c313833e8f571f8c3d5461383ce07c40bd460f8c26183c378469f8a86151434f518986f61c6c113838ea30f1c3c35f51858bde0de406a829e870f1be41b9821306ae0e1a8c1c5150e0614a28c0d1630e121bc28bfc39b0a4614841e6517d82da05a47b6477390361dca8bdc5e10bc631320bec5670ac63faa0bcc17903d205f222cc12d08b10c161bb8304a2f31cbc3d3515386e6454a8bbc037074945d61cd806d01da0f328b9c0a707f545c60c6818907f545be3cb916d90521d9a0d1c5150a52068c8b5c7e70e8b208c3a25169843e459e0ab817aa2cb1c0c28a85ed083a183489d87c4a2c71a3c3468556819f173c30240cb8196004c0675161814e0ff28afc1df01f9457634885050d7d456e0c184bca2b3029c1ff51578a2a084c8a9852922ab1e7c3f5c7ed0fd5454e1098388a2a3012c392802ca29f055410f817aa29b0df434d914b8be61bc21d5c51f06fa1a7437841d780a60eaa0eac1d503ce075a8a4c561047d451e2c280610771451610e817aa28701f48a0c7570e5f2074397513f808a04240635135821e0322898c22d0eaa08fa340c6930de119f634086d70cf944ae078807ca24744e43d2511f808a410e08380c89fdb08540bb4faf866a07fa400c81310013d163318161062d1eee3dd881b0f493d0e3dd881b0ea93b7e0b8816f03fd1ec62a8853d075d1ebe3318161092d1d0e3ac88030e851e2e33986750de11dde02783aa8ec30294062475f873a175c05883fc800f3dac1748f76800b001c002878a8e4b047c08e81fe8e43160c3bb85a700f33b7c3af400981aa035c07880790ec2448c8218faf0ab600d4019802f0192029c7a28fed1e86160489887af0f621c8439287f90f7a16942f180089fdb0e6488f4faf8ec2448c8218035005e033c06481c7038a0294053802f223a0ea41e78fed1f5d3fbe291860308553ebe7d7912b00113fb63de87250f6244c47f684711fdd44ae7d784091fba3f661478fb29f5f3ebc1478fd887530e641d451238ec200d4019802f224644ac8908f48a257448c3b08035005e0e6406780c9038a02943618571075d1b0e7ef828f1f691b0636086d50d85448e3b09043806e00d40198f41005e033c06481c5014a41067ea828f1f551d86821912b0ec10026004800322451d8689a87608f1718741654761806e00cc01780c9014a029c7c290410ec21e2a89ec15502e51d862ad80090006160c3bb875f0ec21c8439287f90f7a16942f183eca26b00dc17382ed04ba00bc064913d014a44d4800828f202144f601780cf0192071405290ab051e411289ac55b0b061ddc3af87210ff2169c3359079051e40ba821d12b2085446e3b287b78fc61eda821c033006e410c1358f8aa08700dc01780cf01920714052826b215215ce147904280f3035c01b8035006200bc03c8ec3073215cc88d8ece8ae715cc2ad8035006200dc89a8ec280f3035403c513b905220123bac81b0f7501e603c8774a2731c843d74777800e00042c182488eeb00bc3ba91290eed44563d78edf90361fe23bbc0370062445476f47758eea1dda89bd1270f7944d601791350e4219a489b5135806a00c401b8ec3073200bc3d79131226944de3fc83990b4e160489ac3a9079e3b12899c15703fd1e2e12e8f508e571cac3c550418b961724820513180120004897c581076d44b612e8ed4a25700bc894c57922491fee39287fa9dbf097476b477780623b7a393c7270eed3b7e12e826b1dbd449e39287b0a24717241f65115806e00c40198eaf1dfa448c17691150cd63c8a3e8c7bf10261f4288cc39907591dd60188033000e0014000911904d63ad41768f071e6e0bec30e824705961d8440e8774a24b0e641d7511f879e0ea22b9c037006a00c401785731d86447c76651239d5e0b8477951218ae2447e1cc83db075544761cc911b8aea0eba88cc26b1dee0b8475a45738ae63b0c2b88ecca22b001c00082fb064a4454123511790361d7a88ac75f10361e0a889c5830b4d15ce2b985791e414446080910f8fd21cf6405873ca21b056c0af802ca21705740ac802ca213054c0a8802ca20f035407f510586e60e1a07bc0b701ed440e11b82ad04fd2a8e25584a9093a2a8a880c45b08de422287fc1e903e2074a87ed0fd2116101c84950fd8816104484350fb9526312c2528c3ea1f308540aa817aa1ef06240c683fea1eb10342099086a1e7104c85150f188f6118c84d50ef8826103c78950ed8cde05b454950eb80d601bc0ff50e982aa05e2873c04f075d439622e846f1f2d438e87090e3006200d475250e3a1c2398c01d8e4ca1c300cc01c803f1c9d) (ReplayFast.packedGroup 6 0x11c8a5802ca4ff01241d4527d8b260f2a93dc745034d49e60c6850303a549de8ee841aa4eb44140d392738e921e7a938c0d701f949be0c38189005949b631291b6a4d71cf43a752698fba1f1a933c71b0a5d469e0c591a6a4c70ec420e474181aa1f343a0877124c5499606a87e50fd245b439e9263a30a0a4407e52618dae1b7c35f525f8df60d5c921525d8e1a1a4c35f525b8f8a106a92cc65b0de1495e1f392558be2106a315c62b0de1494e2f8829ea4a3169c3fd8756a49f1a6c1a1524d8d22140435f524b83020d2c0d3521786b2485a8eed1dd01f9492606a80fca48f13dc37c8528a48b06043438330a26714848995243841e02ec4125241827e04e4016523f84ea0cc28aac21322a948f605b9234a477013c1d45239847e48de3ae87aca46b035413a80fd230a48ce8b68738a4631a2c1f384bca45f442c18c522d81ba1072897d12f01f948ae27b916aa4531a7426a516b840e02dc8c1916b0fd2077c39e80fca40317b4900522781aa2092912c04b018d2096882920501f91d2e3a58824a44706143458330a443069c90fc74701f948760f581f902e9486e0aa8318a2bf457c0d35219a40a441290bc6fb220948560c684d2a42717b420d52118b2e0f2a8b5c20722d5483e8b6829ea41b065c34e84d2a41704d40d25209840a481e3829104a40b1cfc3cf52038e0e44128b5d18322d6069a8aac707220a4554294520181ae106a8ffc8090c1947f60c081a6a3f71a4426951f98d8a44128fbc7a1101d47d60c18685089212ea8eec7c50e71475e2f882a0a37f03fc8d4d12f0c1945de0d3915b82021d1e39e8746902320443fb515783f205ea888c21101764444294514b80c601940ff5149a222460a3fac1e50fe944be3a0880e953f0ef424c482f8d0a1fb2416c0d701fd20ae11d91be905315a489841a3840e068a413d1e523ad208e1b9915681ef080c07b48218a2e477240ec381153d206e347914a90270de48d4480b872245da3f6c51722b51f8e1c9912e8fbf08b48a442c784660b1a1c4c37307110a7e1bc829e87e30e541f847a3841e441a294c5150a510ece1c983b287730e4c1dc430786ee0c1a125c22f049509261178248848f08bc12342a186f20a8214ec37905390fb61ca83ec86130ddc184423f845a08fa166c23305990b2611982c8870b0dcc1c243a587220e921dac39307690ede1c983b687770e4c1dd444b872e112a25ec5170979106e28d841a8e9b1e8c3a647a18f461e823b8c7a30ee11d063d1874083cb1fb40f247498fda1d223e5c7ed0f951e563f687de8e7f1fb439f475d8f2a1d7239bc7950e6d1cd63ca87348ef71e543bd400f8fc6003a3ecc7e30fb1202640588088f93202c3e4476d90161db2408c82310411f7641187dc8f1f208c3c747f390521fca394c8290e511f1641487c48f1b20a43c6477d90521df2401c80310211f5e40187d68f0f200c3c347bf90261efa3c2c81d0f091fc640d87f08e3f206c38f46d3905e1b4a3fbc82b0da51fd641686d28fe7209c36945378fe614da3f8c7f10a6d1d4e3fb85368ea31fd429b41e58ea207923a7c74f03c91d363a981e48e531d340f2400f8e52003a391c723001d1c7e38f800ea3e7014c892432f86ea0cba198c375066112ee28b84ba8833146c20c441d8a3610721f5c39507d50fbe1ca83ee87d30e541f450e588ee43928edc37d23b50eb61cc83aca3670dec8d951c58a3a4712873c39921cd0ebe1cc83aea31b14848c651cd847247328dac37d236947061cf91c0a30708448c151538e0e454a8b8c39d22e145ce1ce917288b318c422c5159873a45628b0c39d22c1451e1c991468f63013c3d841d78732075a3bbc3990eed0ac61c082b08857148c215427f847209fa141c23905050a0611c8280899b147c26643a787320e9a200c39d08010fee1ce83fa87f30e741fc431586fe0c5218cc37f06310c6e1bf831a88a30e7c228434586fa0d1219fc37d067d0cf61be833c84b708dc12d428584720a12881c0a92205114e1cf845287970e6c1e5449b8a42126a24cc5210931125e290849686270dfc189431786fe0c5a16cc23b05b10a1e11c8286879b0e6c1e643c987360f221e2c39b07890f1e1cd83c687fb0e741fe43ff873a0ffa22bc39f08ad124e2908492892b148424a438f86f60e3a297c51d0a5d135628f84d489a3147c26844cf8a3e133a269c51f09a543de1ce90f6a3d70e6c8f551bd873e46f28d2c23923491ebe29087ae9e8b0dfc7a25121809e44828f1c0532239408676982911ff9205e8f18f5708ee40823bfc8170efd3ffe7ff82911da947c62ca858d0cf147be110817aa3db019c03983e2a3d701cc2cb83cca3d308ec349868d05b103a607480e50059479e1bf865902aa0c5a8f2c45f08f211d47c34455873e11528f1c47908ea3d428f0c46d2195477e10387ef034a1d2e3d1874aa3bb061434584490975476e349833e953f09e419f43ad80920eb22fac4ad0952127c54f45f38bea17cc2ab51d986fe05541894815902e2052797c40508263cba8ebcf8d08c243328eacf9b21a211ac86e51d38dae1b7c35c44558c6211528dcd1b915c60d2456a51d1844205da22ac12d08a9473e53a834914c547361ce85d70aad472e0258760a3931474110870d0a5d0d061be8340a38f079c0f88172a38b088429743af80aa0eba8e1d1bb042a)) (q (ReplayFast.packedGroup 6 0x10141d287a50f5a1e9c89c87351b0149de01b858100be0e4c11993231a6a172c6ce87fd0ea2169c30c861f1aa249dc1d287a50f5a44e439a83b9094e01fa93bc37f0702103c2098d55197612fc053845707fe00742a1825a9b3b00dc2c0805f0f6e1ccc1dc84a100fd182601b875b0f56202c20984050c111f8e2c0805f006a36743ef46098b02017c3aa875b0eae44e439987fb0fc601fc03e85a50412035c3049276a6470df41c085d701620a1a6cec7550eb61d5c89c87331b031fec1dc807f094e169a017ca4926420df41bf8381005e14e42ac853b0a7a15e42b8857504b6006c00e8067050e4cb46c08d5f051a36726c0c37d06fe0b641c08287264634e41468d80a64707ec37582330c3a12648d893312646117c70653238cd20df41c082870b024c8c2d38d35265e1fe2998c45f1c6d4cbe2c08393264d4cb6644932b851a323a993c5cb0fe14c8e2c085a70ffe4b163ae9251806a1f7a017ca49005e1bac99081fb09320dfc1c0912500220054029804904b6320c2a291b108c2328a1d7d32b187a4b14545402f805e29241d7925099f72a4c437d32717110ebe8f983af074e0f6c9908cfb10de33dc9918169265a33dc2308e0ca65b33dc02f848500fe38dc6a8872f0eae1f7a991cd1d090a344a437c86f19f700d40198cf090df4c841d383db00ee4c8c9968485090621bc6948cf10ac233ec0b68d0299f7127c8d7486f80be0e4c1be838102d2296451e886f00fe1cbc3ab8cfb1b5a04543918275013209fc6cc4cfb99f61f7c6af8d510c4a46c400a9124a65b1b743758d1302d2127c33f8a92a657120c87d84a3094e2a3a994c54307f94c9e18e832117c54946524837f070249442c6932584b60044892525180ee4944991c1fb03da47cc0ba5251805e1bac524932103f61264545816902da1b74375867f1a0630fc8f18dc8805f00bc5244da98ac249443ef4d93a28201fa67dc55d0cd246ba4c7c98f063e2642017d32103f60df41bf86eb07020ebc89280110026005401780530092013c12d85430a8a15f41438499236233ec65a846119b533ee37581fb09324c8c67d83931b26026c6d4828b1911364e8d884611b254c8e6c7828b1a9133ee678828b19f536a602f837d06fe0b646d48d351a7208c408a871f02d21cb403f4da980be0df41bf82d9045a4c8c89c871f0772045c08a8483236236a2991c72d017601f2990c37f07024c7e2cb807304b537266e4866f0cda39226e4cdc90cd2373298ec5430036096a98dc0972633006c0635273a4e6069298bc16d00fd4c562b891f2a2b3107c3af43b38b020eca6bdc4bf22b1358e03483ca9a67027c2e683ee949329246998d7b051a358a989c1cb06e14c462ba930f87ba0eb2986c1cb06fa0dec97bc6b706e135f62ba90e694732c8c1908a389af72924699930b25ed35ae1ed83a69ad318943254d678ae20e9a67bc37d06fe32fe096863105b12dde5fd832116ed32361c0837b173f18541604a4984d632fc9858d631ad20df436e837f0dd60dec6bd8a4919ee0bb417082e71afa19e46b38d6b0cd646e41968b6b02822e7c18e91ce949332fc9858d631ad207ec1be81ed06fe0dec098930d261e0b8c1748d671ad60cb41348c8d02e6059c524831f06ae473c3228a64a61f04c46bd8cbf2616358c6b481fb06fa1b740f686eb070235f433c866b04d232340b98167148a09d4531530d84d204c465f930b1ac635a40fd837d03da0e041bd8c8d02e6059c52b827514714c2e1be8381261132fe65f82e719ee0ba423c8d7c997f32fc14c8d6aa613029413f53078b02017c1dc53058aea0eb2981c58123414c061c0837b05814bfe2c583caa5fb09bc33f52fb8dba1bac33f52f98dba1bac33d52f7852e32fa1efc3df0ae20eb297ac62523814bce1ba86870fe54bc63be8796a5df1c14412c20f10494bb63d086d29ebb010c01f8f5ca5d7084c10889d68c5718bc31552e98172080c0d3528f8b364a3c1f1525581ba4952973c15702e94b9601a856b25c701fc8a0823ea5c31c4c33d40df81be038401652df8e264b6296ed20507114b6e37c84dd0a514b6610d852ea5af0844938524586b609d492252d5a21600b41688316a2a3029411c9150a5a7193c1908670a51b081c94643078c9e0c1a968d17b18f2179c62451979502465c60b52cf89522a12966c16109354b2e26e8a32a5934b2460d84af14f94b2625184a515094b1e0c381cca18b3c7c206841321894b1625790fa825704ac09381fea587178c55a52c187ba49fa95fc18b06c6073295ec37d031607fa95dc18b06854ae610c91b2a56f0934158520384261e5c90152b58692488e13a9222a56706ec39252af86624abc88252b1842609d41a4868b030a480c19892af8f1e1e62943d287074945be8b7829ea34f0d9c8d352ad8426480a955c18b23694aa6345928aa51b060434584df06624a340d3515f84061cfc3a4915ea54f035c1019247a48e443e88780fca4d749ac07e52a5808a03128add15b03414a8e02e824aa543081c923529f808e025a94ec15906251f263e487e8a537058424c529982ae12625a9c0d701aa2d4a94bc39f073a133a945c275230a4a2c198529583160742949c74d0f994a460a786510fe94a3e03b80fea51b1d243c9528b8f1e1da2944c74b0d5112ee0c184baa50f169c942c7fb0f4d4a0e37286bea503) (ReplayFast.packedGroup 6 0x138461e4c3b9c86148428f84ed09b230ea6cdd3671b354da637186db0392478c35d5367a6ce38049af851f0a3a0504285536783fa07bc960817aa6bf4d7c696516f81ba17c48b75365838e032a9b1c51f0a4645cc2098ce8a6c3117471d535f890211ac725935da6aa38ea9adc7050bda083c9acd1ff0711366e2918521152e147c54e8a8b26b20f9c6748e2d05221d7c6cd51ffa3fe1e729acc5230a422a5c28f8a9d22e62a2c1f38e2ca6af148428f8cd4a6ab18948de5353839a142a66ac12308a511661cf8458998333548f58cc0a6a301a41e3534f8e1a141c96c534d8d3a065c1a1521180e64842965c365236928ae51592cb14594d2e388867e8d031c2c3405349a50a16929a3c55f1c194d161958284a687018412453418b160f2299fc33323494cf634884cca677175c1ff53398a12063428953378a12144c99ac18d09a94cce2c1805d04910fb604e85c907d94cc62c0805f076d4cbe34986baa657160c95153138b02169a1f6c40d07d94c3620983a4a5ef1b7c36b92cd8c921aea93ac663259938f629d8539083e0f246fbc01b07f9357e01d80351cad355614a82eb199535463128d4d897e4702684c7070a5133de2b68043047d32d667b8cb51a11348e2b5861d047e0b2c3b987549a133334686837d06f611e470184731a1237da65accf71a4611dc65a4729a42e1ca43cb4d2388de11dc691930d08ea34ba69cc20524e934d608780ca9a3b081438292749a13072c97b4cf799ee374423b8d0899ef0a545b34cf185f60c9264ec16900fd20663d08818977b2ef45e084df15ad3236380838896cf01ec6a18d3b1976323469c802f05f62d9c23a8d5e96cf2d9c22e8d5096db14ec2a5864a96cf1b9436e81f50246189422b8b671aaa134c9918d3516da0bac35f4b6d86fa0dfc1758d3d0d4e0cb45b64b678c4a048c22b81c7097e353417584051a7a0df41bf837b15922dc41a58b66991b33c4240847d1abe355464686b705dd32361be837b26260bba03dc37d06fe01ec6468cbb193a357c31382d919b700540119134993b01ec67b8c8d1aa211a46a14c9187aa1712646cc8d05c233dc648846d1be1324624084691a39323617182e100f633dc6468d2f08d638f2646cd4305c6380a03dc56719ee3244646807b193a336c2358cb4993b11dc64e53218036032298dc19b0195410e022931a9b7f005401180c6993b33dc68e8c9d06fa0dfc31382d91947008c00a80c8993b11a4697407b992201ec0878cb480f700bc6df80f1191a010c64e8cf7047e1d6c399807b208611ac0838ca2a08700bc02180f1047e1d6c399807b19ca09bc63f4dbf821e331a646cc91193a37f46668d0d191a03c401f802f1b6a08fc3ad873300f6041c64a407b80ba059c03d4c919052152c16e8dbf199a37448218c909b7f0b9467b8dbea63b0c7c1918a34a0870df41c08d8e9b7f11d422e8e3c9b3318542e24d1380ba01fa64ecc9d0086366417287df0eae1fec01785830b36344a6cccc9d047a33dc1be837f1b32347465a84691a5e189c16c8015004636fc8218c829b7f00bc2cd824500ee09c26cccc9d090233dc6cc846b19b536660178cf708d6366400a80231b7e410c651805d0bb548de00a8023021e031a64ecccd246e1f7c01f8d0d26160b7464e5237999a0e041bd87570ff648dc64a93210c0e4c72990c02f0b06169298ec107058148de03b9236a473043c98052378b3608f471bc02f048a09c2236c46d1a19386e03e91ab0b49383633785a69bcb379401b80311999379664a803d18fd37262c085a49b5b18948d84da782da4b92524c23f246e0e92017ca4904ca00ba6cecb6f06422f52143c54b050d36661be837f19ee0b643138e3c8137026c04e8d89264637aa017ca4904ba00ba6c0c0370f5a1e9c39a87fb00fe0c848d04d4986fa0dfc1c0806785024c7413f402f805e019c6a485610abe350a6a4cdfd0ada356a033c02f00ce2922689cdc9234132766c482891ba132461448d8890530df41bf87e382420b6231bc4bf08a1182602f807e8bb700fc0b392e280cf019c99085db1bca37f46a1858104c6325401a823f0eae1fec2d3866b1b69176e03393210c1232746a48c9d0c3a176c1318c890b0208cc1c88d811a9a4c8c69a85cb1b3a1d42304c0670c1236b467b84691c6d182699086091b4e33dc2348e0c8c13324467b85db08d235422edc043045a16041c8823f10521d6c3ab87ab0ff60e9498185a50c6e176c3f84067a6420df41bf87e31b323244689801d00ce0b643138e031c3632c46af80370c1208fa689cc911a2648e2704c05f02ce01fa689c37d06fe0e0412d854505b2048467b93211c1238342358d129c130df41bf838104b6151416c81210a8633dc7048d5108d633c2704c0430fbe18247044c91a64236846d38d3900861f7c3048263192148e67018d431b420a5416f8dd09b33356c7248dad05be0a546ee47e38fc637f464ecd5b04c632ac0218c9d1c52101491c880a9b1f02941434c9da6460a346cc47e38fc6363c997932b04c63272995d32304c64caa997c3e50dca0df4377837f070238242a185d904b6006c13f4e0986fa0e04146828104c6323a6c7c7e304c632223f1d3210fc637946a4cd490086363c7048405074a4cb63d692778eba1f7a6c7d32126460a346c747e38fc6350c6c092771a99360601b858100be))) (q (q (ReplayFast.packedGroup 6 0x4d546fa4cc1838a472a65cc0a5190f0a8c13f4c758f6e1d6a630c0331c112fce02a9128977b1fc48984b8f838a489222cc3d708b11d4e01f823e84671dcc11987f1059a171c9a247518b02160c5c78d7f26aa1d443a9845d26a52e3e2c085830b36117c23c88010ea51d462c085830b364d543a98461017e35f43a84a5d838e142a400d35704bd1d4e29085231aea47ac70847518a42148c66045cba22e1cb2124c05d0b4e01e412445a1814a0a0a22cc5210a464d42200c7350f710e5e01a805d25c5097e05f8cb904be074c67a822d0b960e5c69884591456345c2b083950a6e1fec05f8cb9021e28ac0e98cf50ac2345c28e8523088a19a430385a0872f074c67a80bf197228ac20083970ac2147c29180430fbe1d6c3d583a5080a45cc68d44018ac214ec2ba84011a22346c02184051491100628f8523014e10022e5c5c90b96346c9b78cfc872f439c688425f995e346a0e9ca5d145620040e98d7d1a22157c9aa8d211a2e147c29191731a361724202839705c633fc68382330c3e046c3a987510ef61eac165880b05f6321c12f8cf88d4b043c22244598a42147c30d861d1a42116467f41d39456297440081d30db61ba433c8d311a0e19ac28e851f0a4645cc68d86a50396142a352cd310dc61b6c28f85231a161aec3528c6118ea0f9c6294a5d83a620040e3936a900302fc65c82ed19de4d5c22f8cde8d4708448a442318462156c99341d38dc61b6c5de8a5d177a074c17682e70d46391c3538de28d471a8c35282e71bb5074e5de80bf14561b6c37482ed0cf2074c7238dc70cd609746e381fd0dd20c646bc8b9505f638620e9c2e70db61ba41768679145614740e98b8f26ae2fcc40084d918f52fce25a8465195e38c25c7c1ef0db60e3c176851f18ea2fcc9ab8801171e11946e74b8f83fa1ba428f831f171e097418c41d38a3a07bc0fb851f19de33240e9866b18f631d426f8b1e977b349c5de8d310d461b8c36d86b91a6e13646988a2b0db61ba428f8d070cf219ac63a4d379a6228ac36d851d0dd2341c33c866b18f52ef605f8cb9009a349c37186db0a3a07bc0fb851f05c60ba467f834103a2342c35f86a7177a0cb467e80a504fe326615a8760817f326405f936f052233f264cc297017e4dbc64c82911a6d3266515855b017e4dbc28f852326ce4d5c6a08d951b1a4d4c6fa82310b960e5c29b912707f60fe400d854322fe37a424283b9228e017c6b7825f1931365605f935726de0a4422e8d949a834d5c6e1861b0c3e0bb46a04dc3a6de0a446ca4db1a50a46826a0c2e11b6134b60e4851d0a3e4db205fc299052e02fc696851d0a3e372c9b88d40900338fc3358dc28e6f0bec6b745e98222110215fc407074902fe6968d1b057e344401e8a2b0abe101c1d287a910021eb439b809d0a3a147c291850b0a12066c35080bf0b9246f42f442bf89ae30ec20681fd03de0afc1ee81751c9530ee28e851f1c7630ea725ca2b0db6147429086e91a6219dc33490fa857f1474291843f0882301c15f8bc905324552546c57900aa2a32696cd2d1c964a4c6934d178a42148c2c1858119f247ac68b529388e234c2725cd2d1c964d5c22d84711c7d106e949841aa6a7148429185830b0235bc8f58de89c3f4d5c6fa4d7f8a42148c6bf91eb1c3d392e6968e4aa37b03c430384449c974d5c71a845f1c8d38661708daa9a5b34b48f18e1905da0a5c6ac4e1988de3862721c51d0a3e13942788c429c330bb414b8d469c030a8c12d4d2d9a4e4d5422d8d20995f147c2919172987735f428e81ef03ee147c8f19352945730ec70c8e011456478c6964a2b987638647008575195e28aa71dc6b70a11386661d935526c10ede0308585076d32be9878169195d378622082bd087d30ee7258c3b08f234b261dce4b26ae117c71d4a2b9456380461d8e431bc2118c71d4de19876390c5158e0126ae11f46964ce98a760a1261dca2b1c02147428f850b187633a40e3935e9877147c28e850b1456380414c8de103924d7a515c51d0a3e30ec284850b26d228aa61dd1bd1c764d7472584651c8528ae8de8e3b145630ec0fe81ef02ea12149b98e18a37b4d5c51581fd0a4207bc28f8453237a005429e911907ba05d29aed35d0aea28ac61d81fd03de121470c937302ea014c54653738a42148c03483d3078d372e28e851f26e2372c37186db05da1aea9b8c1c90a154dbe28f85230162175c200536d8d6e14329b5c51d0a3e142a6e5c51d0a3e1422546c3cf223128ae5158c3b0dc61b6c28e851f0a1614246e58a8d089238ec8de86251c5b0dbc35d4dcb8a3a147c284850b0dc61b6c6e58e0126ce38b42068ce9039635f435d53678a3e148c1fd83f926c7004c29d91249b974d8c2028e2c9557107436385289553148428f845894bb0bb435c4a2b9c861b8c36d86e90a3e28ac33c8a5d0d7a0dbc5558dcb1552137c5184dcb9b9628ac3368e4a9557147428f8a2d09ca2a9a537c31706320b4c12a855694bb390c28e93671c86147428f936c9457390c28e851f14ba29bc515936b154e13dc555536b89be13ac5584a6f8c8246f422d8e3a94bb390c37186db03de07dc9b78de1071e074417283410d7e147c9b58a6f14ba0d34555536f8a3a147c1b7936b26db2a9c2778aaaa6d714749b3c4d909c62ac26cdc0dd24a530ee28e85210a3e366c7218c3b18c6) (ReplayFast.packedGroup 6 0x510ca2493f123724ab49038c76a893298c5c883552559510e1c283890e0a510aa23c4af14f1511627d8c48a8870d5458d4cff87360e641f14acba82e082c1028a2c94c72b2c18e8a30835733fc0d5813514c52e4667e8b90a8832c5c67f8bbe9227244c4414b95956e0c745ca54298dce50a2a1fc4f30a5150f60f881f901664422a1dc5cf08420fe2862c4ff13e93c7e78f8415218950e6030824aa41713f4905543783d214baa1ac503242941ee83c840520f55086380942096a3035c06a8b50a8674ee48cb5431841608044d240f98e8e03e2a17c12d08ad50b628086b8a8330554a0c53ef828246ea4e4c2cf27de0d021ddc061077527160228096931f27244c78323064227124e4c9db133e0c744e4542b878601d2a14c42525314fae25693eaa84f005c01280c6a84b07a418c474b8dc21b9c3a54a2194460c7c510542390d20c7c43254218dea2fe2489c913063a237a846cf0708264232a0fc5490a9e1812a0ec123028d2e4e37f870117e9294e529831f14e52dde5c98b76a837159c2ed541980de4fdaa0bc213040e083451152d59b9e4b52a0aca7d093e2a12a09d0b3232d4f462b793d0a823163c1e2540f844a14baa03c539280d4b261918c12a32f4b248cb53b9a7824ee2a06ca7104022b7aa05c7010e0a30aa8ced19d0b1e0f8a5a0c4a31681502637786e10dda1b643e493d1280f14ec30254058df631eaa01c55323612eee0c18181177550062b29340a7af151c9eb53f78dde1b8437686d927ed4ffe05180a103fd3ebe37786ed27c64ed47d753fd86e20bba9fdc5d105054fe605681fea7ef164412d53dda2124f7401653f585b60d129f9c2150282470c0e8808d010e061c0c4802d046a08ec17753f1859e4b2c9f7c1f1062d4fb6008801b01994fae2558c26a7d3012c06693e78046051a9f2c2390476241c9bd88e2a7c7174414053e18c82345a9efc06502c5234e0268760902b0d8c16b881490d321a419088d2a7bb04ec0b953db8a0e0dbc35f52318a8a152c30247f78a3648c434587f69c5b062c71652f3a5e61e5a9ecc1930505069627e81a4a7af15343024e2d8dc20d8c95d8e2d03994f560c58363059e0d029e9c23704760c52716c5d10b41207e37086d91c591aa6979868706a6207c35451f58a3247d434287f78fba1fda9e8c5870b8936562ff8d94a79f0b5c1a053cd8c7e4b829e5d299257246829e3c24d278d4f260258146a78f0b4c18a53c58db21b9c31f8678a787125c249815f07914f061cf839b09254efe11d839f0c62155a9dec5c30cfd4eee1698316a773443424c53b7840e26928fec49923fa124a9dac0a905054ece9189269a4d2495a3a5c4d503e2126a0d2c6a90e9606929d8c4f503514ebe09a81a8a75b141490a53ab86660a029d4c73f0f254e9e011801d01dd4e960b0831aa3bf477c29453a389562c5a9d0c05f260e100403e539fa6da4d0a9cec4ad18552e4e191831d1725371e10b8dc6a3fb056c22b472f817a13d48fe47238e5e1c8a8fec207069e47f29cdc5811b514e6602f935f1b912e065c08bd3063e30aa9cbc72502c543d687a8efd080a3c021ddc58507754e560b08318a727007404b53438b0a4d0a9c8c7dd0f314e3e0958456a71b0ccc17a41a9835207640d552cd8dc21b64966538b80020e929c4ca7917920c8c605538797a62e0418e8a82a70b17845f253838bc2178c6065381a6e64dfe55984ab18ed4df653a84ab17ed4dee0cb8344a2f345e40415379895e26729bbc05d26814dd62c1933300f216929b9c4ad09522ab2967c4ab259d4c660089318a6e31014405536d8eca1edc8a3534580264d129b4c6d90dce191c2dc86788d131a241f753618396032a9afd1ab00f94d7612683189fe3093490d4fe39fe23f9c2048fe29fe310142078ff0a68300dc9ae43d987b201a49a0535d80fa4d4e8bc880a902b062c1a04807902a201a9a8c7ab22913c3e78784051e153b1e7638fe3081a3b0a763c413080a3b1a9a4c0a501914d1600d8096a64f00dc02e93330b9601f2971c42122c14ae603483c8a5374d241d242af855e0a02949c187025d4a1e2af9286857f00f415f5227807a4c32557c20f244d17d62fa8aae9b1b08446c64d0789be341a340c37d0d014a162c19346a4af037492b5231830a48c293cc20f2491499e1ad922aa3eb13948fa517f8ada45fa6e7c15d1b9d492e1aa92089c8713ec7214d5f8086357a90fc3692571485e1029216a37b086c93c51a18442459a40ec69b103944ee387913aa2ff010c1d251498abe202a87dc4bf07fd42ce331929a8f93161c2c486f0883b14a43e4841c9c97008c00a810d0382031a71dc18d09a138c603883c69c3307c40f481ce9c13163c1e44de380da07fa6e7c2530631106606b84189b9712ac54340e1842e03840ff4dc78a46038c0ff4879846e0e6c2cb916290ef21dc43c855693170814107820b1315319e633840f080a42ca633d0a70812428a557caa3155e2a8c2508c669b87175c058850507fd36562fd85569b1b0354887918290471c1c4114d7f81ae17b420e4d75844e499a6a0c6270c9534de05784c707fd346e05282849a2f1b6437086b88cef1c2433b4d0b84320e3a664c46108f211dc6648e069a0f060c10381a699ff08149254cfd863e0c745574cf9840a02dc06b921f249533d630e82ca99df306c24e8c269993)) (q (ReplayFast.packedGroup 6 0x36062c1805d0f4a360488b92a2a92f18f43218d94a92b0dfc32c86f0a67702c499d548f80e6523aa49c36f0d81524600b8025019143ae875825aa91f165c1e4539f890a4e7aa46c62d0c521bc2a45c6230c421bc2a44c20306b602dc0d35487841e52161ab9104a90704f40a280e8a903083c1a49104a3af03748eb547f8caa194c2ab547d8e2a51e296ec20f25b946fe10780d70e0a17b48df547b8b7a4d2a96ed2dd01fd51e61b48d0aa8e716bca3954778d221a3436f86770c8647f41df9162a8eb0fd421554738b6e458aa38c7090d71020e24680710795020632b84988003020c0008080a5770d8c95d546f8ae24462a36c5930de151ae3e485c4a8d315e488c54678e2614baa32c2370561518e8d282b0a8c301b41e3545d841e4412a2cc27528891d0e96e80fc826f00fc11f8743026d515e3128450a8a315142e25219a4320402a27c687255d512602983a8a88f174c1fc45b584c605ca2d6c5b50b5a458a957c34904ea1c142f79447053e076c0ef92aea88f1da48b6878f0f2e0cc40ec9206a88b366c92a87cb0edd50c638186f917f90afe2af82bea44f15949135423838e508aa10c6ff28414f1e104943097271bf45c953bb8cba4eea9d6c65d278d48b62f8922c855f174415748158d2e20529cac69127594b8e3319394a557173c971519d86ce4aaa20dc51b08353eae67f919c99df3eac6774e09884a3822a0cc2971f4d3eae25494189dcf3b9c14b82911f553b9e773828d1d85510e4b2844912e13b96772943385320a3c14a8eba9dcb50cc760828d1dc950ce14b9432904f209c8f2847708ba3e62524c56d00862922a20c49d1541450e2b0805f228550ce14882991f5139467288291052e39c27fac45d1fe915a62b48ff8a85f0bdca2882f0a847012ca0e541f832e4b2aa0cc49f182d505e60b84a115012e461a58b90a81b511c6054e519ca20a347274a4f863e293a9edc05d27b5500e36c86e728914f6e2b39143806a450c11f53d7a21205ea751c45d08ea3a8a8bcc80b006e45e29e1c05f00ba3b629d1c631285d4dfe2b3823ea6e70bbc35b82f482fb15940be532d806e4cb48a451ff9cfe0a3473a51cfa05e0a347e44acb94f212b46054a638c9215ea40fcacf15b20d3c5cb480f9596203a2aac323151d06ae0888a63103e191415a93db057a1b9c8e781ab0aaa4f5a8e7c36f042e05048e3810f0399298e36c86e72892298a5b9c70523fe4822531c2bd056a1b8436c8a6327ae06ac04891cf056a0af453193d7035608740488b73021e10fca03850b26e64f8c8b3941f280e4f5c0bd817902a6050c8f9919d287a161c06753738dc21b641b294590d752dce15a82bd14c64f5c0d58091043a1b8436c843928122dcc35f86b905d20bac138941902e52dce10e941f27ae14045b993e3021e50ec0bd8179028650f2567c35506922b3a5b9c6e10db20d9435d861302f20b949654a638dc21b645b9809114c6473e35f86b91c5b0bac0bc4b91830234e2531c2b5086a298c9f18b7301220874071810f084210947168b91073e1b84285861309a938b605981950a152e9611a824100592e46370850b02f204ec0a18b910c2605ec26a940322112e46377913309861d2a531c5fb06ca298c96693fb004e513a5b9c43508624b3a2aac0190736155401384312865298e37086d906ca4d3428586be835704140d54a2186422dca0d5c1110355244e0c1818117491e465108a6283570af415a82b928ae06ac1a3836506de1e44175891327c62e4471684ed09e25172716ce2d0bc6312c57e8bb3151e2d2c1918135278538b6a228b14972345545188ad395a6312a518ca310bc64dfa518c5e326e51e461b78365068e0af415c87911227244ca0693a292272f7c2f18bf48f231b6437086b909ae0af415c86e717221e7c3a491550f2228c462580bd28811e469b985e315a506aea2b8913057a0ad415c86e10db21aec35f84d70356085c8ae8e2d08624df43c8937f282e455425591ce8f234dcc2548790a82f178c62547918bc6310c5d98c3516964ad413a876d8f221db46cd4e2d9c5a0b9495541aba8ae0ae40d5937da6fa50362569422901f505ca0641ab856a0af437086d90d764b3435f94570a16516426b82b90dce2b2c407944323721e7c5188749035602f462584ab1525203e15c945715960ad415e86e10db21aec96686bf0a16516426b85eb0e024dcc407860d0cde178c4118ad3895a2a3a407c80d101e1fac3d08529240e492c569545f9e2a0a5c7ef545d95fa516e2558a26a8b3190437786e10dda1b64373934d27e2065c965823927f617441718d95003618149fb87c904e1515e21c891297330d3c5cc54158dde1bb49f5c12b08a528861918a209227244c9674cfd84ea366a489c2bd056a1b643738225086a48c4a078501122633f48fe8c1ba82a12b42508c1aa7b71b8436c93daa78709d47ac4cfd8dce163c9e1941097232b2ca2187012209294667e8b9106462942489c6ef0dda4e3a434c86912253e5e7cb84691f114b3e96793eb150151563828388a84712a45384a4d863e0c8c5264869a8460c8c43453a3895629d2518d3a31461514e1aa8384a8a304840a3544f86ca4f64a27823b1b29513e1b282d727b12b4e1a48ad2a89b05a47b5544b8b0636a2a24c6450cf547de8fb920694df4f4c53753d9a3b64f648da54439596) (q (ReplayFast.packedGroup 6 0x13141ff4e85883e523a739c0b10bae0a0a723d48d08ad38f6055842307f538d61489028880310043044e278a76366270ac2971f71380e2a2853d0b8937ee2b78d989be31314a234deb898e06c42854dd19ba251246fd4dd19bd610346e88f6523e615e46f84dd19ba237ee6f58bf3052e3cea6e8c3dd07b638541d8840d082a478c0298dfb20ea3a14839845f20da048c892853d1ba137ee8f183db23e6156429e85791a9a380c1ee8e151bf6117c74392a3046538566f5840d1c2a0f3c7b191f30af20a5c7dd4e159c4e3854a248f629c4f51247b24e159c7a107c88c801100264ca41e44dfd883e0f226f5c40d082a2fcc6f580150046449429d8dfd052e3f0487d8fbc9bfb11846fe4e03852e3f0a6f8c2971f7937462ad91b1090637c46e88e149be3156c7014deb9be237ac5f9840d082a11e42308dfd2362120c7138dd11f7a41ac2b394c907b60f3c8348e039c06417a713cbf320ea3f04a64856707b60f3c8398e15a0c6380e95193069bfb2fcc6fdc2971f7d37c66f5840d082a152c29e9125074e004c23c8461079e37ec1ed83ff1be241cc25f906e9bf7419c312906a9be3152c1fe83ff082e37c431284bf20e937c62ad906125464cc26f5cbf325820a5c7394de58c4a374625f84569b5708146d594549b6b196490d4dab8f3e1cfc10780d7016e03f26d0c20f06aa02dc90c47678bde1d9c8c24d97869648226c4c715299935e605391349ad715c46b54d5984de05ea6aac54b08ad350e29092588c5718ac16c4d27817a34e2686c4910799076e5bb8ab28203011ca4e40fb81f6076c0804cf583e20d02671c697279d33363499186995f0a4481b4ca9852240fa64ac1f10399321e076948d271d2ef613f80a927f12dae322867c964f196433f4b23840648f2439c8ff11fa00b2438c87310e200b2590c26325c52aa608d9498953b16c42dc8556946b355465d48cfa72e07fa401c2991d7d15a62af85688ec7117423a8f308e4f178c2f38c7c8c7718ec61f84a1152518ee24f84ad1515168e2a1853b0b8911b611c9464865b16fc9a542c785a20c4a162d26f0399026e04a8178801f003c6a1809b199a4c2c1468d888137003c14b8d42801f00bc2368da104d609a46fe8c951b6a160c02e82fb04961d8c393800f058e0b2408a861d1a1a0bb4701400f801e4c2c6c4802f04d637f42c1846d1b4236d417d8269192a017412587630e4e0b141968dd105d233d4701400f805e09ac6fe858308da36846da82fb04d2325402e824b0eca28d41178ccd1bca026c46782c5001e0e546f5827526463622162c02f04d637f42c1846d1b4236d417d8269192a017412591170ff21d8c40182c5022a34341768e030cd6157431d85e10b45233e666809b04d23794017826b1bfa160c2368da11b6a0bec64a805d04961d94117837d0dba0dfc37588cf001e045468682ed1c0619e43358b6a946b00bc1bf838106f636d454e846d1b420bec59183491ba209a41738c951b6a07ec0f6837f070234340b98167146911b61be837f197e0b8c1708df108da380a54ecdb5005e07ec1be81ed06fe0e041bd8b21164e0bec18e8da1146e0b8413481728c37082c107899a8b8f1914a6043d1814e447a0e9c58305f6169c3fc91170ee6092c00682ca822f045c6ac861b03a6171c6fd83d108d6391c9aa8e348c37045c1358d5880ab0154a3445c7822e2fcc6ac43d1890211a4a728d268467121498341178466389c08b8dfb059b10145244233a6de0b320bac0a5223d045e119811726aa38d42ba81fd0a4207bc28f8caf009e389c88c930f23c60f3c6548d2702ea38540b483d1090a2a741f38a8a87a332a49aa8e35026207f429081ef0a4605a42428175152d045e08b82cd851a365a08bc11704670a5c67141179c8e538c08b8aa926de389c1ca861b0ad60294a7385c71b562ef43b98233059a15f41e8832b190e35e25dec03f0ad644c22e3c0a5007e4dbc71383950c3615ac1168333050a09fc2e38543054635e45de83d18a42148c3a88585145638541e883c4a9cf391ca7184811bf553969ab8e34a9c72aa4693829719c6538605281c51bb7043c9124aa9852a376a08bc117022a2aa230dc61d0c362aa66d58aa91c69537e0c6821b0a06074225dc4e50975537632b8492a9b70e0430086f0a9b30bac0bb4191832a0642a51c045294546ee0ab91baa9af0b8c1a054d59e8a4e8c3d754d3a972155c1f984d2a9a3146457c4e3b8c46189471d54cf832e1a741a054cd843e0e3a905c35924152a7e32b8a9ea51315042a9864aa41713f4944920aa99715bc32554c98aea0e9aa63d48b0c4a18840fd8496a98b11e46954191832200b2a61c47508e2117c6fc84bf1be55306384867aa97f07e424d54bd83e61352a5dc69109a948a60cb9228a9731a5434c8556a96f005c0148146a7cf004c9f3465b8b12196c2ab54b5857a032a001c51b0a2e000aa59c3b3193552c63ae87daa95f11e464245cd807a527c3dd83a4813f146c28b809f0b9a0fc2a56c01d028d52ae1e983a8a953029ca53c04b01910fae05380c880071ecc89c87bf0f4a0fac00183a4a93f146c28b949ea94b071c91254a3814e00b2a50c51b0a2e17241f443b38a3614641d9549f813a0faaa4ec1230059526e02f83b4a933187c16551458cde16aa042c08522890fbe2e483eea54744e43fc85e31b91) (ReplayFast.packedGroup 6 0xe7c20d888b093a128424f850912fa260443f92291b1223cc1a684da91170e74486877d03b221a4445939507320e7c24e896d0892227420688a3880a3c7244ec399073a0e7c83390c31e5211dc23a8f9105ca3d9a445c49d114d21a61cc839d073e222c9a794ef1132228c2248891085a21a444e488b87320e741cf888b11624e944bb894d12621124216895f10d30f9c434488b893e128444588df1132232e1108141192a4742456c399073e05048f2488b8942154429f8399073e222c456864b11060504413488b883612841ce839f119621842888d892452136c1a6888a91970e641ce839f274a232c4928971087a10cc224890510d13c6e1ab84da92e3232c477c5df1259232e9d28437085a232c477895b8bbe25c2477c3e70bbe2562465c399073a0e7c2ef944310d33ca420990c28efb232c24f88688837106c3be84070f0121a646581d9121a21a4254896290d30e641ce839f10d225a4a77893912c2248421c842d109e3c6c4a7486986b621a2465c90d119623bc434c399073e21a44ad90a520963de422f82e5215523be8c488ee9ecf0e641ce839f21ae101c8664f0d87320e7c3b1c7631e3a117c7914d398942220a4adc39f1a71232e0ec890d073e232c4ad87811a7321a422e8475209a3dfc17290b892b71274250897d10fe3624477c35509b5232e26b85510a7e15342a3896712c612ac43b8d8909b60d542a685470a7e154425588771b12136c3838869119625840c192589197081c1ce839f245223bc0c091de90d30e641cf846108ee42923cad0c3090a43023c0c39907360e7c852848521411df61cd839f1e1a121478844bda4e6517220dc39b073a0e7c856848521610766486839b073e49d49e084952932533436b81e910d234e4a4c839b073e12540fc839d27821b9c215895b03e21b7c26a89730c9a052443283050efa1e5c3c087cb0f2a135c20d89891292495c34283e7119612f448881d90df60e2269cc90d1a713d86256887e9a734f041cd839f24ea5264a6686d7092a07a443481f9073a1b9c21581f10dbe13542a8853f083633d432584ad10f6221443a863907ce425a67ad4cd095a237e0158021004e0064438482f87ce20ba432c39b073e5334a4c927510ca12b446f441b87360e7c24a81f9073a4f04373842b03e21b7c26a8149299a526493a802b0042009c00c885b10f62194441887506ee12a443f886d086e4d3c21c888110c221c441985ed03060f9c10180d70835216e1cd839f092a07e41ce93c10dce10ac0f886df09aa5334a4c802b003212b4255897312b625f4497934f0872051c456894910b604d405c83e71d61245e05b8d38921b0e7c486845d08ee245c17582df1ecd245e486847508ba0e641cf882705ba41c2486c399073e243441382dd07320e7c82c845f20b924361cc839f05d60b7c7b0846120b1242632c83148897146428b844a81f306a410180f890d30e3c4344905923e11041f393a51249240e39f927891ff0b3c18a83130dbe33d247dcd8122910cb632c832c91cb15949b848b98bde17b4447c8bf28ca24d241fd35300fd1fb636f86d50cf51f762c294388f8f1b7c35d44db907e00ac0108027003223ec218887309b6242447f891728d207c4a5d890d07360e7c24e890489b752ec481890d11fe245c48888b909b60f9c92b93b30f8e1f1447287dd0fca1fb444791a704e651123f6c7ed0d8a3ee2a5dd4f1107f24441608021003200ac0138873107e53d2a34c39d073e52ea41fd4e5121a20fc108891111720e741cf80bb24924e7c39c82750f8a239492b9468a9ef084407e48ff8bce23faa7ac903085e23eaa79c211221f443c29454f1887223eaa77c50129d153b639e87e90a51239e1ce839f11ce48a44924d078e8e341a78dc3e701723c6aa75c1e7071d24461598910a9d30e741cf933ca9cf13f427788a6a9cb10dc47d54e3859e0bc2488c2b71221241624a8904922323fc2f18910a74b140c9d24cff8b8633faa66c39b073e53060ab8494a51f4a3c306549d8442519aa4cc65727813c6e794845d1e3551963019464a8d348a4484546587360e74076842aa7f307c40f481d09fb33f6481d828d1fb93f6614a8fd8a79f09d49cf53a5831a4a5a9cfd2d72466366a9cbc10f004e0064064538f8e2e4b627f7c0ed1fdd4e3610a814103a14de615b8282a6df061c09e81d08c5b18b4228532fa71a0bda994c21525794c5e27e8afca547191c33e450f8a1e3c7a92cc20709be477a91ec5930cae358a90cc355136548264fc84a913e918ce36a8632a30f1c2433f51318c8e15ea87dc4ab18c941d63128456a0e71b9c36c867ea0df159c2b2855b1fd1190e31e86430aad41b6387932ea0d7422422f908ea0d33e342388f88a0c70a0c13f90618baa0d0282fc5930cae0f3282dc2ed0cf9415e7c5847921a541562548bdea07f2f7c2518bdaa06f350417743a580820e92801d37914253f0e2af858325353f067e886691fa53efe0b083cc9f7b055c7ddc657092d3ee610384df0a512aae06b8aaa83a718740e94f658cc64e926d8cdb122913d8e10f913c995f32bc7844e0d8b06383279dc16d0c1138d602e93169c2b165c7a2825a9ba33744209840d20ae38540588e349c2b37442098e152006103482b841520b638d42eb915921f64154739905905364e7a70acdd10826097470a4f318ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x117c865445b88e211bc22d90cc8efb139427e84f118e11d3e1038205040627623a6c23b04721a741a2472989aa133c3488512820300640fc80e701d605ec08081768e471c149ac46f789da208a2a3c5ef0a8d19463c287568aa31c5438882c08a9b1c4c9de4547848a0a82274c37303061ca226dc659063113361af8d0a887b00dc41f441b86c20b021cfc0bb25ad0e7687e8f048737060c27483551a4d0e6679790c9081a3c8a0ecc72300fd00ae88a9312804f1c64a3c402186c64a5200cc02100325334a4c881080430e6c1cf8019092a07a40ec93c10dae14bc3a6401983b200842a8949d0a9a00ac1cc898129ce00644bd843d073a1bdc0f38651252e25b200cc019005615340ec80210aa252741cc898129ce151c45384db109e24a401385bd087619f41758941018e106a1ccc54d03b200842a8949d0056229c4278399073e53a44b6844909ca432c23a864521b90e760ec80210aa252742a6843d0056229c427839d073e539c26d86f70ca225b494b84cd03e21fb4a6c878108ba42da328c54d03b200842a8949d0ca200ac453884f07360e7c22491f5090e43522a8c84f005600840ec802700320e741cf88530aa2088429791c9087210dc21686d5018e133442c849f129115462a6874f109d153624e884e8a8f07641cc839f0a7f43947c48461219500ae015802110d2076496f849d0efa24a2015c0210056050424e81d90aa214fc1cc839f093e209c4be91c90c9500ae01081d90fee258c49091c9086e2432010c1d90aa214fc2a685470fc2008443b896300564b7c425402b8042227c2a685470a7e154443b81d900560e6400c839f028e04d48728f890f2b116c7c3402183b200ac00c886710b6227443081470e2610b429781e7252e12840158021004e006443d88750f2a21c2433c85b03b24b7c44e48658b7e09c242fc0d71049214e24f892e8f2b0e741cf844907ce1e5423b8f9083b34e5c0ec484b895a259a423d06b08ea117484d4843842a0734419c1f102ed204625589388fef12a44b347e18a4a154429f854d0a8e2274255887681c7038c215474da93253347b0897c83b31fdc3a681d88e9f127c4be44db868e0d646c484da8ca30dcc1bc8911118912ee382860c887b17b42f7895528ca23120ecc1d911be1fda0ecc7f70e9a217c25d87f7106610f421b874d129a07641618439108e251445c86f70e9e24f4342851909ae127c2888865115a479c46588db068e1944408918e8e9f1d3c28c839d073e48a49d288eb11320dd40c08687093e080c4a491e72522236a3a7c0d701aa223a3a6c39907360e7c4408795081a221478e44bb8fee20cc21e8439086e0764161934f29de10b425d874d0176214c42583e708261e523a6c7f707320e7c433874d110625423a6c7f710ce0f9c24f8f0d0c8a25ca25dc519128a211c49e8899126a22e410181830892127c06b894923ce236c1bb814f0e9e1d3439e88090fc212ec362839907364a3a21ec91b0fee21b421e88810f2a24b442185df1261210ea77892507ce210c21a891e910b121478c479587320e6c1ce839f0f292206209840510cd10f621e884290db21b44408891123e4d3c21988ef126122063fb80b910ce22041cc839f124a220e22488a290db1fdc4368881896653bc9d288910172219c473893106a61014479486d8fee24941f380bb10cd20ce419843710c120ce4198861894221b2419c4a11065217e1b98379122222fa42cc85912b2177c4af485990c221642ef885e90c321841f38867017222ac2ef88b090cf0e6c1ce839f1e4a1214794486192b625da419c439085a00ac010802700320e741cf883310e221d4433934f29de218443d80b9089221fe1f38f2890cf008400c802b004e2204438486590ca252242dc49f1a711fde42794990fee33d44a447f7909e1fdc1cd839f092a07c41ce93c10dbe1354a66949910fd1fde445884f299a1fdc42d8867110322042ef888490cf526425688659312177c4c1485ba99a4d3c42d88608fef213c44581d90586066c3fb885b87360e7c24a81f1073a4f0436f84d510b614423fbc19b07364f04373839d073e12540fc842b03e21b7c26a886506ee1934a66949909ae00ac1cc8019110621ec43a88810dfa17b43fb88670682177c44286b7028e209a445c84f07360e7c24a81f1073a4f0436f84d5299a5264445887f8a12216c43f89398952220a445c4372932222c256892e91175334436484f9116258c427889f127210dc4904939a69e24364b88968909f222c4b1884f124123ce1cc839f1e1a3c2c78e82eb08c23aba427c43712ca10e4427893911e610b44a748f3840602e406b85df01fa25a439c94ef0f8a25841f392129117154429f854d0a8e12ac254887712ce21a6490877d812a33fa0ecc90d03b21df4434889f111625a44798c9528fa3c6a64ac96912ce12a44908963086e25c64b285df1271241685c845d215523ce47985510a7e15342a38971120a21da4b8c4ab12c624849d2842d12c224e41f3894e920b24e4479888b12d224149d2896107ce253c21985df12c923ce1cc839d073e23ca482c21511164ce40a081cc91e742c422e90a2911715342a3853f0aa24d3c4b184ab10ee05049a789630952259c1cc839f0c8a209a434c77d03b22434434888b11bf12744a0489d893a128443f488b921a07643be8869073a) (ReplayFast.packedGroup 6 0xd1c43f84e889d749549168d9b23ae34cc3e187bd0e6a449c30484a5228d13a6108814d120213a4471874d120e4b6c3f287e922da1cf46cd829125ad13a637c8211111605343f2916d19f9139e00f84e71152229c2748369121d13a64bc895709d22614453834710fd13a64538347029a0db41b3890f11ea4ab413a916e89cf215c00f897912ae229c1a384e7130a13a4440890e89d3229c0a6836111ea02dc9e744e78e8e4a9a00fc841003e255c273898510ae22a4101814d0be2146c453834709d225bc3a688f50d0e060405b923f27524922274c8571152080c0a680d5114e0d1c1bc85410a9e060c34284eb108a243c37d889f09d21e5c0a487f30c9a228c48f88dc908b229c1a3814d06ba23d405b923f22be1e4a3a3c0b91285139e00f8857108222a41018957114e053414d80b724921ce48b68d9b04ea106c47a401f9082007c00b8541086e446401280c5123208d411c8ee70a9e00941fe88a71e3e1adc23a8398803f210415d801f114e0dc43a684e6803f2104453834705760dc43a68747108a21cc1f3801e90e7053406a895d24be24ca3a3c14d01aa223448a8907040602dc0c184eb01fa1d1ca444845829a0354453834712ea228437d895a89cf0534422883510922174428926909cd210645383692922153c01283fd029a0a6c2a08017058210dc88c8919114e0d1c78f8503108223e449183e71239007e4538347029a00a400f8025002e21cc49988451296259644286fb0f2e2abc8b682911b35258e4a185e7130925860a692350bc223da2dbc0711bc516be2db85af0aad257e05c915e92b702dc412431ba7aa0b3c46c831a87cf035c10780bb24860f9c07e86c724b61ce24acc215238e07324aac0eb005925461aa9154929f010c6c98cf6929b1a4435d49498dce1b6433c45aba6da1f722d4c037260e017c3dc91390e6a1fe403f84ad260514c62d585310b51251e0198c9c8b1f163ca36464384ca0ac200cc0190c85251600c8a9c92830064a51493d8032534a49dc0192971196e00c865a832300640c842c580320b1249cc01924dd24de00c9472926b0064a3b45ad803216b2498c01928fd24be00c9482925b006491749298032525a492c01927ad248600c943c923f0064537491b80322e92488c01925a9243600c93dc91fb00649f948f38032365206fc01901bd23be00c924091d700648a848e98032467a473c019250117ce00c85f29057006441548df8032460246dc01922c5236600c910a919b006488448cb80324432016c0190059155e00c855691930a3414b8ed0918f3ae41488f9e918b16f4461c657269520be10783888f0311c43c044e789ce20ba25dc5ef097523060398e148b9b101c2e648bf8a42531a45dc2a7117515b62c98d0c8ad315b42b4461b8ac21d4a042c15301090b1e109861a82b3056416348bd8e0e50c2074c01905360534074479187061e4245dc5d11f5d22e632993cc86371b7c18d4185830a4aa245bc4571f6122d60c092e891671c3492648b191c6060444648ad85360b02455c0bd1089229e11a82391dca043ca4848a38f2e45b43cf837901aa083c409830303c9227e37d945d242e20d244ec23b046e242244cc31506261b5c448c1e9071d20de10f91b2829b20dc15a814c911f055c04043758e0617b48d492d6829b20dc1ba814d056e1112445c4ef0a51221e1b7938c910b1beca43488381ae4b72440c4f122a921fe277915490f721ec4b584e5114921ee27884d9114121de11a82391ca121a61079454829b20dc0a682b710d121c60fc82b090db1b5496c4869856a0dd443485e30a9e524401283fd10ae255c05d8553005208d42a08239002e449478f8ee708ba14044b7845710fd21a61ba85e30566215c4ab890f130a11b606b925e829b20dc15a8837029a0adc1ba8442829b211441b814d284e11b415b894288db225441b83751266035c11a8239016e50cc97782b311f905361ba814d0a0e252c15b85e1128505360a6843712850dd6076860308d9053642280250a9e0ff4499851b0bda035c436814d10d211b20a6c23b046e3d9449b8029003e009411c801703e607e418d864d0dae1b7c32c91c5286a0d144a38871127623a437e814d04120dd434581850fe921b649985ed0a36086c422823b046e08e446c8869056207cc297934f25be35d437986d51296251c47e83450c9e083c18f838925e623a2434c6d925b120de41b886d058221a44618439117521a641b88b7117a21a443a486d917a21a441b88b710da230c43ac4ed22a921b621b88ba90d320dc45b834906ae22d443088cc90c7170c1384837906e218a433cfc7051a40b241bc86d1166219c11d8025046e005c38a82b9106e21a46858887018a02dc76a8efb05f63bc2434c2bb118e0dac2f088cc90c7232443484ad10c521b64348863047608dc7b288c11212129c4644869a27621a44664867868e219c45a823b046a0bc4177886d119a0d4c443947d251121b690f913b296d21a62f082bb118d219e11d823906ba0cf40f3833f0daa0e3a3a6c1970e99218611d823906ca476a42dc5fd0561216642c845d08c23db242ccf7108ee4222429c70125b914d636f86d706ba53ac1a042c9849614d4164484f86820cf4425c5d50b4120fe0e38811814e48923fbcc2915de13ac60f47e18caa16623c2c0c7244a0114973478188ea)) (q (ReplayFast.packedGroup 6 0x2bf42708b10890f035c92943798c06148c1c08c8686031b9c36c85ff0bf6069c33d42fd8a6a272418b86d5112108ae17494d6834f191c31f8556822b12a407bc4ab1489036e015930681b30b6416f934c803f229c1a3814d090e007c42e836b10c20dbc41e883b106a08140c080d90f261e7c8fc923e81b3053407b80d901b6007c453848710ba0dbc41a88611076060413a836b107a08140128017018a20c41a3823b046a08ac11c8749034e3aec77081a1007e045438f875526fd069e00f848710ba229c1b788ab106903de00f88a7090e21741b7883510c220ec0c0836b0972053413a883d040a0de411d8237047203dc41c81a71ff6360c25a41a7829a0de411b8239034e0bf40f241a7846e08e46b282fb1b0d03de00f88a7090e21741b7883510c220ec0c0836b097220f4102814d06f208ec11b8f65062621340a4851903c9007e0a680d5003e229c1a38025002e03dc1b5886106de031418081a70d8a229c1b787050e0e22a421988a4865f09d406a876f0f3e139a0d3c8a701ee0dac430836f004a005c0628301034e007c19784e909be1e7a274c8a7068e4ab490388f1086623d226fc0b712060532197c0b7114e03dc1b5886106de009400b80c50602053406a8181120612e2180c1a7029a03541bc823b046e08e4458888d11c602dc13a84b919863b8476881e50602052418988d0834f083c101888c81ef121c45380f7041e080c48a8369115d03de243814d0536229c19788f70e9a0d8c1ae82c112ea22bc0c180b7122a053406a88a7068e137c07b807709d21e7c3a481a689d3229c1a38235046e51743808865130d137e4ba88af030602dc45383470e761d140d3c4e5034d0cbe243814d01aa007c4538275065e06044578369122a137c39c873d22da1e74273c29f0d8e520226fc14d249202ec4a5432f829a09d406a88a7068e12e419785150d9a25fc945843313090cbe0a68379047608dc0f28149065e0c4c470432f846e08e419782fd85fa0c047fe44b9829a09d445383470ede1e4c25bc29f0d9648fa197c8a7068e05341bc823b046e08e41978ffb0f2612d60f282ff204d12ce04a8489828205e2243c01f091210bc24344898bce2462243c6a10bc2258a20dc0b7248d102e2df867c87df13cc8aa43038cae19ea103d1690cae4bf2014c09704e1007e4538347029a007c20d848701aa081c01492ef255a1e5c8b682912309081e10887408053007c1038487081648046bf83ef0966106c2438211003e1c0c0a68553005208d411c92650a5212dc25c84b506060a5c14888b6860708440a680d50e0614542f7837925ae49ac39c848922da1fcc15083030b550fbe243801f040e102c900841b029a035438185ef07de1dbc4069185054218342c1855b09be34cc3de87fb0952169a26fc409081a3632205c8a7029a2574480836d06c2226c59188ec87df08440a680d5114e1cfc07e83ef12ba24041b680b711350fbe10880d50e7e03f407f87030fd614a49008d7f013a102c24e80d50bde0fbc402916d230a0a846999137228d0fbe2f7860d07de44dc9834487840e229c42e848706d620f2243c2071092106c0a6801f114e0d1c956879722da366c24382751075106e26f84e7003e106c45383690bc222ba273c14d09d2007c20d88a7068e137c1b68361114a22240c284e71141137e0a684df003d13a620d801f114e053441a884910aa178442e836d06ce150441d8275255e5114341868b07ca50d442844df8c0e22b220dc01f0836137c4248855107606040a688a7068e178413a885d1b361da48b6878f0f2e0cc46cb868b107a2144273c5011ae9137e20d801f0406137c05b896089bf007c20d84df0406053406a80b701fa1ce48b6918509ce09d447144e786d6229a26fc14d01aa229c1a3870512b5106e00f8207090e053406a8607114e0d1c05b92ef08360d7448a441b914e053414d841a890f181c453814d0536106c42e42078bc2007e0a684df01aa081c243801f114e0d1c274864d09ce223438386c5a4862252273c211114e0d1c0a684e7016e492439e87e90f3a4a84956891511c61a4c9f2464d829a229c1a388f1114a02dc3a68203249225ac39d81830e8a21ec0d3454f8e8a5222273c211114e0d1c0a680b71a0e492226fc207090e007c453883510aa20ec3a6885109be0d74453834722aa20f2103c4e7040d13ae13a876d2489081e243801f114e0d1c0a6883510922154103818104ea366c3b787690fd61e3c91f86c509e214a2273c487003e05342738953114a09d410180b71b3648cc92444e7829a035424384e7114e0d1c15d84eb11362404383895a89d7229c1a3814d04ea4e7c6cd80b722da480c4464487890e13a615d84e6890f007c4538347029a121c4248855107a4ab48aa879f0f9649541f284e909de2172274c8a7029a0d9c9ca883b25622142243c8a7029a13a42a0848712fe254c1b388f104ea51146cd83e50ed24e543c792b512d5121e0a680d5114e0d1c3838487248624ca243c14d114e0d1c3838aaf255a1e7c39f87a300621e5c8b687cb22aa17c492a922d1b36475c2058487096e13aa243c8a7068e4ab43d087070a2a05341bc86d3090e451c3d987bf09b234ca2a0c8a7068e0534480891506ce238c13a94451b360f943b493950f1e488c48344e9914e0d1c0a684e9121625944a944e9914e) (q (ReplayFast.packedGroup 6 0x296e7958e52948b19a4783488191022912529ceaf080a3ac2522c32116e128ee2f392c2945728ac51d847d08fe423a51dd08b0902427a515c0071eda11ec7b949c7963e13bc58b498988ee11e423990d08793163c1e449878cc219742ab4985853605341c08277066a23340ff49838322134a4c0c54b05b125fe2e9843a91f3447433e46db853605341998279034e0bd20ddc02302c506be36d81bb035e23e24bec33503fd25ee1908a7092f30d6c53b497783d607e4439817292af05b44ab449180e212424b4c9690cde19b485f4975842a07324b9cb25063a29124b8c66b215525be01b855f273125b605e80bb134d25ae05b8ad892d3420c334908083a719ac2ae81d292cf0d0c34d86bc9287250c36f918692cb1a4c4a1484f814a213c13f496396f20c8453b4961a0b6026a487c0b715b5242e487890a92bb32fc6b482f291c3238478a495782d639a24a9d44d1d11252e394850a92871914499c7090d75248e13c86bd914e090c35e491d83e607ac0e849198dbe1b5433c48eb922a23ac56c491586ae0d5457a41b5838206d40ff490f86ae4862485c9a506b62772483caf106aa2f4a480c04f269123e60b181fe91ef085489948f58b02239a478c9310a3923b6215844491d70d6c5eb48e78abe4a6a471c05d0b06386a470c66b1e2d237e5998a3b06462d1a46ec747019123462df871123220cb4290825a919f24e40ff48b7824200b2458c10b020607fa457c5670ab63b32456c8db0d7122ae4668fec9153271c4f5831f13a522960c884d083b72ddc52981da91472fa418e8b8c91432f4418f8b7e913f232c24a40ab815e02ac374489191220a3414b8ee891373afc7e7819f1e79224676282911f5922367d982911d95222e1468fca89bb13dc26e8aec9113064c443c18f00591246248927c90c3012c0b781710e8e218406381ad0b21220618e83231711038607093ec90ff0dfc0aa81fe90f74d349d148738276050c074486587e61a64a5e842a85fb0b3c1ae82fc90c3007c3a3804b11de031a42ec70d0a0214ba261c48b0982130c21d80bf1c11215e110885582ae05da428c35d23112136474884981d20ac2422c2a31ce52106037806b03fd20f60269128907715748894839a5c6115241ac1ad03fd118e41a84631f3211ec7c3446388c611947c648359f2e3e6a418c0ad03fd206e32c8678901b4e0c402cc090bce30b2400c3fd07f6174c26847f38cae19fa3f5c3d709311f263e4816d02d23cf23e4ce7502d6398a307c64b0b6e1884311860e8b6f514432540bf817e16da2c7c0bf0b1d1ef605f8e468f6f02fc994478b817e233a3bcc0bf177918ae05f862a8edb02fca6d4751817e4faa3a6c0bf28d51d1e05f93fe8e8302fca464737817e522a392c0bf21d51bc605f94948dd302fc76f40e1817e0382371c0bf0f91183e05f860e8d0302fc34046db817e4aca352c0bf257917fe05f88ea825702fc09545e9817e239a2c8c0bf2295148e05f881a8a4302fc2c8451d817e237a25ac0bf0f15121605f914c88b302fc392443b817e1bc20ffc0bf03fd097e10a8e1902ed07f6538849d14d907de498867a83df02fc2db83c8822f4b2c32540bf8db61ba422c81f7090a045c05f93550cf64d5c3a383e103fa147429081ef02ee465a05fc74707c202fc1d0851d0a42097c6908737093a128467786e31501097e05f83a11991045e25a80bf074210ec08b8523038e332412f452388764dac08b44598a4611643a34523817e0e8439b845d0e8107de28e852103ee17d40fb851d0a4233bc04a87468a3f44e43d29226896b02fc1d0873708ba33249aa84b483ef147c05f83a10876045c36d86e90e6e117466493551a4234b46ec81f70cfd147e21d811703fa14740f786e90a3e171c28683d9828205da05fc0bf0e8e147429183dd0bd102fe05f873684db16143f840bf8876045c0fe851d03de147c35280bf19a209b452e817684db147429085f50d4a02fc66887470876045c36d851d0dd2147c33f86450a1a072c6ea826d052a351a05fd3550d4a37d43a385230e9a344405f83d91bd20b942ff877904ce1edc2d58d6e8dc710ec08b851d0a3e19140a0850c83ef1b6c0f7843b022e34b41c786e30a4207dc3a88a6d05ca19141a08aa5069a296a3a8c51d0a4212ac2e18c168e9b1a94664474783fa07bc0bd843b022e147429086e90a3e17d42e385088e834d54708473799921cdc7038d3108ba4d5c71f4737999211d422f8e1f1a211bb601a8da88d97505c24e84ab14f91b162d985568d7b338c2ab46a5887630ec08b468b806a344a326c2fb0fb917fe6dc8da504ce1cdc55445419852150454345ab890a451a2a0c4a51839139e0b491ae896b02fc66f443b89ae07dc21d84b5110e139a26fc31d170d10ee21d851d0a3e12e625c84df188514d624e84ab1515139e21d84d70dc61b6c28e852106de1af432283ae89bf138c62644b989de136462344b58876147c25a844189e2136457d443b897210ec28e85230d4a137a21dc51d0a3e148c303843b07f2102430a8a2b09be043c273855b08820f3c1ee8e0b1942017c51587510b4a1fe43fe91390e6608cc4a388011c4513a6008932088771bb437184b90bb2137c21d84e7881e10246f7443b809e14ec3bb843b2691137e20a840919b112e628f852322e64d9c207841519a112d628e851f1c86) (ReplayFast.packedGroup 6 0x4e145f0510b83e60ac2881c38d0716337c03393e3220610ec188897ca07f119c16c4a8b8bc240fa081c1c500962a2c0a38103021611620ccc3390331442605280cca1fb014ca3750cd821e4d22708c4ad18f5200e8668e11100543ee8be8e8a948b291478450f3a3d60f8a875cd7f21cb035c8ee50d7854e4fea111c2230196435638a8d0aa19b3bec14b8fc68447088c38a838e910f0cfc1a08277110d432e288819715994326a2a838921832e4c63b44d98efa13bc26c47958e42512a29fd0e50a7e11cc3ca4a5588263aca4c4ca55131142fe6068bc906b22b9a34fc69f079542de47482b0a15b03a442d50ab893a12ac55250a598d212845584bef894231aa536ca6d093e128453a4a6d97de12b45364a2d9616128451650a39fd6117c7f250a188ea117c85245358a6a30f42508a8e8d3f1a7c2c74faf83e23eba0e1c1c3036e07fa84dc19109a9419e45381c5296d3ec649d84d09f0b06fc0d981fe974b1b9c683447f805a119e0928fb088c72e94231847f08cd2c9e3898b26873b43f41ce906708063c02529ca53081a104c7c242318c3a08c2838c5cf07f141ae2a583f8a0d3173c1ff497fa4621cda2e7c5cf12fd2e865d08c06a0cf43f477e403b808600ea82cc2cf283d41368fe85f498eb31d48a3428786720a1c16c504b834e349a81fd03f28822ab281fc4a121f540b627884ef15e93b1601e8ec4807700ec01f8eae82b71264249815b1bc9197618a865d0c95409e6298be306b22c027d7c1e90399321e01a823e92b70d544ad410183d60402162c8a705890ab61568c8681b3189c06c46438c06190a49ac93712691a5e34b8fae9a731bf469c48658bf621922b6c0710ad93ff625f853b07fe008c29e84569ff7023c0458093003e00b2290c2450a4112f610184bc9fdb1bec905491786aa245a555c21115553ee627c8b1894ab11bc52a4989931241a26b2c2bd003e3592698d03f17c5295623a8d3088fb508437c8bfe88cf119c23e90cc925b4f4c4964a5186460c7c52a497b94a225ea26fc4df151d23c6478801925f13ece20290929f6304a40ff4faf85ae0cfa7d6c4131d153e7e20690929f2f04ec0bb4f9189522f527c3c54b0baa367421d4f7f9196125a6b2c5f31ac908361068a688b5b16b45d64e598826101472c4f718e6600025d2d1d5174a47842314f6589da3d927b3c52519dd3d9627784f116052e865d08a789ec3195c8c34f2f9e3a43fa5c4cb8908753ca638586be9e4b0bd41b282d8815f02bc1fd4f1d8182030c0164f1b8d262eb278cc6e10d7d3c3e09e81450059196e36f865a9e1b050c09d802c9c7f24e471f4521805e14825ded17117793bae747907902ce3de23c5c9390f153ba61a4835515a13b8e22a88269b6736cc6c282891a7528d651a8cb49dc311640a34edf8882310c2728afc888313b42204ed18e6e192a1d5c37107561442668cc0319a2302a762c0411d493ac632f859896f3197c5bc4e81816624e40c9837099a3128c60346c38d860a54361828d20791fde0e28cd089bb1fdc26e84f115e9136626c8b129ce301c40ab83cc9ccb150c1e64e6380863f0a726c28d052e3baa721c5611c85391e7238e71051e39da723c28d052a3a02721c0352731334616e8cd09c7f22241b84e239dc60a3c77d4e1f8a7215143254d499a9224925d0c4a518052b96466802d08b205da56bc5d505012b365d08ad7159a0d445724e1b9dfa0a448174e159ca60a5c73a4e11852a0a5c77d450fa88e143a703ce071e1d382e76682911f69382613f81bb0ef1381e20690f29beb0a641478eea9bdf0a64148902c9bd3142c4a685129bc73bec20990789bb3376414894189bb33afc1468ee29bab301c6068ae709ee36e66039155179136960ab86649b3b16243324ad786920d5c56b4ba186aa0d6c1a78ba097072e0c5eb8351172d2eb638586ba97070d5c1a48bac80f301e43ee4a4b97062a14525831f14cd18be31782f09b2f195c0b14d95980a2cf46038bc925622e8a5c1cd9d063a0c8c5c1490d846a09044864cfba59229ea526cbab168e308c9d98c12910333ec4378a4d14d121be440886e971f05ac0b68e6495174f9c5c74a5b9516296a6c9d3f506e1361e17381789b07008c13f4d6f891610ea6b2c5d90aad352602581789a8f50346034d398dfe1bd463c474d8ade1ab43a64d33868a1a5c54e4d3193123e6a696c6570b8d349e37386d90cf52e3633189108d371a5c34d8944890b0df421d84851719196e2ec865a9a431a5c1a24d13814e344618a8d078dbe341a4bec97d0ef134368f886790cb2096a66fc5d519bd341e2ec898699ff1a749bd4cf58caa096a0c7c2db068a064c0c7891a99d31c543f941bb803606ea66fc337050133663a091b099a30d141b84cc986de032a661c5390e49206e38a881a994302fc1e54c9d8a421c9264ac8011e3d29763578a5c990f35240f593b50a861c9261dc1ab06e130760098ce897db15148d84bbd836e3c7a5bfc4ab16fd11f623e8462974b118c24091d4971b1a5c2ab4b8798522e1c6174b899a86197c2ab4b87895e2a1a5bfc4a11411258e4b18bfe96f30efc2cc41fd83fa12ac2508bec8b97172c03f4b77809a4d224bdcb7512f62fda592c20d1321252600c89489553157433580da953b1a6c2ab4a8b9e5605ac7264a7d9e0210247824a6f825646c252ec6b50875)))) (q (q (ReplayFast.packedGroup 6 0x74415e8d8704e205e430982ed0a1e02ec05e890b12d226c2287c5131e3e39cc2878acd21de3c2a283c61504e207446c382bd03a21854a5a88e70576141c1384ef593ea02dc57e450782f20bb477a85071e6b0a644b445078a0e27e277ac1fd204e3a86336866f1e6d25761b8869d12b9106e108841a9bef25ac8aa91d092bb0b9c8e38d9291cf52d430a82bd0c0e37dc5e088e712ba10dc1e4495d9bee1854a5a8bc10c0e257470dcf65262e31326fbc61504e20aec0e88513086e05e417382ed11d6420a6c2c2e70d8134460bc81d09a0f035492f4b83808200dc7344b7b91b61aea0f7c0bf03fe07bc073802c949b2dec5e4831f1815264e1b882dd19fd25e61be8cd9245125de0a08958906302a4418496d92ee0ac2236c74724490f264b6919a863b0c748058a22863b0d544bc41fd9e163b5478a88fb1ca907460fe861507920c7413884370866074415d82bd065a19f432282e905da2a1c8cf8a7b14f2299c2368992878f21c426d43c5878a0f1c2a18df68a0f02dc580431d83fa0aec1e4843714964b8c60d41d1816a0f2430a81fd0e2e0af42198437057609c415b804d16ee184406580c9014e0c740e8934b063719f43238fb283a3029c051821b003e292c1bf8e311a22090c18d8d0705c20b6c167843b0b32537c0e888db09ae2e0c4b48a4c863b277c53c8b3d17924e241049249063a1cfc5bd832f12120b3c5d143c9879218540fe82bd0a0e10cc21b8d85178243d4296875f0cfa09c41768f3512da45c417481cc9b0b18541e482bd04e201345bb80c9014e19f49a585771f65141e30a81fd079210dc53c934b0942195c60143c98c2a0adc13881fd05761c5c15e86070a0e3a842198ef521ea42345e08e731b0a3cd47d6896d0a060feca23801b0176386c1e48fa69e6b3bf423a8caf05da11dc7554ef5857a181c4738bc9167a277c6058c010e02083c1c480d50be21e5c8b68291053d3a8621b81fc8a0f185415b827103fa0aec15e80b50196013406480a7086e3bd453293610a0e071c83d90fb1d413bd615e8bc9167a277c6058701105d243e48789d49dbb3bd476e8f3303a63cd24b5c96b13a52e2e5f28b8b063a2a5226fc4df17bd2a1e5eb8a87063a2e12805c35714653ece32a920a9d432a1c1ab8a669c47057c711462f8c5e1f8a689c4131d410c6e00f831b1a253e9e01b855f12de238c8054e2381d650aa6b2c9eb0646264a562c0b70f231e445628a2306422b8a688c57705c6344218dc04d003e0294469831b2611239e4738f06905f20bc9029278978f0d6c1aa896291cf394c77e80371da6160c78388e71df92576845909d1d1a25748074bc1a4de2b56209840f1e09063e0c7837095a72eb44a69446954b3c2c14890388a1f4d342878342952743bc7858415214d15565ef855518952996843840f1f65257601b8fc290eb0d3c5e3435186b60d4456a4867a11629247e744859f4e219a0fed27d03fa295c96741fd890a49f413882bb12ba2314a3d867d0a6a195417691a905d219148cf81fd14ca21d41ab8aa494cb179c558495d890a0aec15b82bd12ba4df42fa82c725c625ec4c78707022a02ec924873d0fd213b4294495d91024b8c1d74485890a49f44ae8a57a696195c365495da59e121693e827107c6121429a895d28f619f432a91a905d24a224aec4850be91bde5328a7706a2295a242d27d0c22185c1f1827105762de4462848526fa28ac02882bd04860b9c940895d25120d5c1a48b77019606b44b386f71781121697188c524fa18445bc861707c609c415d848526f928ae56984ab09522a4a242c2bd003e090c120848511b62574174836f0d72032c28584d71c46208c8cc8ad310b212fc84a495d857a007c46d86bb0d7e190426b882315a64a245bb80c9014e3592242c485068e0ba442c8a2b22a2122c284800f248d12161218859057a007c245848512b94a06940804d1bc543ee87d84050826296c06480a708ee3dba944d0f522b237ba940d07b07d6378a93ec5bf0b824b3a792cf2505ed49d60e48802a12b103484a51ada35a1692841d08308ea41e2843d08b0812421a937d08b082a3bf2934c0c721e9496e3a08450a4b31cdca655253a4a6282424f8a148fc70bc43f182f6a4a712a424e8a0ca49b03bc22c4d85998e0a446c25097a89205e284ad0950cd2425a328c3290ca208fa923c4c10875123e2478a6ea48b35d4921c10f26c138c6a478e30a483077c4ad4e719ce20f8a91fc05312491c6610f8719071d48d6248842aa45f1adc2895219847245ba905c6df0ca63592901c38d19be10ea8abc1eb22ad47e62c58ca0a3eb47cc0bc427b84f60ac28f8c6031fde03b4a3151e1a2a23db423c908ea3bf1b8c2ab51dd838a032a718d2e3078a38c42c983188ecb4ccc993876501764d428edc60323b546a615e84e92351476e07682b0a3ab0a049b1827ea2eb4b8c0fc91750cc20c628e8c9e7016e2bba8d4c3e3085e0f32856c279215929961ab834914c9467e0b6816b14b60a647344df58cde37d44b4518f8876163c3325187802252b28c0c98706292a9624e8aa4a2df17540d34fb79d9e0a447db4fa7851e0a547d35163821e24028a8c47508ee3dda8a6ca912297178454a51379eb20a4475545d58ba2175425a5119907232fa711cf0908ea3bf26f7cdef1c45444e9e493e7023e04744589224a21b) (ReplayFast.packedGroup 6 0x10fc6fa854b19c60a0449083f50a161d4422d4df5887e29bc479842b07ea361e285845a898f0ae410e82b502f2050c0bd815522ce184c8ab84390862428c2638e7107c6258417082e705da150c2a28a6f1b0e4f64289845a9b0f39946f78df5237242846c38aa4a14708745f98cc3224940967fa90a29d3b163c1e54e599cb23a7280fc05d1d113d567aa902508d6407a85ec055257a0bc283fcc2f17ae0c7c5c2504fa0fe413c80b90bd03a642ea961c23700e600b2819d033051a3f3a823cff7051a411a95ec57503ad4ad635a91faa2f30a6473b45698ad2394401b8ee68ad315a47288ee71c1622449cc85e322f148c6537923119b14a0e7288ee71122223402f894e9a630b7c699449b96fa126a5b9c6dd2505207e40f91b511d51df67038d3116e5131e738877d04e102be26380aea567104c20690c696e72bf46248bdf16e62d2a732c27f0502006c73252b1a4220ac48ed9410a1a7434c790840f1e65434e20a8413219d427684e8f75033e3c1a056c37f10fe119c0564cc3998609c22e2c5450a7a171486952a9a3f22c7e908827093030d5c1aa8b1e83330ccc4c093aa815b02b40cc4e4d85323b32705ce4d1c154a9e6128aef16862f445b9c5ef16e52c961638b24a52f0b1c94b820913b104be0fc812f12a94a6e7398ee490eb0a34776435186a221d458f5297858e2c945385039851a40e2698d1551a614a562098eb49d4f104c7534e9d9d3a103472b52918196070446e4b2584222c92487c0cb0096243a945c60308894a2605080ee94d702dc58f476d9b7e4f22330c6610ed9288e4c58a22949f293c53552818c26455c05950dda64a437262bc5150a32146c62b527d83f24eea937c4f709ea27ea926c9ad135213cc4d952478a42096a910c66f250d3d1e22e8f468efb165c1f144d98efa1362439c1eb03f221cc0bb5037a06e0bda905c7130cfd4816254849f161547d6399800d00fd2ec61a98bb0a3a33f5422e8fda98e3170c33e4a21a7ce49340a344f980a650ba270c4ed09c213e463840e181c213a2451ca211145409e98c9026850f02b41434c878ad6321a1dfc65f077d3e9e2928fa6a35b1c4c3f9427b8df65212072c0e504f541b61b0906c855b07cc156464381da190a7f6c4d71e3d22de11d88b69257007c15e892a9d03006c7404f878406488232dc6e70cb52ef62e88f8692cf06cc5de474d8d661d32491c92312cd183e2b7860e9993082c7f644e3857a332226cc4d909c546a687d85f480eb0f5403a4bc7978e1e42438c2d3130e0c64474887094430c8c510497392e62ce26eac1f103f23752426c2d71099466e9ae81f9256d46661268848a11f43c4847497192e242a28b8c0bd017626b27fac4751fe9454665180cb234e0b6288dc24d0581442e22283bd1fdd43ee12692e296fb1b5c5be50f3888a43be1ea842a9cc308449db4e5b9cae396c2348e60a1bb47b412d50d384b609c2868c31506261b5ca1b50bf87c610b41e650b9a13e19a484e50b1931e02e43c84e719ce205ea853c3dd23e942561ed8270877f0efc249508d8952127c61e5083a106111a843c3cf2165311e2728c46a1070f3c476507b8246227a6c2c015272515a66c285691fd615747f4505b832207f27bfd3e7283a3dfa81dc21b0399409e00f8dbf12812fbe2568bee9333127c4cc4edd8bda28024e3c9c709e213f463d478b828a1e2a482d0a112091d063a08edc962306c48c3444188822c42807c1f303d60732805c4ad14810d665e98c2d06b22bc27d9cfdf0cd23f827d6c42d21e53e9e69c86f90e0631f24aac0e712a93ac64798eb09dd3119c3154edf8886503c21f4eb187823ac20d8c1bd036207fa76ed1c1098235bc3c04dd58166232a1a5cbbf17ee0d2c58b4d8788ba42e2316c6910c5936162b4856b0ac2434a3c0c741236d116e22d8780962713e427d84e11625304e36b8c129a231ebc2fa47818f02434422e90dc96233b7c27084fb1621133e0c684ce89c72c642718b10867b229c34b833d11d2442a426c2d51099304e36f86e717112eb605c80fa9733446c3ee4b7d8dbe1b9c3758b8890f721ec65f495da17e3752487c1b911b9242e20784151cad07f649d84d483a307f40e8890b121e416c0bc490f84e2242e2df81fc91cf10147be846b216107f60e881fd02823442450c8a1184d1796148903a83fb18544ae81fc8747304c18f8b7c83fb18540fe81d10746476490d86df175a0b8c13843a38c2a52d415e88e707920aec48581fd03a205943038a4d04e2243c40f8f151caa3b5478585e500ba160c1d191ac95a73ba45cc8ada91cf239c30a895d84e2361c0e848e78c2a09c40fe81d111ce185413881fd0e16074421b850b129a0bb40bc490f8d262eb417691c70455242e0fe94b50c2a07440b282bd0c0e09c44ae83c9085e242c87a870b02f20bb41738ad29217185415e94b503fa0aec138860703a205944ae83c9086e242c77a8823121d25767838efd1ca63b4c2af803700ba160c8d6490b89ae239e0bc82ed1b09143e14d93748a0f2b1c18f8af283fb074430a94b503fa10dc15e83c9057623ac138817905ce0bb478584dd88ea3c5a0fec2bb11ce52d430a81d1057a09c415b8507079223ac0fe850f05b60ba42898f1f1dba39cc4ae84dc8a1f3c2c28990ee83fb29340fe82db23b1141e15d8507085e0adc30a8271296a)) (q (ReplayFast.packedGroup 6 0xdfc017824506f609c4049809526024bec21b82eb1b6625ec55181fb0dd61faa96ac02f048a09c408391f5a23e032c0a09344a28345040a091df84de05e28a0c215028205e48c892bb257e0244145507781220b0282ec09122ae02a46fa50538582407e1518270a00f07c40fa897c88cf407c803430b88ce40fc8ef830b0e8d1e2e3c58ee0a0930a5c14a8ed488ff08ec99180b108fd261e97b8986a057155c47480e4a00b1b9c36f86d7002200546cb4933837620c2434c6451266250a1b9c70506e60c7c32792ed10d116b645386450b5923760fc890f11ba011490e4c139826124a7e2c1eb03f205da7b4c9eb13c6128c4f34ef98046004c13b88489d0f104ca004ae38c36059c8a0800082072b8c82e9049020640148298fc51df241dc1378e8700863da43ad87331c693be67b487570ff6040c77c90049ed3414c7e28ae319ee417277cd28520912b8e8298fc515c60a5c77c4ae3a0a63f140878901051a40aa145c045269104de02f89468207040c13290768207040c151902b20a63f1409b828b1df104de08182631d0e412415a81371ed2414c57182f0826f059c98d81368207040c77c9053052e3f12081d05302060bc209bd0531f8a00fc2b09251026e47d43ad50658122032a081c1031b5f071469a41038206098c0bc4103a092099483b90531f8a098c74381031ed2186c0b3875b0eb21ccc3c38c6120ca4c7c17c866f0649040e6d7810295c7071406581c51b5e2b8a965c26910f5414e1359077209209a474390531df2374412e900511f62fcc82e5053821e097496480cb20a60bcc1b482c11ed241241348e870066059c802805d053609ac83b85cb2665414e1739053051e2ddc81552c984d2097495acbf303a14aa6a6a85f4a54f107c1f15293914e1c242d885b916f54a0e07e94f7252d477e016825305b104e609c92928f8f1b5c3e34933914e24ca818c6b10d561cdc8ef46718e0219c2445c88b2061319e63382951fc548fe12782c0a46b0b048fbc2a904e1246635c91f7123142de11a82c104ba42da918d2f523821a3435c411d823a22c248cc9190d7147de347868d128947560fc9234a2df126424a86d70dbe134c3de515b808e05da247c48f03fd453610180b722b53f067e0866f0cda3fe2801d0031431444e8f882c0a21b4b8c2fa4fe5892a17d27a3cfe508ee3d1a7f2cfe508c23d02880d20b254624c26cbc6f11b2d428e297871708854286a4e86b70cf9418613281d09feb19642a64f979c6242ca7b8cfc9052e3bf228fc51f228d24ce49b89329d5312d492c4ea59d520a347524ec580763b1225dd1f7097508361068bdf04162a3a106c213041916de2b785b69ecf4404845845d21313c6636c8f18963f4bfc58f4ee382f2088491f4dfd8b160f546fe4de582563792738c50325b1396e043861290f709740e84839907221ea6fac06301dd361e1e0849899874d3c223412f83e604ba629c37706e62dba605d225294a4b625c0d10d0bce2e025ffc2731dc918ce36b863295c70244889498193022ffc1ad8ae29703178c5fe4677a3a619da5a5cfaf0ef23ebc3524a6f86ca475251dcc351b362d2a478c4af25a1207e4488e0b274239423bec72718a61784627472981220af451d8091057a453235ac091183518a662f8d9b16b5171672c816914a5165624585930c5219922b4d35f0b4d154e47781768123024424480848a8b1b6437086ba898f05447cb443f853605343f080e5034d087677182f4822f4ed48308778810b044410e808503f605ea042c111021e05e42639315043a459c309826b010a0f549544085822e131c15c861302f2021417282eb103e05e410e82eb02f6055413582b9056a229c4018ee51ce6381c52685b122dd0216263826b010a10fa220c6930e1a1aea21fc21d22ce0bc422a8544810b0af410e817b098e05e408b826b05720ad40aa9167010a10fc220854582ca03c40be90251abe08fc14b875b1ee2396a21fc17905ba0d1c0a1859b22ce184c8ab8165087e151449285531ece4a9a2a9c5b10b72349c2158e7307ee34cc47883708a8b08e42a98a6f10ee2244773805f129e3fd2220d1b70c524b842e24117898e09ac15c821d056a166c0bd815122ce184c0bc82bd087210c42dd85c30a8a0b946d682eb0ad239cc39484410a163c7c3be8ad319c6045a2b4ce6502f11516135821d056a459c309854505e211547728e730b2915160bc82b9043a0ad40bd815122ce184c8ab82bd0a8a39cc2b485958e52361a2b4ccd524624ad438e454582ca15147738e511122017c4a790248a8b05e415c821d056a05ec0a8916722ae059415e8cd52462264c35a8ee708de4a0a263c10f02f208740bd815522ce184c15e82b50572131c2b4854518164aa22b4c21d17e6330c0eb4545898e0ae410e82b502f605543098179057a37d473882710e4a14e42a285950ad20bac172920b04e2045c0338ee48ad308740bd8155057a0ae42638e710cfa15a44018a4d0bc62e022b4c21d0c260ad40bd8155057a0ae42638e7104e21c942a1816501e215a41408365101939c60bc861318170b8417382ed0cfa207c4b48c0b0bc630aa6fac4c71bea05e410e8271010a0ad40bd815527ee455c0b282bd01e210fc2158e730ad239961758ee49beb131c10e82b502f2050c0bd91670c26455c04282bd046a243412182e705da) (q (ReplayFast.packedGroup 6 0x157c017829911c6324a65dccbb05320a5c69e4cbb96ce32d40f68295199532260fd8ddd19120a546ad4c8983f637749659301021e0a646724a35946a07b465a41fb9e6e003c13781fb04d603c47a48cbb191200bc743c05d1d0d3d260fd80f104de3cdc14b802f27b631fa79bc0b503da09ac65a4f338d561ac42904f2d8dc619fa793c66b26253bb614a828f1e7120ee02e89470cd246ac41d43ff8a960ffa75bc28f05323bb2063c0a7083e031c6f094df07f53ad620f91609cbf3e9c2944d55840a32320c3c1870996355487b426d872609b2471c05d006e238c2f193409697403c5a54da7a0820a5481c4d2fa7c60dea691d1791c9d240e739877915ae4f8c6c3843a865f02ec481832e801b348c006824a983b236c35f45739a5e10142068573047a3adc7908e0b1b4e3ad49608e5f006a08f4783937f0eb61ccc79394c907520e9c9978c1c9e4f0f3c6308f269b4f4b0472f944923c60f3c79b8f2700be369c7834eb78ae634bc2028eb71e5a0a5492190a8819b02940e580cc9e5b15cc75b828d052a043c9b0890120793ade69784090ae608f420290cf081a3ccc0878901208d15ce6978405081215cc8678bf31fed15ce69784051d6e15cc7f44ec5821e16fa2b9cd2f080a1034790924321523b145bb85729d8b1014206810f1e413ade697840d1d8a013c79681ed1d6d3cb66978f2d17e63d22796c40d1d8a35f4796857908f23fe2796c40d21ce3b165f98ecc9a5f34bc79692b317e60a5c7f94d6f84d205e2260cec5012236fc83a8dad098202140f5852d088e37842fb8d6f085502160ab874701093b1629586b10a2538a630884469a5f34bc863840f21b238a423b8f929c5338a40258eb7838e3adc0a3811d823e04746df4eb7838e4192697c04f17e644947f9857521b634bc23890d89a5f043c06581cb052a42d244ec89d1a5d3ac6012902a9d0307cc8034e6f806e38d2487c1ed121d25862e1896090c307b443045ff83da17fa6acc70d1ab104e60a881389cc309bc8304d878dce4752666c3611999197e32f8d869c970e847624db381ce51d26bdd297164b1494592428782520a1a072c5fd01c9031602580c5106b06e40f68834901f084c292880f012239826bcc0131d0121c611d88709733454c864484d847621323c2d4b71efd0dee1bd9202810b02143c2446d83da11b25bdc8a716f5221e4538886876f2e641db4d598d2250b2697c659122133d6389867f164e33d2362c5bb0d892de61008203040a26425b4c091088d2a8e13a834f251921ee43d86ff0e022f4243dcc270e0e2f5241ecf0d253d20a68c890730bb11f7608383ea88af0bd49978cbe825735ec25f854b1c7a115c725812a859b21ec7a58829107a1f747c68b791f3a0b347378107008a098c7bb8f570b062da491042cd96f20b342f18aa296f321ec7a587dd1f1a09bc1328e6f1eae3ddc02e8b7382da253a551c87b1e961f745248f8c90f720f43ee8f8d0aca09a4737825d1eae09ac7ce85ab1eed20f63ee8f8d008600dc7a582691cdd1fde0268d788fbb1f741ed8d670fbb1f749608e6e8b5738348d58e34879719bc0b691ae859b01dc7ce82cd1eee05e433e866f02da2aca166c5ab079621ec7a58f8d056e1fdc7af8e73059a3e523fbc5ab079621ec1468f4a8b570f2c73785ab1d6e0a5c7a5826b0fbb1fdc7ce45ab8b563d7c15e89008b570a3441e43cb8b560f2c7c78aa304d23d2c91d882887972dcc75b83d707961f7491d8f8c96e709a414b8f4a8fbb181c1348f4b04de1f747ce43cba4fe3e341378f9d04d23d2c2b083a115463e3c1348f4b105209a47a5804304de3e7403482bd0c0e34bc02289c5081e3e6c3ef87570ff616942be83cb02ae4a42551c2691e963e34021826f1f3a15843038dc924ee1ffa377c0a7003e011481386ef119a06d23eece6304c63d5a2d5cb731f1a0f4c7c78b790ff244e488b82631eee3d5c8a385ab0fba120c5518f9896f309bc7ce8b731f1a0f4c7c7858104d23d2c2b085a70cde3dda5b9c09304d23d2c1378f9d052e3adc0228b6922fe1e9c3fd82631eee4a147ab4b698826101475b83eb1f292a8e22a810385f6040a45fc04507d5226602691348fef1fdc41ecbf31e951fde3fb8829852e3ada3fbc7f7021e0a347af8901265a3e323fbc2971d6e043c14682951ebe3e0c48093611f1a103c7cd474b8e964cd421586df297d1bbe4e2904300c601940da46eb8026029c82d46e5a422476ca3092b08dbb405447d907c8c6747ac18a45bf81960b8417382ed003e07b402581ad0372050412185bf109e09ac12e8269107a07441608d0b11321b5436c80c90142029c3a381bb0bb21b7424686330aae2de475884428dbb0f8c21584428b7f0adc12e81b9038e16fc36c86030a5e11122dfc01f125e2ddc158449782ba0c4a234cbbf06422da2232c465211e427a232c465213211a48454465a1e21194844437f8aca10f20fac1c71a6907b691c802f048a07b42e0826f21fa07420f6c2bd005e09140fa81ed04d220f40e841ed805e091405a827103da20a403d853d261d07b60f682f083eb4c2c0f686e50dba07d41bd87f726c21ae20f6c2ed03d907ee1379061260107b61bf81ed0b7e48e20f6c2eb06fe07ec0f68d5903f61bbc36e86eb154622fc24b94cb28462dca551c6dd03da17d460d852f08724d921bfd2d52616) (ReplayFast.packedGroup 6 0x1b942448215027e05dc0a88091003e00b421981550a5651e424882630582180c15882770c5512462a9852b28f21b942448433042a04fc0bb8e090a064d3c048826904de098c177849106c6444a248c4910d3e358c33f83631c3e0bca372c091003e004400d8153036222aa2a9c489010e122410a80912146154c29786d9271e35d400f8dcd027e05dc12f8151008a2504016842b014a1b9209fc091003e04fc0b788ce8aa70854048801f03f2018c07385529c93024400f808d010e233a71bd27f091138260a088568fd7055c3f591669bcb19146384ddd928a46426e6c157042a233c8ad916690c702544b08862914b13d44a8410182ae1254080842a889f00b422788a49b8f4e046dac5e314551a46143869115c936068248eb88b3349842cc8c1c85570aac1604d5b9d5611e47844ac5958a263a6a4cea505220a5c79c4d4385ce09c2372c6e5058102168cd82c0801b003404244c1801a130269ec00d1e59240e006890282570034095411d801a047269dc00d207d34c60068dc68f1700343c54d29801a3b82499c00d12651bbe00686ee8617003418540ab801a02aa247c00d091d20c6006883091bb003446e4d1b801a40c2681c00d22dd304e0068c1299d700348814ce5801a3aa25a5c00d169533660068e9c999700346f24117801a045a663c00d252133160068e08944300345104781801a1e02588c00d16211d060068740836300340d84cbb801a3ba265ac00d24b532c60069258836b00340da41ef801a07ba34fc00d0d3d32ae006918e9943003466c4c9d801a47e2647c00d2431175600685d4977b003483441c3801a070a5c4c00d1f09173e00685ce95cb0034838497f801a25fa52ec00d177925f60068b8891ef00344be48d1801a3b42458c00d15c9212e0068a5c8e9b00343a64841801a32820d7c00d035d20560068c9c8f7b003447b44c3801a130a3bcc00d11a11d4600688408e8f0034458460f801a183a05fc00d017d163e006858e8e6f00343de4725801a1de2315c00d0c551bc60068d428dd300343a846e3801a1d1a35ec00d0e6d191e00687248bd300348994591801a1ba22a8c00d0dc5148e00685e88a3b00342c844b5801a148a22cc00d0a3910ee00684b4866b003422c4287801a10ea0ffc00d03fd042e00681ad1e1e06e405f40e1801a205464780a50d7a326480f82710b4209fc2a183350c8e096c037810b03160382085c5a10a864fa4085828705dd0cd62d08543014a09fc42590d7066a0d8c08586f1021e1542085c00d04b61c9408593189933043c5bb422b831608aa141c239050609440d346bd902a029470f8b6d1a360a0c80f824105d21af40c58c98902b003411c88150baa19d44a28737054e168240ad4cb16da029468d8283102a0ad40654c93863e2b1a647c0a50122032c10a8239019201146a44c8985ce0e3a641c0b715e12de64db80b7157516d60aa8db523ce2de410f8d8905ba16d25bcc32d16f131fe10a85b496f336d4048911a858b003410a874705892d9e2fe904a953b080c1028a6901222752527c6410c92155a51ac00d10622b92467c00d042a233a512c00d02f202345724a23844244f24e4c6b90d2248c21e2c41f0789238e23a847705990b1610a82c491474c7c3d791ea911334c41b8450f8a1e3cfc1938f791146238c4448eac91c7143c5124889851a24047ad450f864e2fcc7bc4327864e39a413483271cd2228c79f82971d5a01149a4828d1eb50c9e28788891d5a104c19389c91e7d22261938f3f11120c9c79f826b1f0209747a78d811ed5222647288888a1f143c7c048898fee3df2287c32704d63cfa193c0370aca288c7c08297051a3d6c28791490f4a1eb43d39139222e1cac39a87fb11123dec1938f4f1cc6238c999868b01aa4614104923301f90c9e151931f05f23dac0b6866f228a0c9c03f80010c16034c412450f851a3d6c5118f810aca10142f18f7d108a39cc2878f4e94473dac0b6826503f63d3a451c8a31ef204447348a35021e3ab40788a22946b043c7568a25852e3cfa451c10f1d5a0a5c4514a2384ba3a1c7a749c984ba3dac47d8f4e91472fcc79f4889a60e182425393128c8f229c32c88ff29c6272412a86470c7e2a7219dc33b15ad1f7e1e48091144a02f453c472d8e5a0a6414b8fe08e5b3b3c14a8f168ad3021c0b94481810e023444441ed8a223c7a03ac3e100e900be2fc928a801b00bc12284810ad209c400681ed24fd15a60f680550019120600681ed1acd0df64518a4f153507ee2b3839683db00341ee83db005e0914081cbf304e101f65bc93c71445003e043808d005900360fd807d001a32ac134800f196a07b4672400f83f601f40068cab04d231fa006c103001a15a4081800d052e34ea006c103001a0df400743818b0648821bec03d005e01ee2c18413244100360178583001e01ec51a8b67196a010c3ef81ed0eaa33ac662911705f60032081c07d06fa003c13482e719060ba42408cb080fb0df40fd800f005e00dc02e8c8925964c040788c8f070201f4396911726560b6c0814c8f85ce34a424082e91c91040e01782e905ce323c0818dcc991f12043358d02991307ec03b8e3698ff0a5c6ad4569996a07b4663438180ba00dc2af85830ad10df66448cbb04d24b2c98080f1001e332c2af802f06fa0e044718c7f19264c241478c8e9997)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bb2490c5170fb227923edc7b50a2a026414983211a1e1004577819d0f8748bc6e947b586420a4c68784010a2e14543da87c3183e301c3ecc4611be612fc20647c38a2e140c09f8a7f02d636da3dac2931bf20c8420085170f6a086c0e7818d082a30123dac2930642386420080990a36145c28a8c1f1822249c71d818d0f6a15dc65947b58cbe24f22b1c4010a32145420a8c3c85270c8414943ed982653745b642938ac60f6c1e780990aea4c3c5f990e30526321468a8d2b19e632d402f85610b021ee489c87350ff201fc25685a685270f3c20087c30f6a0fb43ec82931bad1f6665a81378f721cd409b43ed97e60f3c6a583ed19691ed65f983cf013215d428c85150fb2352c2308cb502d211cc6a987b51aae1f5c35b84b10cce35a23ecc3db079e146428a87d90f721f6c65a8e1702d212c43378dba8fb30f6c1e78735258a04dc70b47c397e60f6c1e780990aea4c3c6568c8b19360ecc3dc875d0c35158ea64809886430264200832107760bb465944718132146428a82ed1b6e3514337816d24a252c425843bb879e4af2190c09906420ede8f18de686430edc1904267877632d413343b788e209ac659432188e2146c6ff858107661ee489c87350ff2156c2b18c9700620a5c6a2825d0c12169c6b68db706420eda2b1c269196511c68f1809888bf0ecc65a8cac880302642008cb708be478c667445f88de338422e8cdd080232dc04c84710f861d74176845e88e3100465b80990c4a35344678cd688bf33dc65e444b8c3e046c2254401813211dc66794c9262235ac5f983cf190243846738cd307660fb60b48400874b37c4295828681330e941f6845f013211e465b409981320fb422f8471190215661ee944888e30fb422f8099262a339c1d2856328920f3c3348cd32626445465a445f81320e94027912108be4b041d48bf3079e52bca62866908f233cc68a80352735117e087847108be0e92238c099258244842ac913928920f3c23894b3195911c604c855922722504a2483cf0b7e44841d28cb51c2e146428a83b31a9619a4490875b0fb212c423881652846384a4a0c0992582448428c8ca51c724c1c70787d5879e51222acc0990b7e4b0489087550ab2329471c92511aa515663fc87d50eaa02649609121074a34bc4908099009e44942ac9449079e16fc0989121074a25046a58669262534be28c8515195a19a4258847102ca508c6534921852a47749288dde81330e9404c892108e237e241ac06500c620d24a0cd2b0b7e357204cc3a51242026423c8d0e813f029c052809e813325046c589211ac20e9428d85172846024443085bf0256489464b8d451bda02642e48d2f07e125061d289211281362e4908d610396374c1478d8b1ac2043c49081cb1ba62ddc14a8d449ba3321468c8cb5080a000a6d2c41f1bfa02bc6f0852d017d367e43094229ac30fb44908cce9a5f3d0c6434ced8a2e30121f6c3ed074a11d46769449052e351417382991ba533b623a84791a1e015414b8cf29283117c6f943bb8a3614641dd440d881a104c6f643ed92420e9428d851912822a3467683db07ba385c656805f076a1ecc3df83ed1c56531422f847123e638e47fe8e4099db2a3428d85191bce37fc1f08c970062017c1da87b90e6a325c79d8db699670a5c6a24a8d879e0f546ff494192420e9428d85190a2a19a44a083cf07ae325c23c845f08e2343c6f98df9151a37b41f687c10fae12c40b68db6951b107ca61906b1a9925061d289211282379c5f982971a952506334856300560eca3a9c7530f55248623a83a48f53146c28a82bd085e10dc61a80bb1401027e6c5809f1bd9099e6b68267192d17362e68d448ea7448c1d945cd9b160a246e943038e260c0a1d2c921074a38bc3a98d610fee33b48ac82911b3d0e963a98d61128238142b285cd080a233c67687bf0f520e9408785bf059925064908753151a3582490ce1d124232cc3a982691ac124863a98d610a36146402f83b50f661efc4908ced1282233c3fb8e2e92831d4c6b0892119da01348948e049243146c28c805f076a44e43d287531ac200c43d58bf31c091eae2b2930c8ea724844a08e050ea61d540878775119e38bc3ad87ab22fe103c722812b107e209a65ac51b0a32526a467c40529411d4e0878567119e012c3a982cc92830a5c676804f021e233a490c29719d9233e14693491b3d0b2617d82c88e6f328c0658e710e6d130e8c6929904421c4c261949c8e87146c5ec851517be1bbe2168bc88dcb14d44628a2a8d3f0a0469787250a86152c0aa8da48bf3393c2098e788aa7104c7e444538cde3762214c6e9196a10a422185f9282a4e9c22943d987321034209845f218509de1078742827f050404d8215027e07e41ec413f8912154c372869f1c6e09a40488277008a4d240e59189027e1bbc05a8e09042a140c37488cf1e8d239e41481a6919f4d3c0488491052a239c6d3469f84ee024422184890aa61b9409f821502ee382413b81550a061ba471b934f0c0e1c5c308861504d20aec0468263056e1a7c65d82f5119e2db4333906f0122059442c8f47007608fc3ac87570f0e1fec19289210a623d5417d8dd11ded248614b8490919f024400f83f90502248234fc4890aa61b9409f821502ee07c41b18974892330045e48c0d13be035c37d8357104909de244808d0aa6) (ReplayFast.packedGroup 6 0x39bc6e0403781d600dc15f43539aee39bc26442bf81c63294653812b193d00de01b8cb500be1ee439a912b01d6038c15f8e211c6611dc41f8d1e857f038c23b82671c4a52a4692426781c602640958dd12846071c26041e3928e343a0eec0e30c2a043c00f8187013203ac6f986250ade038c223844311e6203438687368363038c05a86d10a3607740f186c90a2a301c6008433086a30244ef912f0c19063628d85190aca101446780030eea0ed43d2938a830f02642ba90e701c503ae22e809908c203ac0c6844b030d06363e7912708ba02648f183b304ce37fa0c3c2e523c6368a075c0e3013235f468740e3857e026407581b1031a14b414980e3030e11dc68f42bf88ba061a149c4bf1c7a332a0d8c0e3030e040623b810081d7061c20080eb080e527c3ba87a5057e11dc0d8840101c60a5c1358cf281d7038c0758186831b0634200851b0a2a0a4c61a835308623bd21a9c51506a50a4e20080bd0802061c28a818d08262bf20d8c0e3030e067e23b8d2a831b067c071818707421b4428b81dd03c61b2428c85150362075470c83470526310c61e818d1a62073c4fa82190e8644143cf879d0e7e2024603842f077a4a3c62441b18a2a06c41a9c293180d078630b82868363061c20085170a2a06c42098c42836314140cf842f0a2a4b420cfc1870802146c28a8413186904062378d2481d711dc68c40e3830e10042098099098618948db83530202067c28d8515186a038c07591fb03e206c431291b70dce109424c41b183e6146c28a8c35099e10aa075c1010a2a0d4c0cf80e3241a2ecc09880990c6a1b340f081dd0d92313420680e30202145449f851b186a0d4c0cf92150dc206c4075842a836302642618625236e040428d8515099e30d2071c1010a2a24fc28d8c3501c6144c0758099098618948db81010a36145461a80e30a2631340cf81b1091a10ac2fb85e1189103ae07580e71e1d038e26183530202145449f851b186a0264312819f08021ac435b9395098a1d040718ef4898b4b3447944c386a604040cf81310132131426185630d5613540f885150a3630d426784948ac704c40cf810106a61454261851b186a1314289874b099f0ef460344c3a45214545d980990c6a1b340f081dd0d924cf42678c4d081b158c57e43538a2e14540808293188506963e8844a8203100428d8517081a024409f8101034a27fc58380b918650696080840d027e088409880990c6a1b3428d81e103ba1b24149885d15ee30e40d28353068e2ebc17294ce82031d4c216840d033e0a4c09f822110ba1ea4a1487b5024604021e1c657098504060ab865f0122007c0a1810103de0f0c0c847b58122007ca60918d07861b7c0a1909a8f5304c404c86350d9a07840ee86c90a3249b4a688c4124522ec40d24753885a061c200841319d910360cf84010a36145c3d4842d08720a4c61989ef0ea6103405b8af68ea7146c28b8c331512026431a86cd03c20bac280850318721d4c57b47a9830e100420984010a36145c6008c05086a1ea428183c88f53146c60084350a2e30140cf8401081a0f223a9ccc923121d0a206c86d2869067e28b8293033e1d4c2168c05033e026420682eb23791036149819f081a100404c82eb05da4624a678ad3052e34fa0cfc2930a3614540cf8c34899311bc6e2419f883e108c2108293098a061c1d080990a2a067c97a84c9099636cc1f9893f0f6a28ac32b843b2772011c3d447b58a2a24fc2628099253216445be856f0f534a9c603419f883e067c14984c50a2e145424994dd092a530436f81f109a231bc2568aa6898b146428a8c3c833f02646a887530842107c3d4842d0802061c209852b013211746768e0f098a14040cf8ce51c711ea60c384010a3214543d4841318791ea63a9841f013235440c3840129ba53042098a2a8ea702643af82eb05da3b922b1c353034910361728098864302bc1fe875f05be493a149c187082610020cfc401030e00f43a9419d84d637fa0c3c40105260c843da8563033a067c3d4842f0fb624841de8099081a056c32b840105260c843da8563033a067c3d4842f0fb62484206840105260c8468787b50ac606740cf87a9085e1f6c49080990a2e14543ec84610a1231bc6f986b7095a061c4ba8aa69243145c28a8c43189214142f08c4c8fb70a4c1908d0f0f8711cc6fc47a9833e10043da87c30f5211123e1c32105261ed428a819f0a36343c0488093153205a464b419f88020c8414987b50ac6067428d8517085a10dc9a787db18b630cc2ef8c5c833b343c28d819d085a10e40cf8af7026a215c544419f8a3602f405d89aa833b026428d8515033e0674584419f813214544908afd033b067c0ce87c31bf12486218851522e1158e3da84010a3214542b189211616315c2188c3d01722822490c51b0a3210e42168b05186202e44fe45638f6a146c28b85190ac62484216850318a9248628b85190a2a318c62b8505085e30f463485df18c9158e3da8293064237e42b181d50a361464216821b1862259c0e747b58642100428d85170a3214543da8c15182e303c21a8c0313c602e457587db8a06063410d81ce8f6b0c841498d0f08021ed43ed8df9033e105457347db8f6a0c841498d0f0802146c3ed89271242343c573813510ae29e2493c091086a2ba409a8a7a9243145c49080b90fb2)) (q (ReplayFast.packedGroup 6 0x40473041c184e2491c0088059223a41bc40188811cb23b1c2ed8a52836301dc401898f110225ec888870726f90696322862700521c2c04282e305ca3ebc807823b0be645749a782b7034a4aa4315802304fe3b920d2ce4927dd021601480851e52069465191e8834b021401482e527f2498425a891e810b189c11d80290be61c2c35581c121ce0a1c1718085061e0b4418681b50dc6074403180450059021638582b71cc213a48a89247051609c2014c0850d6200a2042c08503130b940ea40858c4e08ec04291a7199a02945bb911f05820a8c13c8557269e09c42d98446810b498431382e527f20214052934904fe0054151831905b1021678c92610c4e487c0429150805345740d286ab050e487c17182c10362062410a81cd1dca191490f82c105c64d3c6e182a32552189c16c80150046007414285430cca442c2d18028839b1914172900f0c4e1aac143823b269e469c9ea82791b862df465588ec8363189c17186ab034a08ec65184e90362454416c882b04f2011468d901e836308ec4c3830d061e03940da82a501da0fec5d24189a43e0b0417181a505ca4d3c0e6900f257e4b1c0c48cbb256e370c8d18ffb21e6407a0d2c6270db206940ce8d0b0581069615e801f0be5067e88e80151b59067614d814d11d1063615393e2830f369c23b8eed064d000e00183728257000c3fa411d80061aa208dc00324d5043600181e48217000c36941098c82192447941018b82359a075c36f05ed038e1b788fc818f1c2448c406580ca4a7a062c74f1bee25445eb89d32542106c3f381df24f5030661489e715de2f44051c6fb013f256c0ef8916813340b461484fd15dd01b615e8901014a13a488f8e0103a1002e2b786bd0aad000e03684770006038c04c800b1afa379a005c0a301c6002c64b8109003e061c022806d026209a41378d451bfe186c3aa8775013e22ac952400b814601b401980c11a8a002c9bf40c181460674036816901d6028c09880e30132146c0808d45009a0ba406080c51bda107c063809114f50406928800b814601b40b4803301d6146c28b87550eb61dd4399868b00fe35b40058e851bda17241f840eb814601b41eb8c9708c237cc54680e3018203146f6841f22e612fc3e140c180da05a428c851501821f02062c06d02d2146c28b85190a2a17241f8800b128e1cc4060c7d7096219bc6db40a381c6030404c406d8006038c04c806d0146343c68a80c18aea0f3c3bb40a380da038c05181b9018241949f340c181c606e406280990202038c0dc80912449028e03680c501c60304048801f014603ac0d680bf11dd03ae03680c10122007c071804b0146233423640a381c6026405080a30bd20b949368d7d013e37cc0d28da28183038c04c80eb014a4f9c0e280c10b7e478c2e640eb818a0264075810187760264071804b283a37cc1728da31b6e0314071804b0236187c22587d30ef60b2c17d811d258635b2075c0c501c6037e0e288a70215031600183b7013101b6075810101c6026431291b701be01b406281e9121d01b607180990c4a46dc06f801f0246012c00180a1005a01b4237818d1c25031607180990c4a46dc06f810d03e2028c062410d81c6026431291b701be16fc025800303fe123c2f4815f091a1e142ff8d4b038a36441448dd681bf048c0258091283a419c0d681b91e3a037c0af81fe8203038c08780eb0256321408084d7021a23943dd88ce8257038c0018d15030e01a41eb8045003e03ac04c85190a2a040409584c1127204fc60b8de1084e1ef2075c0eb08ba347a0c3c3d700d2271209bc56f0b163242075c0e308ba11bc0fa8e32806f024443040038a3203ac01b81370362000c65285a91c71000e0018137006e061c2af819e830f000c0ee81b1026e00dc0c383b107c611dc13341dd820204da001c0990c4a038c02591b703ba419ca11941d05da0bac0d6800311961d1ca53400381c600dc0d8818708be04dc0538c67000507761d880990c4a46dc94c86df01224bd401b818703620f8c07181411022130430984d2836300dc07181dd0362042469580eb1c7204dc430942308de39020eec137076644e43fc858101d607749a38dc083bb038c0848137076644e43fc8581268e06c409b80e30992367c68241b188ee04de01b818701c637fc1d987b30f7e027c09b911f192d04de0c380e3006e37fc1d987b30f7e03ac6f9809f0362063409b8d0e8363061c01b8dff1bf206c464b847308e2343a0d8c187006e37fc1d980e30f661efc04f911e800706c43d987bf0a36145c001853307d106c62378e24806f09bc01b410d81c634640958d24806f061c07580e3006e37cc64b805f196a1ee43d987350f7e027c0868df903c60636a118091294904360c380e3196a1ecc3df809f01c611cc08794a71a1d00de075818d006e11bc15f4037831a159401b80eb0762038c04c8cb522721e94405840f036208dc0868e211c6611dc05392ab1e62347ca52843b0096024421c889f0be904360d8858d046e017c04c856f01c618942ab8477021a04ac6e8942304c205944a78d4e821b0264312823701c6389469280a70ba6012c8db92f5294e113c265810d0ea106c665a87b90e6a038c0d881dd02560d4a0eeccb50f721cd46b88e6f1b7906c665a87b90e6a03ac1da40378b3606c40ee8405081e159401b43b59ae6) (q (ReplayFast.packedGroup 6 0xc162a8858f07c5052e01c80331ca9046604a8612821b0b04132885a81eb47ac24588a281e7338c92786c4819b196c249409d9b7e1d84424404f873219a42b94007809e3db42258007009e03347b6404f800e013c755809d01e602947ac810f26c20a3c7b5409d800e027479e40f3809e2264755409d821e4d84203404f809e399c134844c809f013c7ba8413007a15941c88d0122920a5c3d287ad1e7a445c39a840d04ba03d40798f4d045e160c7e1805d26564ccc6d8807f0296193c14d840104e639cc8c28f6f0ed61dbc04e877f021a1c7c08c8304880302d489b404f852e1002003c04f1d56001c14c8f6a800f013c755845f1eda00f4227846d1eea1eac3d387fb0aca0d1c12e8f4d0b06169c334800688db09ac227445f97e6113e0278eab089b0a5c79e404f9ee6013c2378f6c809f043c02793491eb20a34225cbf31e791076053804f2269103612e93771e99101e14a8f6a880309ac79e43f1a69212121e6c2b3248d033614a8297051a3dac7558f59009e0332015c02b04650ed61b28964869b19cc2e7800a83272b340c98ce30aae09f492743179e8a0f342c9863286170d341f741d586de16b44a1402986de00a4322867d00521914949402986de00a2061c3dd212900a69a781d5243e0ed4061830b05821c2c930801f292600a4324831504aa3072185d2611b9e3c649ae919b03d207e487f85ff27f107560ea83b481870ed49a780c303ab1414954415d8d561ac414340c386de229c10b936f2926498432093f102ba0c6418b82e503aa2474061830a82bb229c0ae8f2e87d3094c24b43b5a43e4d3c1f881db056e0ed41f48a2a87e34d3c6da43e9a43e4d3c4bd82bd1af6263c05d80d525061cf43f4937d078b13b468443b592e64c7451c43898bc6076a1bcc18104ea12da0c2c61505a1003615d8554800706141bc8ae7030a000c57e8389001a12bc5134389830a199c1da8185000612bc57e4003830a000c3338389076b0ed45134389895a0612001c43715b60fa4006898b030a1c04513832307121e7c3e589a9085a2bdc06b84831126225c57f83c50bda484c9ad8d7f04ee17242ce859f07624c1c04e90b30f66449c56487bf0a6e1a2400143e988722bf4048945a87771a6c8c84185830a516c58085b516020eec56d8715043e0acc57380950b86218c309919110290eee58083f115fe061429283bb07d10fc65808711030a18543f983e9893a2be21e2c9a915fe1c144418af6830b2bf45808ae70b86061451387130fe6128457c4185830a10dc57343c38122110c1dbc0950a9a026c2e18c7123de478c2b683e2830b2bfc0c285e1160506160c2809101962b9c04a85c312c2428480f8ee4830b41dc04889a90442362415d82b3068e2bfc55e85e116060d8442e8ad1030a2bea1dacb0115ce087c04a916706f3127c57c400d95b60034580865728f60de2006cadb001a12a457e400d844200340ab889510ae468402383b5063e2b247a292e30f5e09545c690b3012a4e8c95c80ab01ce065441880b2876b468403b809113520ed457b842d15cd0de657f83bb06f20eda1ddc157012226a444783b115fa0eec57b8a9f15cd0eee107870501ae17b46bf9165083a1f342cd87a128ba1a9c7b08b0286f3195c048822106f21fac22143798e2608847de842d07860de21dbc38320ed0ed610780d7110620b442986c70e722c043e29263111d0ece5ff8d9a874f02e413b437383ce20ca1a9d08d187e12746254327864e118423b8e9e864f39ac22e8e6c8473087c0aa8176819f08e421a80ce861f043c1358ee484730ae4087826b1bc210842128d6704de10d42fd809104720c9c4a28d27061e189478f94dd0a690c9ea098d47149643d2187c5fb0dc2349c4a289290c4a4cda11cc23910ee37640b6886a819f0ad408782bd280e161c15c80cf04de37841d3830f064e378437082bd269e18142e88c092576303459e8ba3289e2f22193d34f1cb243d40b68728861f043c15e826b0b0e18142e88ee51bc2044c15e85870c0a1744a0482b91876519c69386b70a220b7c67f430da9ba18948fe406d856e185415e84e90ef201b4168d2b504e101b615e8615065a4d2c32a806d0cfa007c45f88e68597013c89088f8857f01ac94441b58e0209da077d233090d03261688437085e0f3c1eb82bf057a07440bc91eb0192004c05080a7296a0adc451848d198e2e24965830c81930af4065842f079e0f5c0e891eb07aa47b41688179086e0afc15e80c9009a185c15b88a301de122c2468b89036a0b2c186cc6714550b4621783cf07ae0af402581d101920af406591eb03721b8c24682b711450afe30a871105a20afc16883d5085e417c9a542d1857a13a2165c5cf1d690afe9a586df0cae3362145d3050cf90a2672782951ca9018e031842a84cf2d0c41789e6812f004c00d80ab012d07be143893b1779057e1e28dfd083e004400e815f1bc202bc29681ee84c30bd41b1862a8477493493790c5142d08de18881fe83cb24ec268844d1279078e110887e83bb029495241cd8c8646947f741c184e60a3444641b19f121054757409381260f8c0898105086202fc7df81fe834b1984758418986de00a2080c2a504fd00a63248028810b184414340298c8a4d3c014870b010a062435582e5201e3ebc90f82e3034a469c3db82cf1b86135c15b81b10382) (ReplayFast.packedGroup 6 0x170c67445a7a6d206722d1c583250d167e0a088428b3b330c2cac6450815163e49a864528e116360a091ba8017002c33a8dfa815302a4058842a818b23ac04c80c1018a208c56c457f8afe3adc78b45879ac6184c42041e1888e38a40f0457f9d6e32a20eec10703b90dd64bd8ac503b6263c1ba837c8a3b352423b8ee689ef032c274813f13890f3627b83cc84af004400d8257125913ae50d8a03137e26bc27589d086e7481458b849d161d08e634a86991bb902ce10f82391aea1c6c02782bb05662144048809b088605e41b9851d003e3f14512813f02ee054448180b307ea108431593730a2115f67db829710e9018e73993fb00c515b64ab89528ad3024415e838987122202297c22110b913fe27f895e898b53b45d6412f80ae04ba1c5c38b0581123e7b2848f1c35013e113871b191235bc113871b19122fcc134826b0572089c38d852f2312491415d836906d60ba433e8511104e12fc2628123009e1c9a262c5c514b6131400141e38c26455c0f1456584d203aa2b1c13f091202545e8425f8282097a2aac90b0aa9157e2c18721250d15566898e5c8aa3008c83d454f8c4e34ea2a4c575214d151e3238e5b04b513762a58d9d0b9d00160028f1683a73b540e98ef088fb1c1c23e44d582a615a2261c55d1e4d09b632a8d3c845f08bc1364025804a13721e9c09109a9049e1518cea8107049c04143678026130a0e7c367039d07be2a481ee87230f4c1c841018152040229bc201153914ce0f38e808a3725fc2ab4519a30e288228bc0251af114566cb8286822f045c0ff450587062e6226fc01f1079137600d86ea89ab07ac46e44cf8ade346a246c2cf0625020e2468bed0105132e6b1921103a1131605b89f70bc227ea229c0bb017a26c220dc0d51f0d0f3620d92a103be153c3f343218df250fa106c20d00050a0e0678442841b13f4623412383862a448a58a790506083453481c315221c1421684391512048c4ca420d85722654190820d151d0c860e1921f00060ae44ca8a9123120d841598a59164628f2106c21103862a441598a3d243e499400191831646135c10642839bca28aa12cc36b231108366668a58839f467415e81891e35070e53c86e5086e29e2091c0d70bc2256c54a934f000502060b480068093005c02481c3145501260e182bb056e012415e8017039e025404d8119030a04c48f191f30c22185c21785390a760834001808106a6482482a90b32982055c380825b0246006c1fe8d0309ae37a41a392410979083610a90f90c8d07962298e0a8387070c21b81cfa582425a0e1c017086e2b2a0adc0531a510126024815b002e0f3ca4784331a8d056e13187d502f102064fc8be318962d3c05b870706aa2aba024c185009252aa00bc2cb1ad6131433e8575224a004c0088017235a067c5f98439003e482c4988b270e2610b48c883dd079a0204a3381e7100220a480f8258810335ac262867d23c62fcc8398017085a1c4c8d68b2716d615d48928013002a14b404082ef07ba05e49059005087210dc0ad92350385056e6b584c50cfa478c5f99073002e10b438991ad164e2dac2ba912500260054296808105de482c21c801f0caa14440ad875f015e22220add07312f20dc2040c62b06424afc01cc9790a21005e26280810072231400b40399ad6131404083cf210e120c33e8575224a004c8f18bf300720f74078827102b6150c141881e82b709c415a90dc810335ac262867d23c60f740bc8534802f35ac262867d23c60f740bc85351ad613145b584450cfa15d48928017002600445f983dd23c605e483983cf0cce421c32b80810fe60c340f881e903f21bcc38a9083041a056c0f281cf0afa000c70d84cb09be2e2c29487ef0f42485c2558a688997427444d86ed1d1913267288dd902ce3522262cd67299219f21e6c3cd04e10a2614482971a45130e01180a51091130606a9279104a1ce4363920e897711dc00344b7808a0774660883500b512c606a820f0e0a517425d87970b3645b42a38270892f441490390c0891f13ec7dc425999ea09c20f7c5390a8609648c04065884207ba01dc16f00c900e6725803921c60f7c01d8e4b00720a2c871403b9c9600e41ee90e2807300ec76180391e810de68b6878d06f1122e11e91ff0916399c087890108ee3a2a245c23d23fe0a54a708e88872f0a1c8c88c8f0cf50c966f78dd9064a0ba41738d5a864b37646f7832505d232ba192cdd91bde0c9412e82e704d6408400382911cfe20ec81a432584d23762184c6452526250a161d0b110dd016e45391cb014a06b40dc88b7005a213c1528334800b3c542ae8efb0c6a23840028ec105e20b0c2458e5502da321c01a86ed25ca0e5c3ad87590eae19442bf805b0e661e1c3fd8001064a4514107830925e2481a245c47525823c2a002c005091e143c77d8f150aba00cc24540059df60b8477884971caa0014896449785c2125c78583dd2179125e17684dc891f09a472a448b8b5644b2243c6e70b2a10aa238d45f052a3932236c0871161117e8c4871916d1018e0348062889f17bc06a910724660a7a226c179114e210c02288aa800b05b433682fb064a1e0c3c487730e66001471a444b9e66387a08dc183016e046a206c80f0e9e2b7a203c0c907c50e9621683a48803060c48b43998a86389a0e7cf0f039d0e461d685391ac5)))) (q (q (ReplayFast.packedGroup 6 0xfb2141c26b03fa0f6c7e4846f1f9d073621c842d05060b940e681c721a2058a0e6d34f237a2db431d83f91d8d033e11c826b03fa0f6c0af88a700ca015c30a81370ade099400580cf039a2e7c161934f085a086c1418123028a24bc5b685d30f16006c27483fd1d8d0b0e032800b02be07f41ed823904d6033c0e68b9f0586071c02583eb1fc6048a161c26b02be019402b861500163b9440182a700521c7465841cd821e10c4091862b1d8d033e0fe85b304d60f6c0af88a700ae185409b800b0ade07340878439019e048c2a58ec7239a3b920e6c15f03fa0c3411c826b07b6002c0e693e705850c3613581fd07b6057c032800b00ae15bc18e8d6923a1073611c81fd02be229c02b8615026e033c02b861504ca01945cf80e5244a09ac0af81370016166c17285f5103a4b8c40181cd06e90b0e459870d085a0fec6058ec7024508e611c81fd07b609ac25d8fc88473057c135823905de057c02b856f04d640dc0fe83db114e185409b82650a7e4e8c41c9119241a22cc2eb80ce8473002c0af80570ade09ac81b81fd07b6019430a826526e60e2497184551e8d07f60fe80570c2a15bc6cc85891c06057c09b800b0c1e306c45991fc83fb015c00592ce837735ec0dd81fd1dba1c8a0fec1bb0e464d6c367860d18bd06ee5f38a7117ee2dd45c985cf100e4b4a0afc00b00ae057c515861502be015c0058a3082bf0bac135800b00ae185409b856f04ca057c97182c303760f6c21c842d003e032c0fe812304723c7c3af851c858715bc02b861502be04dc9a7860f05074d3c21c801f07d908e635b83ec83fb0194005826f00ae296c16181fc8377015c30a81ba82bf015c30a815f07b606ee3a6860e82bf015c2b782df00ca1854132815f003e2e7c0dd874d0d6e1acc35686410d8a434452e84dd033a17620ddc56f00ae18541328065001635a42e9838910b106de2f1888082bf185402b856f087236643a68e1e80cb0acc0af81b70e3601920dbc1b7057218540af801f00ae04dc2b783ec82c7328c2748163121d057e00580570c2a04dc15c826b0566057c90f80cb06d646cc8c481e903d611142fa8499092a4a6c24341b780ae002c2fa415f82be0dac0af921f0572032c0db80570c2a0acc135801f026e46cc8c481eb088a033c94d8352836f15bc02b861504ca0ae400f813700160e648c082df2312504a0afc56f00ae09942e940e982da0a22067c057001615bc3628625182617d2032c61500ae15bc32585b7085a25fa02bc6150b6209ac33a800b00ca007c06781a700ae0bac0af9479027a05145cf80e90219057e3b68ee480af170c032844700ae09bc1358065019e057c8c492450991057e2e1861e819f019400f85d50b6219d4339904b072d01962d880cf04d6019417585fa825f39440b68dd8819f170c3398675019e0e5a032c0570b6209ac137810f191e132202bc00b0b86015c03282b902be191409785e114ed04be322812f1b95057e5398645156a04be1ab915509e6048a032c0570a4a170c22340578b860c3c02b80650572111a032c5c300160c3c02b8aad10fa0d1c2d8826b04de19cc2b78a7100ca0ad40678a4108761a0c1dd92af14bd01965568a7110fa266c2588a4108b2133a02bc5b104de19cc2b7805700ca043c9229243003e0b04a33845901c2057a032c05700ca04ba0afc1e7111104be2e186730cea3b7c22182830d6e0ae41d540658b6219d40058435003e048c6b580651e3e10841a640658d6e144411c83010875015e2e186750c8a39c496f821b05be0bac0db81cb00ca10d400f805680cb1ca4221405784d6170c6b3826f00ae19cc13283150b62002c0328c8f02be109c64e8dd503fd01966b386730cea15bc1869457025e07fc0dd8065060210aa187c3f5114e46242d885c3034e1754187861f8582190c22145fb821e3b92267c5e115610fd60058aad0bc2191455843538bf643ba0fec0810b99063608790f480eb15b47038122804b03b4877400b84d6477c012800b0c2a01d4a0193d080eb0094005807507321a3c21d4075801618540128091003e133c8e48446801709bc8ab8613004a024430a82650b6e01d400586e10b620b9400f82eb06822e7c0c6885b034d002e13786150b6e16c48ab8091003e002c647810d02f201d6175845e804b0f6c03a809b004a170c137916924da087c08c85b305660504048801f0ade472c73981fd07ea187c6ba83528c3f050417588370a210fd678f82eb129614ac1c74075813600942e181190ade01d40a083f505d646242898fd880eb44ec012c0250c82026c0a1813b04de455c048801f0d8a09945cf80e5119a01d4016402581360bac2b7809b0b8604640a0802507eb135c3258d690c461344106cb130419009604d85c30c3e099413781650c4e026c2e1826f0282024400f856f028635a42898221124a144408c85b30122007c2b781fd004a0fd4315c75f1dc9189e74a901703f63f7230fc119028215bc3258ce31599116631e819d08b1186e38b91c486972c5c6258bbf069622d2306c671103232321f6cd6907d917fe2ff89a08c0b0a5473c45ff942e12bc50e45f3a6fe1d6c39981fb0c1240722f7ceed0a1d173e2f685ce8ba7350432e45d1a4c212d22e7c6fd0c191736135848b9cea122c70a45c58c8a41b22e0c347231116b637c84f3221d16ae1bc87968b53) (ReplayFast.packedGroup 6 0x25ac05b8c92846b080c1078ad8842f16042c1901c83af035406b8b3e83573f146e6418d803e032c4e283d31b99044e4c7888112f611f48884111918247aa087d01f2501041608785c30209043e08285490cf90416082867d257a15d41d68178820b15c40eb817907be0a2a078cb9717560c7c5b2409391c6415a03ad2e308aa4a748d84067824604d40014017802e01d404892cf0472024400b8d2d00ea1b2a00bc0170b860d0200bc4310472005c03a80910572043c0828113056a0d2c12e823503561d7c049818d10060d9447b806702c20eba049c4310ebe044400b8239012601d404880f10ad228ac78f85731cb23b1c5718a530a164f9c82c827e83570d2c11a825d0226041408782b900ea024410b856904a628ac11a8569086208e40d58017022203c47728e511dce382c18b8ec7046e103c1ba4237815e08dc42543179dca2b8c8a18d4911220b7418b434b846a0ae403a8091069644342b4434b821e0c9415a801700ea0244739818d145508d65b582388127024404980290e52024404980290469024e0498217821e0c92049c2b5002e024c1358e73031a043c08880910246085c52d82970f91085e03a82b9021e024c13580171ce60634401853319be0d8c0058091039228ac63884d31b29024e15a810f042e024c5a583410cfa0bb44014093856a041410b807506de0d8c47b834b056a0a042a18533002e01d4088867d05d209c4033816101260d4a1bacecb08263f9a0ccc2f5265e360c0cc435381220af4545854086970af439488f10ef9005e00b834180ea024415e8dc6802f005c6b5867c861f42ac85240178472191400b809100ea0af4518401780ea024400b8a2a84731ca411ac075057a12ac9684075857210e408782b500ea2cf421a8c0101ba0af46048bc9012220349a7800324960d543cb916d06f2366c5d18273064a0ed49c4407580ea10e411a82bd0bc64e7211ac091057a178c541407580ea10e415c8091057a033c2f19386819f2c9c32c800b25c101d603a810f086a033c87a82258ebe3762067cd6b047219f203ac34b068214ac11a830f00ea14e42a1865503ee033c33f40758a5610e402a8235056a043c11282b9086a044404882bd04d646b433e8b270aee0bb428d882905d20b8c5b5893300ea2d2c8659062861f0d4c1a583410a5610e411282b9086a024415e830f10ba09ac59393870bbe2a1a1a9c34b068214ac21c8055021e089421a809121ea0c3c25f826b0cfa0bb442c434b8872015415c810f086a02441a58a4b069b43d43af8324869710e421a8e3121661ad21a0c439021e0444112946700aa15545e0809104d6434c0b6866f15090c3e6f880af07f650ec71e81ff0036008c28a430d87b21d8a161c763052e4092141c8c9118d08e621c94c883fb07148c441fb828200a2083c107096d073630a84068377238c7a084791fd5057e401866f08e104de17b82f506ba32fa086c091003e03b451a91da815705c40238091003e02ac21188b0819b22a405c850715b1019630b871c80af175c42d40438396071c177400b8ade002c02b861504ca04dc137806502be229c0fe83db019a033c08692e307da06ec0ed898f00521e440e6804308ee11bc5248cf721621d6c39981fb1c6a3cec7a993e91db107ee5d686a3080a1ce44bd87c5085a48041be41cd847a07343028e8e839b00d411c41bb8ade015c0af88a7021a185409b83ed019e0334032800b04de09942cd85cd0ace07ec01a864125c6120c31a84bb08de0b940dd845d238240340e690908377229c45994cf1af64df49c0850510461c8c3cf81bb0d9e17ac3a48e231b661834787834b142908e60b685f283f7043424180cd03fa0f6c13780570c2a04dc13285cd0ace40248428035039b31d411f410d83fa002c02b85f5085a019453686150b36043410581cd02da2fbc25684a10e4617b462c41cd821a07f400580570bea10b40328a6d019e09bc30a859b0b9a0c8c5f784a118b246fc506410d83fa002c02b85f5085a019453680cf0c2a166c08681cd03f646fc550849f156507ee4cc899e839b2a5c24f8a9a821b03340fe83db00ae185409b826503f600d4086805f129e17ca086d01d08ee11747a9926d2045033e0fe800b00ae10e42fa805704ca4b8c08780cd047a057c0328569100503360fe83db00ca015c132800b04d60c3497180cd019e10e42b48ebf0aa628aa067c1cd019a0c34067823904d607f41ed815f114e09bc02b8615026e15bc1f68641021a35441618282821b073418681fd02be229c03280570c2a04dc2b783bf182612548e681f902190a0e0e6805704ca0c34971823900ca002c6a8888105050736066856f00ae08e413581fd07b6057c0058ec7039a4bd46b488b31455073606681fd07b608e41358ec700ae185418681cd02be019409b82e5092a07c424986df06822b4c8e840cd861a073411c815f114e015c30a8137001615bc087804b0ec22044a0e80cc861b0734067823904d607f41ed800b04de015c9f4863b0bf205b42a98ebe858717e40b68bc0839b08e413581fd07b6057c00580570c2a04dc2b78265039a17d4186826b03fa0f6c02b8615026e099424182c31f923e847e5851f1d7d0b0e2b780570c2a057c453813700160b0a186c56f0016015c30a8265026e057c0fe83db047209ac0e688a7038e17d414182c38052)) (q (ReplayFast.packedGroup 6 0x2ac031803b043e04e201dc0391bc217dc05582bd003e02c401d808d01ce02a446681768077018c01d40b180c600ec055808d00c602ac01c82bd003e039c0cc83910996150c0d081f103f223340cb80b121e9068641893788333215405541978bd2334209cc0ab010e00ec7e28039057a007c6778dcd01ce02ac046808700720af400f92c1018a2c8496482b701b2200c73986ad0d6e0d9487a89831b2900ee05582bd007605c48fa813900d2039c41884de82730af48fa80ab02e20af401d80470072007c0738831001e154467740e7a5923762055c039259e185401c8a5680c7185400cd2c10156018c01c8711057a38a46f0934b0cfa196491e80191f8a10ac0cb9141042a32ec1498139057a167401c801f0a1236cc00740198cfa230c0a0926d003102ae0318039057a38a46f0801f269648f40cc8087015610ac0738f0c83334d2c91e8039057a1c447148de100c63f14215919104da19f400f853f03320fcc0d34199a69619f431088c308a1065e28584bf00334644388826d0cfa0af400f850b10ca0064289406380da09a433e80631cca1472031c2bd007201b49a282b711862e849a5923d0cfa18846c28e291bc239cc13f80631e3e10ac94f81f303d64afc8d8894a81df0af49b2927480734b0401c40d983320bda01cc61504d20adc06c8197057a10dc27b861101de10cc15d8717003e01e4196867f118619f48c8826d0ca606840ec808d0442186c82e8087030628d4011816f00720b645b593fc8073008c13e80190071076615e83c900f24d146c2827f0c8a25e40f68490834304fc10d9345198a36149ef8df50d49065e077843705761c5c03c831b0cfd036615e843709ee185413482b708661d7c0cb80d9012e147206cc67d065a0af438b843708661d7c27b82bb003e37d41fd81831ce2361406c8cff1dca2dac1b84197886e03bc15d807883070234110846c81df10dc21982bb057a01dc13482b709ee0af411290f513be30045e48b3d1bb21e8c13980ee82c3041c138414d895a048a085cc09184a02444528af1228216745d4830b1859004e1aa940b012227a405c8aaf168a0e0c009809113d2502c08581df09f6245a085c091021627a2099c0b924e1042e1d38c0881e3362415982bb068e13f40cd835d01e206042f08c8308362d12078c5e11751033648d82e107d1004e00980cc81c7090c170918080270a6c00940d192360b6c1f44013829a027c00990fb1835004e126815902aa3fc411086e701a2004c418919881a33fc4373824d02aa12348ec8159001e288c4b682e1050a0e6413840cd813e43ec6774079819a034403c82b716822d1a03cc0d100f20adc5a140d181c601e443d809f01a20554066860712560354078820f12b604cc03b8087011a441c39e879d220a0d1c0858141058a22aa099c0e300f221ec06a80cd01a2027c0aa80f112b64fbc085caf315d6128c57740f197aa2f342518bd081c701e406682bd1ed101e604f80d102aa0af409f8433056e03c403c89d313d6269c4f08701040a0d5406e85f1220a1e5c8b683790542272c122848c80f304fc0b287df027e1854219810b046a4b2406a8e31057a181c17c80fd0e7245b4099829f04e60914065889100f2038a085c0d50d8e17c4085413381aa0a848eb86c702172f2c4ad8ae881e326dc5998b4715762cfc5bc870106aa217a068c0cd01a203348cb82bd1aca083c9c4809f056e237c17c843319f617c406a8615057a181c05d92490e7245b43e28813053e48b412280610b0a092c13991170ff24b24071c27109ee22bc6e48e0a81a32f5453384a71799033606680d108664b3a068cf97013d033604f92e304aa198c0668433279503068aa80c0819b038c068809f057a033433192e30c2a43a485987af1f2e109420f94492592185c0f087411e3e2574531887881c7027c06694b481a32c8404f40cda5c605840a08c7e81472b3c6138bab13d62d1c57992ad01aa16aa04fc0a30216292c048809f0a0e05041b781790aca09a40c482ee813f04cc52580911152042c0c180a301c61404525810b0336024452680cd01a2308c09988a906aa027c1f381a081c704cc051810b1496024445480e30a0e065c1a3836522aa03c4450809f19f20686a0584330745065e0998a4b0146038c0488a4d019a042c28380cb06aa3c4a0c1c87b013d04ce051810b1496135c09980e30a0d04ce27d8a4c8147042c83f81330a0e13f483f8a4b012222a408581330146141a099ca4b027e22840858a4d02570d5c1f7410b82162ccc15b812b17a5042e0998a4b012222a406a8bd515b208dc085887b114213c4a79410b949602445ea88a902562f4c11b82350866042c5e78a4d023b2f2c87292568217042c2978a4a82172b645258091115208d40958bd301aa2f545b7864f18a641fc37a818317a210cc5e585f102162f3c526863909fa033408e80fd172e1ce434e819722da1f1414f925504e60f941a18345132648a442b845483072b6483f8a4b01220f34454413394963e442b1410b8d0a060c085412b8bc62932085c0d5021604ac3b882ff1025034618f80d1068e02441aa834906ae2b1c5b2907f0282167c34992bb233a2ddc0c4932e81a30c7c46a88d70e020244454820f02ca4414412879f03be034406987490e7e03ec00481d9026612a44504133827e2b1c09981a0846f) (q (ReplayFast.packedGroup 6 0x3a3a048c00b1d320e8423a8e8e8027006400940598ab6489c3d387fb052e01647448e771c1a097473d405982ca05e414b84130ab610f402e80591f460bb423a901a80b309740b28297007a489c3d687350c12028c2ad8413087a01643d387fb0f4a445c0488fd7016245142cb825b0c0e453c88d40a384ba3f1a04cc019101901e60ae86911e3d01bea5a8027039e0adc984806f03964b240e3817900521212037c2bd09c6032c96485d11e521a4c15b8d8f004e04e4242406b82aa009c9f74019a592006200ecedb052e3e9200cc099003a181c1ab806b086602ac00c81c307de2a0200cc0990d42006400e838300f20af40358433018a0504057406b813200741c186fb0d420af46f082b700de075c4ad925f000604fc035406f8d4201ba04cc019003a0e0c03c82bd013210cc15b80a301820f2407889df13d627844db89a70e0203741aa8d5507361e5c4f2837911660d944e540f1841e075c13b80fd0e021cf4579879d28a5030604c80a3056e006400e82bd122a27b46178af5169202dc3808aae81470adc2198019003a0e0c03c82bd269e27b46178c0d03ae1c0405d82768133006400e838300f20af405186d70dbe0adc0608099039e03c45d389e716860cbc60340c1856e006400e838310f601e415e80c5018203c641184d71e521ae417592cf015f00ec0bc40a3803200741c18079057a02bc06282b7003200741c1887b00f20af405180c195de279c05b82668147007415b8019057a184434084a9014502be15b8019003a0e0c03c8099096a073c1b782810909026600c801d070601e430a8c2f18522e1c8a98141042a1e6c01d913d02e61dfc1388b8502920914183401d803a0aec5eb85e7179101be4ef85e713d9007615d82bd13a60adc599801d08664d3c5e58ad912d608d45e480cb023a49c427d8bcf0e7214048b68d9b2592070200ec0191f222f4200cc2bd057603c400e801913a62f445e480d5042202ec2d68bd7093a34b45e64019857a0aec00e86150b2a01bc03692c9003202641a38977065a200c1ab8a8681330af415d801d0c2a1654037806d01e2026426b825f14ad02666dc915513ce341c614406f8132030200ec5950e22185400e867e80d7181c6068bc90156070a00ec039030a102ca648615235a10cc15d82b70e221b7c37386550cb24b24036924720de006c00e806f00d63284083852d0c8e02bc2a38059057a2c4442c8f47064e176c14b8a530921041e15e938f28ce0f240f38c950921030647580c081e30adc0788595169103c615e82b7136e0aec599820f110a0d5c3cf873f167a02ec1f79271168610cc59f40ab80260d5c15e82b7015603c41f789e71a0e2d0a078c3570706301c2778db88157004c15b820b04f61e5c8b681650866179c59e8c0123ae091430a80ab05a1004e00988048173002c8d6401381e2042c9a7890717a602e45418af10402004c60484fb017a4ebc3a28799070a4e1c32c85c681e3096408540b98026042c3898091293a088408280b91b12013c089924501e230b428086b708520b0a078c013021602e409f8af1012203c44f440b98216004c09f8af1012227a45e980b9185a041c90b879f09fe302205cc10b027e2bc404889e90026527408282210e2614046048c21017234b460c8429089234d43b189070d6e3c42085cc25032e3094009810b0226127460c41138e2a081a085c01302162f4a009c18d03422bc40898bd300263022089cc2b0332044c12c8c2c834330ac0c6813f033312a4612419789562a0a0c6d39d150505867598f0502ce397209cc02903f6470a08bc017088d044e2f38c08820f0d1c6c4835881df002c13840e7822e0b3c39240d989f20bda019c033299200cca2482f680674b0473b83db00be156c0198ec100620f3c7eb83cb1f8d02c614d829126663ea41518fa280670f6c02f855b079e3f5c6be8fb300be4b0473b80b10a1e00cc27340b18f6235f47d98fe100be4b0473b8fc7155200ac24191b71fb5017e84080a90a1e017c23b90a880bf017c02a805f0152532417b405fa5823a5c1e790af00be02a4287941b17e63f7a054c0b11d2e02a412e901900ba005c2df8f1501b242a4209816d06fd03665f980a988e202a436140b1816209a469a847081634b048548047002e039c2df81c7217602c406c40e784d211c206cca491fbd02c696090a90822100c78a87dd216902a67ef81071d2e00d400b91cb00b606e40d680590ea240647ef8567210208fc054875520a2445c3b982fb048e0b2414d832b261102a62388017014a012c45b91cb037206b43a8816080b7012c02d40418c2e02ac1f080390fe614d2013c61501ce00ec15e801f0272098c97180a9004e00e403b8041005202c2020c2690076023c15e860701b24d2445f8485038a072c00383d707ba222c53281130082292447a8fd081b30adc13482bd003e00ec0738139015200e46ec88031ce60d8c140853b01de0adc1348dd910060d8c140836f04c6039c97180a916da0362077c0ef23e60e745154139828202240d540e7807602540734113a592473a073c0a9007217d2058c97b110213b408940a980721c440ea803b0b7a1fcc259808d861e179c29a403b8c2a0aec01d801900f1018e10f869e80770af401d80ab0072021c0468063117e4d840c692c114ca3342046c03b25920af402283f08077) (ReplayFast.packedGroup 6 0x43472980971c2a04360418ec51cea04340418ec529c247fa041c3a10105043614a803c812f0b9c14c803c810712ec74540698ea20eea01bc7050979003e0a19449001e4684110915702f6078c17c8037293a47141d38d750db2027c7b386e9010636ca01bc00f0442050c17c803700d2078ca2491a1013244ec42e8cd5013e211a034d15723420884389811b0cfa349c97086530c2a044c21583f7060d00de110800f02860be409f84472892468401b8713023619142888069022610cc0e84069860236ca01bc2eb05da003c09f8d350016078c309822104e2112c32382a31dc9003e11080470072003c2c884c70696044a007c087001e00e4089816f008e0884131810d0541003e00791c503e604fc0c1819522761442007c11f03e61b640a780370856025c0074037808e01a40c8814f075e107c295871b0e1a1bcc0bf8037026204fca24820d1e3e000c0788ad30a6e49cc882414f8072044a08dc5870b16164c33f40f181e22f8c224849f17b503c60788bc9089a10dc15040f188922f6c5e4844d1fea2dc40a7837701e20adc22a8bd90786035c091820917021134078934f0c8a3564001811b17b91156216844c889311342248be1086e2f22224c607089a11545f184490299115622686570a9a2f22224c6ef0891114e02481d0889b2f7c226905517c603c45ef8bc918e212cc3228003079a2f92226c4ab024511265e48095021611248d08bda88930edc24f8be2836306c42378a54876f10b41db44478022006c8c3822105f1111632280c6888702ec1a042ff8c8a1c2435c82ff0ced10ee05b8703034510e6516849d095628a21dfcfc5077d10d6134890c835f05040d74433856e1de21f8cb8f232504ce101813287db0fc41f6443182821132214c4e10971106e1ea8da487fb05048e140258c0600921f5c01507d5098613082f683270d1c0c943bf89aa0efa1edc87106a50de61a78378810b185c042430f861e203c1fe83da882b19bc02f441188be4b3a207c959005110367508a44881742e4337866d21bd0f7e1ef8003016e078205ec0bd0681068e0d181df29e502c612a80b124460a2a203c2b903fd007e300801e880700cc7ea41ed8bce07b2168c65705a1041608283e2843f087c04a916687fb083c0cf43d39e320f4a02dc05b031234d202dd19d1a69007e00f8b66802f005c02d40e3803e038a0c1c01f03050fee00b900287eb007c7d843f3802e17fa0b1c01702c5003e00f800e87e3007c2c743ed802e16721f5c01f0aa10f9e00b84ea87c3007c527438b802e0e2a1efc01708a50f6e00b840c83ef007c0fb409d802e0272079c01f01e5025e00b8096857f005c15f4193803e064a0c4c01703110f6600b8ac48557005c15543d3803e1662084c01f0211031e00f80c68793007c44443bf803e289203ec01700f900be00b802e8777007c78743af803e12021d6c01f0d890eae00b911a874f005c85143a3802e48d21cec01f1e190e6e00f849a8733005c91f4397803e44021c8c01722250e2600b90b6870b007c7714381803e22b21bfc0171af50dd600b8b248477005c11d4359802e14621a9c01f23010d3600b8b7e8697007c4aa4345802e0f221a0c0171de90cbe00f8d32865b007c4a4432b803e25f2193c01f1c7d0c7e00f88b08637005c4694301803e0c0218bc01f0b5d0c3e00b874e8617005c9044307803e2512163c017058d064600f819085ff007c49b42fb803e24ba17cc01f12490b6600b898e85a3007c9dc42cb803e2442164c01725d50b1600f85228583005c8ca42bd803e236a15cc01f11b10ad600f88ca8543005c1604229802e08a2149c017133900b600f802c8517005c4e74281803e155a13fc017134509f600b89c284db005c4dc4267802e26d212ac0171379094e00b8a068497005c4fe4247802e281211cc017140108de00b8996846b005c4eb4225802e2682111c0171429086e00b89b6842b005c9294207802e282a102c0171425080600b89ee83db005c4fa41e1802e27e20ecc01713e1075e00b89ba83ab005c4c641c3802e27020e0c017133506ae00b8a1c834f005c4d241a1802e26c20cfc0171359066600b8a18832f005c50d418d802e27da0b9c0171321055600b89d88293005c4ed4139802e26aa08ec0171365044e00b84428217005c2224107802e2732078c01713a9032e00b8a16818b005c50740c1802e277205cc01713f502c600b8a10815f005c4f9401f802e007a055c04b285d028e05c8302804717d460d8017085a18ec051802324da3d9c9b2834c8047001c42c8473097636b4a2b86252116005401185030c6e49a2051c57521ce478c5f9819f000e11847e682971e05024653e84151f3d01ee00b80470a3100f6051828901623a240558e770146395401e809100be097403d8e7a8157028c11e82888147028c30380130122017c0578e770ac2005c051860701923a442c085a50ffe1d7467b80c11d1d028e00b80cb0146071c28784791d3235f405540a3802e032c05181391d11028e051809100be1df43378e888183240472340af81822fcc05740c18fee3a4c20280b197e63a3a057ce8f002e16fc5c18e890122017c12e83811cf502ae23b8e8e8147199c048805f002e028c73b85bf009a0fac749825d059639ec7478b83080a168a051c23d00da391c1118091002e414a048c0911ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x5d4006866f030a012412280c101ae2d445a983ef16d62d52004d2c90c2a01ac45786070032053c000801d02ea0adc006828901624514337816d030a01243fe82450e660304069800900fd0306139820f01fa497c39c873d22da1fa414e83c5017b18a45b58b5c81634b24401406b8c0e006430a814f000202ec024406182ea378201dc0b500de01b40da940504ed006600c803b02ea0adc030806b0309021676382951c0d01ae07a811106760212030d2c9019200ec1e78175056e3b9477384750afa061416f811080770f5c01d404181ae03545a98b51095e28fa000c173000205d411c82b704aa01040cf801d00d6032c90b879f0e92185415d806123ae09146cd827306aa061401d80951a6a08ec05e81c1064a05ac0d4406b800205d411c82b704aa185415d801d008201846cd827319fa0a2c964806f06ca3b92030c19f06aa0c3c8b68797242e4414065870116d6088a020c001003a05d415b8041039e4d3c145823904aa0d24a2c8cfd07ca1da49ca878f016101060b980c1004e0184020879f0f9601ac3cb916d00020adc12a8cfd06c60a2a060c17504a6179c100406b80c200040ba92c9001a181c01e80c100d648b40b9823880d7000415b817304a901060ba801d0002047415b80e90082009c06e801d2592184430b827b02e60b1c0a093ef00d605447168260823b094c11c827b027e082c11b40e984aa09f409f827b0416075206ec607001a4b2401e80c1245a1f343b88190818325bc721840280c3000400e8357008305cc0654001803a05d415b92c900021f943f7916d0f420e1c9569153068e0d540208027030a0914030825323ae09f2030c06f02f5010608e813904fe01bc1d94001803a1c1c109852502ea14a426b80011bc208ec17f84a903c213d40d0400180c2007410987070a52135c0ba8001040208dc190825f00de094a000c52502ea37840138061003a0adc964800d0c0e010425185310ffa1ccc00080e901ba0e1c06092ac81d312cc0ea40dd832a1e5a020c02700c24b24006860700821ee489c87350ff20004298866f0915010615b8061004e03a400e800d01ba0104337915281d307542c681d681bb009c030801d04261c1c29484d7056e4b2400686070a6203743fe80410e660e1c95680010183060c1a3828880c3007410987070a52135c0ba82b72592003430384af094a14c43fc913900c2009c06080dd00820e1c956915303060d1c07440dd84da070c0eb832107da09f2060c201048e092c19083ed04a50186292823b00c24ab40608041040213d409c40c184da13d413f4061868e0d5418481a080831e7c3cb87cb22da48b48a391d6803b05d415d801d008200740ba82bb00c22fac15b8b35046a035407880bb17ce53dc39c916d0182073c5cd8275053e1b1c27694f281830aec0788175003a08d405d82b7166a03545f394f70e761d140308beb15ba13d439794f317361bfc1da8be880c30aec0ba82b7003a2cd411a80d501e202ec0308be7059216b2030c2bb02ea0074020c4371795007615d82b700c200740b98b36803b0adc15d806104ce03c4099873d0fd21cec3a287390f8a05d42928de1003a2aac2048418803b4b2430a82b70576099c05d821101ae16b459d806f115e00343038dc90ff21ff488b87332686030473980411b020074202811f1dad010603782b705764b24006804110060c243378b388083098c02040c184ce02ec7728283068e098c7288dd918c235240fd93b11571018609987390f8a45b415d80f102ea17c406e8cfd053e475c92b922d24aa09cc1f281731bc201840aa80c106ea02540e84061848a05cc15d80f12592185405d814900c234d4013827080c3018400685832592185430388af1b921fe489c849d07710526030800d0b064b243088617057618543038b9d17e248349a6922919fe490c09688af1b921fe489c83b909063282099c2bb01e2181c0a481a7017604cc9388209002610dc538856315bd069e15d815502e710dc00c4149857603c40ba85251bc20e7c060830f09660dfa060c2bb02e602540e887e50642030403781a70dfe37940a441a78a52135c27a825f034d074615b82bb04ce06568b68191a3ae09140c24173857612ac0b9418380de01b40d5417f852a3b0a0bdc1fb081d05d621780188083185402083e3023f0adc537404187ae10bc15b8cdf010a03d40c2403986aa03c2006c6070026003430a8039001a032408f4039885e15cc3af92c91c15003630a8175003202540918027007234d403b804102f60d040068f0682f7000c0bd82bb01e105ee25787071b420782020c175003202540204175a59205d4024861502f63b345248f2082f70adc0ba84530092185400c842f0c0e0a5c1488fb508e2337c04280f5029d05d600c80490399053e1f18012823f181c00986151a6a009c1f1841d0ae5046e138901f05420064217811b07c6184430b880301ea337c143411b84e2020c80f82a10032211475f8035045a0f3c3038f010b920e540418f070ab63bfc2c08dc90ff21ff489c87f10e664c1c11986190c12120c78191b71e5504366b590f51bb23afc0058f090ad6211476988030bba4cfc777861d021a35ac77e410d95aa33dc20d8755045e3bfa04bc097021a020c7b88175239d04361348082812f4b04041c0831d16025c5f98e74812f08f424540838106) (ReplayFast.packedGroup 6 0x191412c934f00ce008c0638645012200540118039013e1aac12c800d26e609a400583e900f10036167934f002a191402b86b700ce34d470391b900160032048c03904b20054280934f10ae019c04894d50c8a031e2f181cc8123015c048409f8072005402b864504b214b49a780e9021205746c3817700ce306c331809f012334d487a4039802a0964005803900c32fcc96086410c92015c1388061034d00e600a86b70a1e00e49a780571a6a294a03cc70d060a42fa01cc259269e00e2036c01500ae01b43e383a4802b1c348e2801500f20c2460d807901d2005436086490e1a1afc15e864124c222cc1e091fc80f3024400a86c10e1a49749308f1911664624184934f085a471469a80790299024600a86c10c921c3435f82bd231235aca6483cf02720f4a01cc0390005015669a8a92802b1c348e2801501b2031c04880150e1a0dac222805525c6040c08340c7812200541b582eb05ba474c18a80c700a9040e16f90d081230054386934f012234d45e080d99ad64b04081409180ce001c17589c905ce11940619448802b1c349a7816f002a10b48e282ff06d634d402a817123a6356457280910006048c25680d882e300649a78d3505d209940dd901f064901560db81cc802b05bc0ec870d0d721a3400a836b04ca04e40b8401580aa0ea4a2480151e4907660ec816f04721c343568521269e096c1518d35064908e638686ad0a4205bc0ec825b0566191404f41d9849e06ee1b581a682e31c341c0825d0af505be1268d75034d04e612881a6820f1ae43168462815f4d3c03e800301e200dc1818c7102de04e40ec8107015e481c9c8882082df02dc00989131a3900de01b812281b303c406b81e1110236ac565842d186d00de001813501e22b4c25680d703c22eec01b40ad81b21f8c17882210159053600180f1029a035c1ef8c45176e1c142728b90812f05d42f18be28127258c5288b94811309a401f83dd037500fe00c803f07ba19bc049403f87ba00fc16682690af60bd48f2821d011e098c9719119026e115c42681a6807f00fc1ee80932896098c40b401980ee025c1d08269003211d42378239108e3f4c84f823b011205c40b7839d10621b8c657423ba8460a5c784423980ee025c22e846f003209a404a82eb00ee025c1d088030472219c52494231f9908e603b8097080a07d41e89092829f03d405b814e846f4c7c1384061833a3ccc1518060844b089405b823683a3082c19181d0846f28cc2f08154844b08942f081a0846b07344bd879122d60b62119c17902860be2043c0110036021c17c422f8536069a116c317072d000600083fa842700041f3420f80020e2a106c001092d082e000877c8413000415542078002397a102c0010755080600083a283cf00041cc41dd80020e420edc001071107560008fa683a300045c041cf800234e20e6c00103b507060008726837b000445e41b580024e020d4c00125a1069e00082a083430004149419f800229820ccc0011785065e0008a42832b0004559419180022c520c6c00115590616000820683070004102417b80022b820bac00117f505ce0008bf482ab0004517415180022d7a0a7c001033105260008196827300040c6413380022cb208fc00118d504760008b588237000455f4117800231ca089c00118ed042e0008a7281ff000458640fd80022c7207ac001163503a6000811281bb000408b40db80022d3206bc001189d034e0008bb48193000455a40c180022ff205ec00118d902c60008c5080ff000463c407b80022f12037c00116c101a60008c7c80af1adc02b9189000201b403480570a0238f499d82b10541015e000806f00ae042c211841f022e002c034806d0d6e01ec15091f1056246d46e18271012a023c045822908fd01ee00086b7236607a43588d0b106e042c20f86450a1612fc7f2406f8002042c08b800b04d22fcc953405780021adc0f3810b1a6e01a42118057000246cc150406980021ac4355852107c201bc0c4934f02160fdc12e93731bd606f4034406f84ba1adc35886ab0a4201b435e815d25ee473469a8ee480db0004210943b0a02042a035ca6b0355018615e85d905010126000810a80830ae4189403b807e19bc6d4402b930a0dc2013c00f02f1007627a84c4803312ec04b400d8cde15ca004c48f242a10a2000c173001200740008175056e4b240138077001a376424280b500da34d49218489008240cc01d852704ed003630380190c2a009c03b814f0012000400e8175056e4b243088617001a19bc0b680490176018444888af0796036c015803521c6120c3c08ec880c301bc0368d3516a6497c2448ab6804f002400c8001003a05d415b92c9001a1854303806b0cde009c0a78e471ca201241a380b500de01b45a9882524be1c1c63d402780c200240ba82b725920aec1ee8027012a34d428e822900f501ae00492c90916009c69a8dd880130184000801d02ea0adc006800900ee025403586670cde0104429406b8012009c0ee806107ba01dc15b8e7304e6000400e817525921854035834706aa0214001406b80d61c1c8aa8da11fda000a035c20f16a201ac22180ff110a130439c916d01790026030800922c60732035cb510f3e1e5c39f916d01fa02ec51d4009a5920aec30a806b02360adc0048273003a000403583470982181c00c8615029e)) (q (ReplayFast.packedGroup 6 0x45aa022c5e118f5009e06e800d0131008602283672269006e0d3829b0b06092200bc01b014e098c03c825d0036003400b80211dca009c0d382a90a2e04bc23a8ee7070a02b2013c01b044e009c131825d002e0084097826500e602b4059808722ae4a04029831e804f098c00b825d1bb201e431a801b04ca382c335867d025e009c542407984ba005c03c80af1cca15f2059c25d0036005c7d6812f234202b2039c25d002e098c04d807280f302bc12e80170afa01e416f80af04ba005c77240af8036029e15180a72312069a053c2a3034e0d74093407984ba0bbc131801702f201e40d382a300e501e60bc825d002e0d740938073899202b202dc17f1e15006e00d805b00e60a8c0d381270666044498f820f084e109447b831106f501ce12e801b01ba00841eb8073002e04bc056817925020e7202dc01700b6006c00b82a304ba069c98f826310060a248a780a080b70974772401b802e008402484171fde069c132826304ba01e402d835d00423fbc00d80a70855006e0108fef00b6069c86b801b05fa4fda053c1f303d607e407382ac80f3394444883251c163b94053933100f215f202dc021055e04042154055839a010e2f08092802f01540578017197202bc02d825d04c634d410c80090bde121400b8e4702ce02b490e83fd1ec6153c02140af84c602bc2448d34815f098c0d382a304ba391c24280a182da02b202dc25d04c6015417b8009034e0a8c2428e4702da34d40a080ac80ab098c12e8055034e0a8c69a81c502f2028202ac3691a690086010805505d6016c69a825d04c6211426481790159029e0058e511c164cc43dc873518c20bac6a4405b80aa0974131884500b6029c0e281bf077e028605687c9051a0fc202dc05b04ba098c422825f025e02b202dc05504ba098c42281cb0392132424480ac80ab09744228ee5014e44d420e804b030d008612e8020806f0154869866b06a1008601088451dca15f46ec805b04ca382c3358037034e079c102826323ee394416e80a111220e4c2c084c315521bb43fc8483035e02bc1a28c7107bd02be75d82311d79028642282651bb215f4705866b015e0284006820a815f099433e40a1883e012203cd115098500de42282650afa3764705866b1dca0dac01b881b041500de4228ee506d609942be8dd91c1619ac105884500b609941598e0b263e22442be8dd9098619ac1c187ff0e560ca40b28ee5071a00da02dc26504c621147058dd91ca2132433e8179013e43b2010c0a707a2336c89a8d352556016c03c804b037e06cc1b481a7040a09948fb82610daa008417a8cbf1a7613441ff4079814e44d402582f680b7029c89a804b24860bda000c5e10001002669a804b1d8a005c10c836921aa342c0a081fd035a04f48d986d70daa0acc00481f901420d2c16282cb01be0afc07787e300f2152c29e8631073617d2004d309035a050402581ff00120ad42fa4009838e3b1405380091fb1005e00b835f1a69005e69a818b099a1b541a18c991a6a062c26686d50686029421882b30b42152c73986d72312435410c805b038e005c90a80bf2099016e69a82b30316133436a83430b42435402d8b6d05ed016e38783610d26016c35d40ad8246027e2f1809f031a02bc06484ed016605540da8309068e02b2059c18d0052208c085836d061212a40ca40ad8bc6021404f818d12a2042c05780c901760d840cf8181015a3e1a057c0850bc6027c0c68211017604ac2d6810b015b03541598196813f178c00685e7019102463898e70810b048c2f181a080f33b140e282f080db080c8c4834722ed019e1c181a680c3464400587ec80af0bb407740398032020a008c04f0e360acc00680cf0072015c8c882710cfa08dc9238011223a0f8c04c4057819e028c00592e10ca6015c8db813680af35d438d800b0b8603a401c85b903ee46246b580a3104e072400684470a222c7c4324039844e09bc6ba91890cfa4b0492182eb06ba033c15980a30166331428e4037a8fa0bac8c38d0c804718bc35d4015810e0e72006c023002a00340fa85010a5a1c3435786b705ce00e41618cd523821bc401b8157117601462be84751dcd00de00a8501001a47042a58cd503ea14b426b934f27ce0dac1b28d2d050a015c01b80c7064900e69a780150a5a003417392c11ad600e40ad836b040100e600a8501001a512421691f30a760fe46b592c105ce07d41b581a7021e0e12011c015001a07d4280870d007201b4011806700a211c4005806080db470497a868d0d750176999805d0b95019e00a800d03ea00e40118051269e000c2cd83090a02135c0af918903c2035c62280f10c161002030c015001a07d4772852d0e1a4d3c22086bb05860404960815b03c618ba028c00d269e2fcc176804f120a11045694039802a00340fa85010a5a4d3c99d8e3d00da3b9419a800f00a2051a011c015001a07d4280870d269e008c22086bb061a1a345f98ee5020202b2011d1e305da0212006c0150a5a1c3412c800d004600e40bc885704d2087201cc70d002a14b412c800d0046140401c882700af4e8c7a286e924fa114201cc70d002a14b412c800d0046140426b882723c24e8c179834706ca02bc063830311721142011d2c117e635ac17b937306ca09c41008209040a32ea006c259002a00346b58060801b027c04d80910072) (q (ReplayFast.packedGroup 6 0x332037c053019601bc01b806d06be0d1c0338a1f032e48ac04240ab8b8616d44b08095046e0412037c4ab00cd00de037803700cd01be033806f015636240d3406f8176069c033805300de171486a8d890e0609f45618a47016e13c409a81a280a7019c254805280cf019c59b80b501a2036c05f8053106e402a05ac067166e0d74036405396b6014c05a40bf816a2d7205dc06d034d02d625480b480db02fc05d806d2276487c0068085032e290450f8115069e45ac26b844480db02fc03680d709660da422f40d7832e1784523406d80da02fc06b8085032e29045239267143d035e036801701ae009c43180b516b5035e03684a916ba03462f0811c80db02fc03680cf827e02b2036c06d0b8235d469a84d7002202fc05d9189009e035c0678a1f01a22b0206bc0bf03860214068c06301a2002c0f240cf83021a1c00b8203016e45dc8af80770f26033c19885e104e603440a8406d9aea34d426b8011002e02fc05d8a4704fa2d8c561804f030202dc8c4806d00c601dc06780d0817f038405f80d701b612b45b140e181ae003405f80db095a2d6a06fc4851bde00e4762808081b7004406d8b5c80df01bc06dc64518e2009a06bc165022a009c2e18b6b0b5202fc066c4a516ad02fe2f085e701b502ee05d80bf165e00342548b2a817f02fc51b80cb802e218c01340bf817e12ac59540bf801a02ee59881330bbe2ca205ac0ab16c5014e0d38151022a02ec05a883715820d1c02940ab815602ee0e181a7094612bc10d81d7043e0212055c4a9015603dc05ac4b3004d02ae05585e1023502ae254926702a102060b6808081433b1405540938ab610f2007c00f01b90076108801c80fb12b458b406b83a202b200dc0171e0e3b4c784855d003501760d3801f002a3bea02cc0f5029e06640a88aa3022d015607e85e3000500f61118309019500c69e285a6805b0a5c73c401584d200f400f826b00be0054018829b0ab601540168765003601744b880571dd500b602a801f04d6017c134803d002a00141848017202200b402c866f05810156135805f0ab6007c134803d002a00c4013829b002e00b402e8055235e0f3c809405584d61052016c01f04d6017c134803d002a0014184801702ca059c03e83d8802b005c76a855b0cde006a002c005004e024c00a802d00d609a401e826b00be007c013829b002e19bc29887f9222e4ccc76a814f016e01540c1406b8322015425480f480ab258401bc4ab015900b6016817b06ae03f2016c355017d00560498243000a00dc1358269004e0054566802d12c201944c088d102f20b84a67850d09b2102a016c093002e005456680050482090c01b801f04d208a405d831d005a0cf4a6782a50a1a1364694829902c10056135809300be005c035801500aa01f603e850e80d709a4049803d04d6017c1218005006e007c013829b002e05944b0806511a201ac78b901b00620172035c0170cd6157400d806b1da901561348093007a09ac02f8241000a007c00b822900aa0054333850f05da34a4152857f0aba006c7ff4093802e090c16d80c904d209ac6a180cf000a009c0bc8c7100ab1e4416c81cd0126499c4bd4005802e090c02a80d7002e015403e826b164e001405d805f002a143a03ec15901c60394066401584d200f400f829b002e052c0b3805d002901560028269004e005c03e80cf18e2015203ec00504d609a4013805518e20e5c171881d159a028401e4015844a3b52002c03704d6007c01380170136258411082ed05ce005477c8acd000a25a41ef40378486009c37380370a9a01f405a82a70bfa09ac134801707b601548f791a102a603665f98faa806f01f4289803680fb090c006860104d617f419680b5006e135c15386d904d2005c1ed83e116f60d1c6a18179046900de153801f006e15e40ce93e1064a00dc2bc819d04d64f1400b82a70bfa0f6c30086d9003e09a406c80550d2e4714566805f007a01f42bf80570c4a037c8e383f509b1037e2f28f1280fb005c2ae866b0036271c80b4037854e1b8436c86e704d6007c134801700fa19e468b80b501b215fc06f8343159a00dc552805f007a23ec7ff40df8afe09ac134801703e20c6402a91c705c20cfc566904f08f62a9206cc2a70dc21b9c1348d9305ce063c8e3825700a902d6153801f064901f6153801f0aee0674320862504d2015c13580b523162b34549807c816b005c067407d802e2a9402f803d0a1e11ac36e401f9d8a09a40138179003e013601c800702d202b200fc26904d63b1400f804d00fa35f433e407d856605e406f404d803e15e40268017275a05640ce91632331007e026801701b20b8c2bb801f00fa07bc02093ad1d61007e3fb826904d6005c3229191003e03842ec91db072e012203ec26904d6009c1f183b105663b140bc80b5002e073416c8043063601f48ed90eb06f90366134826b05663b140bc867d01b2037e0218d3481b3005c1358269004e0f8c8ba82b304864eb464c81da81af0b6c06440d18afa19b46ec4043839a00a402140cf85d203ba064c15901a203941a940bf86b6030205dc017159a23fc5e340b39d5e0a5c7a040af83da032a038c01704e100b613581a7002e213419c82d51df2248c15281ff005a01c43f040a78532016a02bc01700ad01e61aa8a7480e7100c14b8f0a80d71784035405389e2) (ReplayFast.packedGroup 6 0x153405186551e8e515c04883710db60f22017c007012a069c0178019235200764bd82d9003a010c3c8402f801a00b6035801880430b640128790800f01c40d3825d05b6090c06482e905ce31c404d801f015a008402180068043296c1ec800780a6001a009c00f080611d47f04011801e100c2098ec0801f08f400780210026004411e82f11b5e0bd2009c00f007e35ac6af823d04ca002c0be823f0eaa445c013801307aa00b2009c23d002200fc00582f505e235ac009800f1492155472c81c91d4612fc288800d0a1500b600780130106004473e8e830c9a3a6a009c047005a00d49bf87590f0e00bc008800f047a005c02b82970bc609c417880131b5e012c08683d527862dca023ca49005a00d49bf87590f0e00bc008823d007e099400582f1052e0a3402594e1002241148009029008e40ba025c0111e463b5c77e8ef3008f19b40b68cf0805b08f4016402f801e05e404080ac802308f4008802d9ad600ba008c011007e002c0138047001e08f417b85c31a6a00242d985bb091200440168027047a0bdc0908017001e012c02c8145009e0b5c8568066809f32fc02781c708b50166007823d1a6a200c1ec805a80970044016823d05ee005c16980751d62013c050804b037206b417d8406809f08f4161402d805a0b9400881a70012011e11e872d08ea029c0394041a3661f1ca12403f847a00be0078070805b004411e82f7001e008600b80ee80230b7416f801124862622008c8e3001e05e4008917d0159004611e800f005a395a007c011012a00840078011804215640178021008e009c00882b3044e46241b4842d06b10046008802700ee00e4017800d00d50046137823d004e41bc03b8039011600bc00682630042011c3338c71072e46b47fa80112262464445c82eb05ca150c0b181a7110e3ac414d83bb159a02a43ca9048805f02b4010804700ee037401c802f007e0f5c0da85f509560fac0a385e103f6384201fc05d015900be06e808b04c600840d383d7009200bc07681dd1df23fec1dd8229066900ee6389073087d00869608027012a009c04780ad04de08f401f80770072098c1eb80210076013c25684ab04161a84006804106d600f402c8b16809f2924322801128fa34d42898477036100ee11e804f042e00ec3378da9051a02cc8668f5c8043009c13180ad04de00fc03b8039034e0a6c0348cf714921d5c3fd8021095a082c063800d0c8201d46884021a0e6008423b9295250a3a9a034c23d20de013c337816b0f2a3d4202ed47d0b520d340128438809f05ac7c5404186de03ac0c482ee8037103400d4025804a066c247802500ba02dc034806d0262010421d81a88083066c69a805d004a037405b819b00820f3405884f5009e144c72e404f879a02dc05888a501820acc02784af1e56070403cc05718e1017600e8041804a06a200ec077004a02dc10180fb0e7a1fa400e84f1040d007600e80dd004a16a41598037009e0f3402084a50179010605b84f11b19007603b8025008206f41e6801d1b422f92020c077004a02dc07d873d0f3a0104925888500fd01065fc85e102e5009606e80b7002e080c0cd804100b2069c02e8347004a01dc04a808f04de31c40448131229a03ec0ef873d01f21e7426b8d17013a10340568097041a2fda012c05d00b2069c05b8025003e0b9c036c17900d90096038805d00b2069c06e80170092476c01283652349017602c804101ba02dc0cd8309015602d402e8d3500b501760d3819b04d6007c02e840d14b605e403c40b5833602dc06e804100b2151436080ab09ae0c240d38131016a016c135805d081a0d540ba843b17ed02d600b83671bb5016e396801704e235ac23a805a815709a404a808f285d0166020870f20da0164134836b0d7602ac0048ee505662b5a055c26905ed01661b580410e1e037400b86bb0d1e1a3402c8067875a09c202cc059106e02b202cc0410e1e1aec83680b700b209ac02f80170ada0acc00482e115ae15fc0e98dee80b3010413586c109ae1c3c35d87c7129a0c2483680dd016e005c0cd834f071e0acc0f4803715ae0c6406f806708d210346c680588083037405b819b008209a417680ab0566018c52d831b05d20fc4147856c8157037402082ed013602dc13481a7003e01b652d80ac808301b435682df0d660d1c322800b01ba02dc00b827100ee006405581a7012a023c07d873d0f3a02b404b897b275a010432481a4812f12bc956809681570dac036c19b1a6a0374036809b012a015a036c0b7001622bc00b8d8100da02ac76081a7053611c40af8794815719141aa937c813f0acc01b406f816e080c06a924906f21ce2036c00b002e09c410182b300ee3b941398645006e113c0da4069833634d2033c009246e47a41794063809e44ec056404f815a02ac03184b3043e013c033819101ea128c07f406780c6087c033806d00d2128c05e406d843e01b424e811e80db087c1e684a30309019e02781a880c7013c8bd804f006e018c10f82150966499c1b94063843e12cc031821124ca460c25489c680c7031425181aa809f019c0088017019e027c69a80952312013c06180ef00c60142033c017019e34d40918095009e030c077805123120044031c85100c500de01b81a710a201b2029c169007100de0d3803700ce01b4029836100de032c0138a470b52)))) (q (q (ReplayFast.packedGroup 5 0x9bc0bc801506ca050c24480172212469402e8002802f001c002826f091209ac6b5800b1a6a014200ac007000a09ac13781791ad6002c01385b30b76004409d84890c2608bc032801305ba0dc41978057066e01641958ca100fd004e00384890c2600140098acd01e6015c67183ac80230014007c5c3004d00160038165045e00440068221027e021c007826904ba10d40bc91a11a863b14013801501122b340028034802b09a406c400f802a001c008813f044200341178027012a00bc8b3823304e2013c7d6800f1302064c2ba8090802b001c00883b7004d0046003822f02ca037404a802f023212cc04d8011002e09741768ec505c200648da8015010600d400d8f352371005600e80148033001c06e809b002e3b14176825d002212cc0178095045e05940028083006a006c79a8980802f001c06e809500e1004600380dd0136025403c40078062001c6b5826b001600a2003c031002e009c1178021003200440038271005a005c138801f0072003400d8f35041500c6010800d003201aa016c2ed009900860138011004209ac00c85f517e60f8c1de804880430084008801704e203bc6b58029808611d40294021803208bc03580290062008200ed1b90532103200cc027003a00e400c825d0022170c0038869045e31c403082ed0102007c01a86f704560c7200ec019004e00442e18007045e31c4176801f233e02b200cc0270022170c038401180320034008802d004d0066008802700320074008822f006301dc2fa4011804e09bc0178269011e022c131822f0cce31c40308b6b0c7e00c411680691ff600cc17283bb07ba01cc89f8acd20de017c023803f0022157a019c2ef00c60b540948acd226a40ea018c22f04d2098c1378027011e00bc6388031011600dc02583d70065012e134822f077644fc1148ee5009634a201bc63f16d601840178269045e0bbc02d812d024a3eec046403196d600c444e890909b600dc47f80a505ca3ebc56680638a1e11dc01f403584d22fcc01a4037878e00da018c031006d00160028036803f007c01b403b8536018a00ac015006d00ce01d8036805700ac01b400f801e00ca049c29b042502460078fc081133be401b407f801e409203bd0fb006d01d6439803680e7221c01b406da15a00da034c0e5006d019e00787c880bb003c763405b905600da02cc2a7006d015e13c803680a7003c7e4404f84a200da025c2a5006d011e0078fa28087003c7e9403f801e100a01ac08300be378c83c8467012500be003802f034e0254131808f0cfa0f74134808b16d60c9c01a867d20e62dac04783d7087e0b440464035801e0bac9518b6b034e) (ReplayFast.packedGroup 3 0x5401384ab0075005600280af0d420dac89d803d095a0212008c005013e004406e803b0956001401d8025002a487c03e4015800a00ec0b281b50bc23842009c0450225001e208800506d600141b4800716310046002802501961c54a3e87f30871001e2f08190800b001c008813f04420034002822f04d6002c137826500ea05e43098233028601a401383ad00260b741b8802b1a4100460028d6b000e08bc135800b04de09940bc81430276009c2dd85b3002a004417887c7243601fc9df806d197d004600a8007000a09ac13781791ad600440a1848906ca006401280172212469402e830a803300146b5826b000e)) (q (ReplayFast.packedGroup 2 0x6002809f0022166c135800b04de099400a800f000e075404c803b02ca002400083f2800f005400380ae801300140b28067001204bc1398016800f001401280130076001a009c005002a05940338009025e09cc00981cf002f1d9c0da401380260056002836b0e1e010483680228023001404f8011000a) (q (ReplayFast.packedGroup 1 0x15400485e31771002659185e30171001e0a4807b00de03f2001c0050002462404f836910a20034013842d0bc2024c001806f0bce034a001c5e70005) (ReplayFast.packedGroup 0 0xa00048c4836910a2003404f8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31844 : (runProg 6 (evenMask 217) (s31844,get4 s31844 0) p31844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h36 h42 h44 h54 h84 h86 h88 h90 h92 h102 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,Z7297,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),Z4879,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R (R Z5753 u36 36) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z6560,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4112,(R Z7640 u92 92),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1071 u86 86),(R Z5017 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2156 42),Z5955,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z3123 u92 92) u108 108),Z6782,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4522,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1355,(R Z5163 u102 102),Z1355,Z1355⟩,⟨Z2377,(R Z6121 u92 92),Z2377,Z2377⟩,⟨(R u63 Z3271 63),(R Z6974 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4720,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5614 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z6298,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,Z7125,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,Z7361,(R u65 Z27 65)⟩,⟨(R u79 Z791 79),Z4908,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2006 104),(R Z5780 u36 36),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2940 113),Z6607,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4170,Z7688,(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),Z5044,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6000,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3177,Z6844,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),(R Z4568 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5431,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6148,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z6998,Z3318,Z3318⟩⟩,⟨⟨Z692,Z4750,Z692,Z692⟩,⟨Z1712,Z5662,Z1712,Z1712⟩,⟨(R Z2668 u36 36),Z6410,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3619,(R Z7176 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4010 u36 36),Z7445,(R u1 Z44 1)⟩,⟨(R u90 (R u84 Z904 84) 90),Z4962,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5806 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u90 Z2998 90),Z6691,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z275,Z4346,Z7733,Z275⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5100,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2327,Z6040,Z2327,Z2327⟩,⟨(R Z3228 u118 118),Z6906,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4608 u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1496,(R Z5467 u36 36),Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6192,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,Z7043,Z3399,Z3399⟩⟩,⟨⟨Z712,Z4811,Z712,Z712⟩,⟨Z1808,Z5704,Z1808,Z1808⟩,⟨(R u84 Z2692 84),(R Z6471 u92 92),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3666,Z7223,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4052,Z7599,(R u1 Z104 1)⟩,⟨(R u84 Z1000 84),Z4999,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5837,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 Z3062 127),Z6730,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4466,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1322 90),Z5145,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u42 Z2353 42),Z6087,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3254 127),Z6933,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4676,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1530,Z5507,Z1530,Z1530⟩,⟨(R u49 Z2545 49),Z6231,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3500,Z7097,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z734 15),(R Z4860 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 Z1863 104),(R Z5722 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u54 (R u22 Z2768 22) 54),Z6524,(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩,⟨Z3741,Z7247,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R Z7333 u92 92),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),Z4890,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u54 Z1932 54),(R (R Z5758 u36 36) u102 102),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 Z2860 54),Z6570,(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨Z176,Z4142,(R Z7646 u92 92),Z176⟩,⟨(R u22 Z1081 22),(R Z5021 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u44 Z2198 44),Z5962,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3136 63),(R Z6818 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4536,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1367,Z5168,Z1367,Z1367⟩,⟨(R (R Z2395 u102 102) u106 106),Z6126,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),(R Z6981 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4732,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1631 u24 24),(R Z5623 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),Z6310,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3586,Z7133,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7413,(R u65 Z31 65)⟩,⟨Z810,Z4915,Z810,Z810⟩,⟨(R u104 Z2013 104),(R Z5785 u36 36),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2952 113),Z6618,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4178,Z7694,(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),Z5049,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6016,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3200,Z6886,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z449 65),(R Z4576 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5445 u102 102),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2478 u40 40),Z6158,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3325,Z7010,Z3325,Z3325⟩⟩,⟨⟨Z696,(R Z4759 u102 102),Z696,Z696⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5669 u36 36),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6426,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3635,Z7191,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R Z7577 u92 92),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z4979,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2084 42),(R Z5811 u102 102),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u90 Z3009 90),Z6706,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4362,Z7747,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1257 u26 26),(R Z5118 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2338,(R Z6056 u92 92),Z2338,Z2338⟩,⟨(R u63 Z3235 63),Z6911,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z512,(R Z4616 u102 102),Z512,Z512⟩,⟨(R u22 Z1502 22),(R Z5472 u36 36),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2533 113),Z6198,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3456,Z7050,Z3456,Z3456⟩⟩,⟨⟨Z716,Z4836,Z716,Z716⟩,⟨Z1814,(R (R Z5708 u36 36) u102 102),Z1814,Z1814⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z6482 u92 92),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,⟨Z3684,(R Z7228 u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,Z7609,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5003 u102 102),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u42 Z2144 42),Z5859,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u44 Z3085 44),Z6737,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4478 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1332 90),(R Z5149 u36 36),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2357,Z6092,Z2357,Z2357⟩,⟨(R u127 Z3258 127),Z6937,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4692,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1538 90),Z5594,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2549 49),(R Z6246 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,Z7106,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z743 79),(R Z4865 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,Z5730,Z1892,Z1892⟩,⟨(R u54 Z2774 54),Z6536,(R u54 Z2774 54),(R u54 Z2774 54)⟩,⟨Z3761,Z7254,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,Z7343,(R u65 Z19 65)⟩,⟨(R u15 Z767 15),Z4894,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,(R Z5764 u36 36),Z1942,Z1942⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6580,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4152 u36 36),(R Z7654 u92 92),(R u84 Z184 84)⟩,⟨(R u54 (R u22 Z1086 22) 54),(R Z5026 u102 102),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨(R u127 Z3153 127),Z6830,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4544,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1387,Z5183,Z1387,Z1387⟩,⟨(R (R Z2399 u102 102) u106 106),Z6132,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3295 127),Z6986,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4740,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5648,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6315,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3594,Z7146,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3895,(R Z7425 u92 92),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4919,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2063 104),(R Z5790 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2958 113),Z6628,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4188,Z7706,(R u65 Z239 65)⟩,⟨Z1181,Z5053,Z1181,Z1181⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6026,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3215,Z6893,Z3215,Z3215⟩⟩,⟨⟨Z459,(R Z4588 u36 36),Z459,Z459⟩,⟨Z1471,Z5453,Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6168,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3355,Z7026,Z3355,Z3355⟩⟩,⟨⟨Z704,Z4766,Z704,Z704⟩,⟨Z1765,(R Z5674 u102 102),Z1765,Z1765⟩,⟨(R u84 Z2682 84),Z6448,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3644,Z7196,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4030,Z7585,(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z4987,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2130 u106 106),(R Z5815 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),Z6716,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4426,Z7765,(R u15 Z302 15)⟩,⟨(R u90 Z1264 90),(R Z5129 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2344,Z6064,Z2344,Z2344⟩,⟨(R u63 Z3244 63),Z6917,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4632,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1509 22),Z5484,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2537 113),Z6210,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,Z7058,Z3465,Z3465⟩⟩,⟨⟨Z720,Z4846,Z720,Z720⟩,⟨Z1847,(R Z5713 u36 36),Z1847,Z1847⟩,⟨(R u113 Z2739 113),Z6494,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3701,(R Z7235 u92 92),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4086 u102 102),Z7622,(R u65 Z129 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5008,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u44 (R u42 Z2148 42) 44),Z5865,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3093,Z6749,Z3093,Z3093⟩⟩,⟨⟨Z353,Z4498,Z353,Z353⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5154 u36 36),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u42 Z2361 42),Z6102,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3263 127),Z6960,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z602,Z4700,Z602,Z602⟩,⟨(R Z1550 u86 86),(R Z5599 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2570 113),Z6263,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3543,(R Z7112 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z747 79),(R Z4870 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,Z5743,Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6546,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3765,Z7268,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,Z7350,(R u65 Z23 65)⟩,⟨(R u79 Z787 79),Z4901,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1999 u40 40),(R Z5776 u36 36),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2912,Z6592,Z2912,Z2912⟩⟩,⟨⟨Z194,(R Z4156 u102 102),(R Z7674 u92 92),Z194⟩,⟨(R u54 (R u22 Z1096 22) 54),Z5032,(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨(R Z2240 u108 108),Z5992,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3164 127),Z6838,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4554 u36 36) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1392 u92 92),Z5189,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6139,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),Z6992,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z669,Z4745,Z669,Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5654 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6338,Z2645,Z2645⟩,⟨Z3615,Z7162,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,Z7434,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4955,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2074 104),(R Z5795 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u42 Z2977 42),Z6663,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z262,Z4328,Z7722,Z262⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5091,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2304,Z6032,Z2304,Z2304⟩,⟨(R Z3224 u118 118),Z6901,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z486,(R Z4600 u102 102),Z486,Z486⟩,⟨Z1490,Z5462,Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6182,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,Z7038,Z3392,Z3392⟩⟩,⟨⟨Z708,(R Z4804 u102 102),Z708,Z708⟩,⟨(R Z1789 u36 36),(R Z5679 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2688 84),(R Z6456 u92 92),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3651,Z7217,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z4040,Z7591,Z88⟩,⟨Z961,(R Z4993 u102 102),Z961,Z961⟩,⟨Z2135,Z5826,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6723,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4434 u102 102),Z7812,(R u15 Z314 15)⟩,⟨Z1287,(R Z5138 u36 36),Z1287,Z1287⟩,⟨(R u42 Z2349 42),Z6072,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3250 127),Z6923,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4640,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z5503,Z1516,Z1516⟩,⟨Z2541,Z6220,Z2541,Z2541⟩,⟨Z3493,(R Z7070 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z726 15),Z4855,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1854,(R Z5717 u102 102),Z1854,Z1854⟩,⟨(R Z2750 u118 118),Z6512,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3730,Z7240,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z152,Z4100,(R Z7633 u92 92),Z152⟩,⟨Z1064,(R (R Z5012 u36 36) u102 102),Z1064,Z1064⟩,⟨(R u44 (R u42 Z2152 42) 44),Z5870,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R Z3119 u92 92),Z6754,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4514 u36 36),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1341,(R Z5159 u102 102),Z1341,Z1341⟩,⟨(R u42 Z2365 42),Z6108,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3267 63),Z6970,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4710,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5607,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),Z6280,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3560,Z7118,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z751 79),(R Z4874 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),Z5749,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),Z6555,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3793,Z7291,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z7322,(R u1 Z4 1)⟩,⟨(R u15 Z760 15),Z4880,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1929,(R (R Z5755 u36 36) u102 102),Z1929,Z1929⟩,⟨(R u127 Z2852 127),Z6566,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4116,(R Z7642 u92 92),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1072 u86 86),(R Z5018 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2189,Z5958,Z2189,Z2189⟩,⟨Z3124,Z6808,Z3124,Z3124⟩⟩,⟨⟨(R u88 Z382 88),Z4524,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1361,(R Z5164 u102 102),Z1361,Z1361⟩,⟨Z2378,(R Z6122 u92 92),Z2378,Z2378⟩,⟨(R u63 Z3272 63),(R Z6976 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4724,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1606,(R Z5615 u36 36),Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z6299,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3581,Z7127,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,Z7364,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),Z4910,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2007 104),(R Z5781 u36 36),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2943 113),Z6608,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4172,Z7689,(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),Z5045,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2248 44),Z6006,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u54 Z3194 54),Z6873,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4570 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6154,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,Z7000,Z3319,Z3319⟩⟩,⟨⟨Z693,Z4753,Z693,Z693⟩,⟨(R u42 Z1730 42),(R (R Z5663 u36 36) u102 102),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R Z2669 u20 20),Z6411,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3620,Z7177,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4012 u36 36),Z7450,(R u1 Z45 1)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4963,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5807 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3002,Z6692,Z3002,Z3002⟩⟩,⟨⟨Z284,Z4354,Z7742,Z284⟩,⟨Z1235,Z5101,Z1235,Z1235⟩,⟨Z2328,Z6043,Z2328,Z2328⟩,⟨(R Z3229 u118 118),Z6907,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4610 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1497,(R Z5469 u36 36),Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6194,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,Z7044,Z3417,Z3417⟩⟩,⟨⟨Z713,Z4812,Z713,Z713⟩,⟨Z1809,Z5705,Z1809,Z1809⟩,⟨(R u84 Z2693 84),(R Z6472 u92 92),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3670,Z7224,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4062,Z7601,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5000,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u42 Z2141 42),Z5853,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3063 127),Z6731,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4470,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1323 90),Z5146,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u42 Z2354 42),Z6088,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3255 127),(R Z6934 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z562,Z4680,Z562,Z562⟩,⟨(R u90 Z1532 90),Z5508,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6234,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3503,Z7098,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z739 15),(R Z4862 u36 36),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1868 u108 108),(R Z5723 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u54 (R u22 Z2769 22) 54),Z6532,(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩,⟨Z3756,Z7249,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R Z7334 u92 92),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z4891,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1933,(R (R Z5759 u36 36) u102 102),Z1933,Z1933⟩,⟨(R u54 Z2870 54),Z6572,(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨(R u84 Z177 84),Z4144,(R Z7648 u92 92),(R u84 Z177 84)⟩,⟨(R u22 Z1082 22),(R Z5023 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2229,Z5963,Z2229,Z2229⟩,⟨(R u63 Z3140 63),(R Z6819 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4538,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1381,Z5179,Z1381,Z1381⟩,⟨(R (R Z2396 u102 102) u106 106),Z6128,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3292 127),Z6982,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4733,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1646 88),(R Z5624 u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2623 113),Z6311,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3587,Z7134,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,Z7422,(R u65 Z32 65)⟩,⟨Z811,Z4916,Z811,Z811⟩,⟨Z2029,(R Z5786 u36 36),Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6619,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4180,Z7696,(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),Z5050,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6018,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3209,(R Z6889 u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z450 65),(R Z4578 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z5450,Z1447,Z1447⟩,⟨(R u104 Z2494 104),Z6159,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3328,Z7012,Z3328,Z3328⟩⟩,⟨⟨Z697,Z4760,Z697,Z697⟩,⟨(R Z1761 u102 102),(R Z5670 u36 36),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6436,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3639,Z7192,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4020,Z7578,(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z4981 u36 36),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2109,(R Z5812 u102 102),Z2109,Z2109⟩,⟨(R Z3012 u106 106),Z6708,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4364,Z7755,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1259 u26 26),Z5125,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2339,Z6058,Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z6913,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4618 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R Z5477 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6199,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z7052,Z3458,Z3458⟩⟩,⟨⟨Z717,(R Z4839 u36 36),Z717,Z717⟩,⟨Z1815,(R Z5709 u36 36),Z1815,Z1815⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z6484 u92 92),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3686,(R Z7229 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4082 u36 36),Z7611,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5004,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u42 Z2145 42),Z5860,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3086,Z6738,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),(R Z4480 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1333 90),(R Z5151 u36 36),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2358,Z6098,Z2358,Z2358⟩,⟨(R u127 Z3259 127),Z6943,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4694,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1539 90),Z5596,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2550 49),Z6250,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3539,(R Z7107 u92 92),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z744 79),(R Z4866 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,Z5731,Z1893,Z1893⟩,⟨Z2806,Z6538,Z2806,Z2806⟩,⟨Z3762,Z7256,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7344,(R u65 Z20 65)⟩,⟨(R u15 Z768 15),Z4898,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u54 Z1943 54),(R Z5766 u36 36),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u88 Z2903 88),Z6587,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4153 u102 102),(R Z7663 u92 92),(R u84 Z186 84)⟩,⟨(R u22 Z1093 22),(R Z5027 u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2236 u108 108),Z5986,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3154 127),Z6831,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4548,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1388 u92 92),Z5186,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6134,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3296 127),Z6988,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4741 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5650,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6326,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3595,Z7149,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3976,(R Z7430 u92 92),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4920,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2064 104),(R Z5791 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2961,Z6659,Z2961,Z2961⟩⟩,⟨⟨Z244,Z4318,Z7708,Z244⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5054,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2295,Z6027,Z2295,Z2295⟩,⟨Z3216,Z6897,Z3216,Z3216⟩⟩,⟨⟨(R u42 Z466 42),(R Z4590 u102 102),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1478,(R Z5454 u36 36),Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6170,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3357,Z7031,Z3357,Z3357⟩⟩,⟨⟨Z705,Z4767,Z705,Z705⟩,⟨(R Z1786 u36 36),(R Z5676 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2683 84),(R Z6450 u92 92),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3645,Z7198,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4032,Z7587,(R u65 Z70 65)⟩,⟨(R u84 Z951 84),Z4988,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2131 u106 106),(R Z5816 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6719 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4428,Z7767,(R u15 Z305 15)⟩,⟨(R u90 Z1265 90),Z5134,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2345,Z6067,Z2345,Z2345⟩,⟨(R u63 Z3247 63),(R Z6920 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4634,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,Z5486,Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6211,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,Z7059,Z3467,Z3467⟩⟩,⟨⟨Z721,(R Z4849 u36 36),Z721,Z721⟩,⟨Z1848,(R Z5714 u36 36),Z1848,Z1848⟩,⟨(R u113 Z2743 113),Z6495,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,(R Z7237 u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4088 u102 102),Z7627,(R u65 Z130 65)⟩,⟨Z1023,Z5009,Z1023,Z1023⟩,⟨(R u44 (R u42 Z2149 42) 44),Z5866,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3099,Z6751,Z3099,Z3099⟩⟩,⟨⟨Z354,Z4500,Z354,Z354⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5155 u36 36),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2362,Z6103,Z2362,Z2362⟩,⟨Z3264,Z6961,Z3264,Z3264⟩⟩,⟨⟨(R Z612 u92 92),Z4704,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5600,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2571 113),Z6271,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3553,(R Z7114 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z748 79),(R Z4871 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,Z5746,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6547,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3767,Z7269,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,Z7352,(R u65 Z24 65)⟩,⟨(R u79 Z788 79),Z4902,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2001 u40 40),(R Z5777 u36 36),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),Z6598,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4158,(R Z7677 u92 92),(R u1 Z200 1)⟩,⟨Z1129,Z5034,Z1129,Z1129⟩,⟨Z2241,Z5995,Z2241,Z2241⟩,⟨(R u127 Z3165 127),Z6839,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4556 u36 36) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,Z5190,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6140,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3300 127),Z6993,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z671,Z4747,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5655,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6340,Z2647,Z2647⟩,⟨Z3616,Z7169,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4002,Z7440,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4956 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2075 104),(R Z5802 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2987 u26 26),Z6664,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4330 u36 36),Z7727,(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5092 u36 36),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2318,Z6034,Z2318,Z2318⟩,⟨(R Z3225 u118 118),Z6902,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4602 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1491,Z5463,Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R Z6186 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,Z7040,Z3393,Z3393⟩⟩,⟨⟨Z709,Z4807,Z709,Z709⟩,⟨Z1791,Z5700,Z1791,Z1791⟩,⟨(R u84 Z2689 84),(R Z6459 u92 92),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3661,Z7218,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4044,Z7593,(R u1 Z90 1)⟩,⟨Z969,Z4996,Z969,Z969⟩,⟨(R u44 (R u42 Z2137 42) 44),Z5829,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3056 127),Z6725,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4436 u102 102),Z7816,(R u15 Z317 15)⟩,⟨(R u90 Z1319 90),(R Z5139 u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2350,Z6078,Z2350,Z2350⟩,⟨(R u127 Z3251 127),Z6924,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4644,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1520 22),Z5504,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6222,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3495,Z7071,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z728 15),Z4857,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1856 104),(R Z5719 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u54 Z2756 54),Z6520,(R u54 Z2756 54),(R u54 Z2756 54)⟩,⟨Z3732,Z7242,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4104,(R Z7635 u92 92),(R Z162 u20 20)⟩,⟨Z1065,(R Z5013 u36 36),Z1065,Z1065⟩,⟨(R u42 Z2153 42),Z5871,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R (R Z3120 u92 92) u108 108),Z6768,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4516 u36 36),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,(R Z5160 u102 102),Z1343,Z1343⟩,⟨(R u42 Z2366 42),Z6110,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3268 63),(R Z6971 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4712,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5608 u36 36) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2593 u118 118),Z6282,(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3561,Z7119,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z752 79),(R Z4875 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1919 u102 102),Z5750,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),Z6556,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3794,Z7294,Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,Z7331,(R u1 Z5 1)⟩,⟨(R u15 Z761 15),Z4881,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u54 Z1930 54),(R (R Z5756 u36 36) u102 102),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2855,Z6567,Z2855,Z2855⟩⟩,⟨⟨Z172,Z4120,(R Z7643 u92 92),Z172⟩,⟨(R Z1074 u86 86),(R Z5019 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2191 44),Z5959,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3127 63),Z6814,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4532,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1364,Z5166,Z1364,Z1364⟩,⟨Z2384,(R Z6123 u92 92),Z2384,Z2384⟩,⟨(R u63 Z3273 63),(R Z6978 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4726,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),(R Z5616 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6302 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3582,Z7129,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,Z7385,(R u65 Z29 65)⟩,⟨(R u79 Z793 79),(R Z4911 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2009 104),(R Z5783 u36 36),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2946 113),Z6615,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4174,Z7691,(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),Z5046,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2249 44),Z6007,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u54 Z3195 54),Z6884,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4572 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5441,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2454,Z6155,Z2454,Z2454⟩,⟨Z3320,Z7001,Z3320,Z3320⟩⟩,⟨⟨Z694,Z4757,Z694,Z694⟩,⟨(R Z1735 u36 36),(R Z5667 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6412,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3632,Z7180,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4014 u102 102),Z7452,(R u65 Z62 65)⟩,⟨Z917,Z4964,Z917,Z917⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5809 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u90 Z3004 90),Z6699,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z294 u86 86),Z4356,Z7744,(R Z294 u86 86)⟩,⟨Z1254,Z5116,Z1254,Z1254⟩,⟨Z2329,Z6050,Z2329,Z2329⟩,⟨(R u63 Z3232 63),Z6908,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4612 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1499,(R Z5470 u36 36),Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6195,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3452,Z7045,Z3452,Z3452⟩⟩,⟨⟨Z714,Z4827,Z714,Z714⟩,⟨Z1812,Z5706,Z1812,Z1812⟩,⟨Z2694,(R Z6479 u92 92),Z2694,Z2694⟩,⟨Z3680,Z7226,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4072,Z7604,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5001,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2142 42),Z5857,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3068,Z6733,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z340 79),Z4472,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),Z5147,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u42 Z2355 42),Z6090,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3256 127),Z6935,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z565,Z4684,Z565,Z565⟩,⟨(R u90 Z1533 90),(R Z5588 u36 36),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u54 (R u49 Z2547 49) 54),Z6235,(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3505,Z7099,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z741 15),(R Z4863 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1871,(R Z5724 u102 102),Z1871,Z1871⟩,⟨(R u54 (R u22 Z2772 22) 54),Z6534,(R u54 (R u22 Z2772 22) 54),(R u54 (R u22 Z2772 22) 54)⟩,⟨Z3758,Z7251,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R Z7337 u92 92),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z4892,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u54 Z1934 54),(R (R Z5760 u36 36) u102 102),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6578,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z181 84),Z4146,(R Z7649 u92 92),(R u84 Z181 84)⟩,⟨(R u54 (R u22 Z1083 22) 54),(R Z5024 u102 102),(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨Z2230,Z5966,Z2230,Z2230⟩,⟨(R u127 Z3151 127),(R Z6825 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4540,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1382,Z5180,Z1382,Z1382⟩,⟨(R Z2397 u106 106),Z6130,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3293 127),Z6983,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4736,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1647 88),Z5630,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2624 113),Z6312,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,Z7136,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7423 u92 92),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4917,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2061 104),(R Z5787 u36 36),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2955 113),Z6620,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4184,Z7697,(R u65 Z237 65)⟩,⟨Z1167,Z5051,Z1167,Z1167⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6019,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3210,Z6890,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z452 65),(R Z4580 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z5451,Z1452,Z1452⟩,⟨(R u104 Z2495 104),Z6160,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3351,Z7013,Z3351,Z3351⟩⟩,⟨⟨Z702,Z4764,Z702,Z702⟩,⟨(R Z1762 u106 106),(R Z5671 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,Z6438,Z2678,Z2678⟩,⟨Z3641,Z7193,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4026,Z7582,(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z4982 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2121,(R Z5813 u102 102),Z2121,Z2121⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4366,Z7758,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1260 u26 26),Z5127,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2342,Z6062,Z2342,Z2342⟩,⟨(R u63 Z3239 63),Z6914,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4620 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,(R Z5478 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6202,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3460,(R Z7056 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z718,(R Z4840 u102 102),Z718,Z718⟩,⟨Z1817,(R Z5711 u36 36),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R Z6490 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3688,(R Z7232 u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4084 u36 36),Z7619,(R u65 Z127 65)⟩,⟨(R u84 Z1012 84),Z5006,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u42 Z2146 42),Z5861,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u44 Z3087 44),Z6742,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4482,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1334 90),(R Z5152 u36 36),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u42 Z2359 42),Z6099,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3260 127),Z6945,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4696,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1542,Z5597,Z1542,Z1542⟩,⟨(R u49 Z2551 49),Z6255,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3540,(R Z7108 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z745 79),(R Z4867 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,Z5739,Z1894,Z1894⟩,⟨(R u63 Z2814 63),Z6539,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3763,Z7261,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z7347,(R u65 Z21 65)⟩,⟨(R u79 Z785 79),Z4899,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u54 Z1944 54),(R Z5774 u36 36),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6588,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4154 u102 102),(R Z7664 u92 92),(R u84 Z187 84)⟩,⟨(R u54 (R u22 Z1094 22) 54),(R Z5028 u102 102),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨(R Z2237 u108 108),Z5990,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3162 127),Z6835,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4550,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1389 u92 92),Z5187,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6135,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3297 127),Z6989,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4742 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5652,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6328,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,Z7151,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3978,(R Z7431 u92 92),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4953,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2065 104),(R Z5792 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨Z247,Z4322,Z7709,Z247⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5055,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2300,Z6030,Z2300,Z2300⟩,⟨Z3219,Z6898,Z3219,Z3219⟩⟩,⟨⟨(R u42 Z472 42),(R Z4592 u102 102),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1481,Z5456,Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z6174,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,Z7033,Z3359,Z3359⟩⟩,⟨⟨Z706,Z4802,Z706,Z706⟩,⟨(R Z1787 u36 36),(R Z5677 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2684,(R Z6454 u92 92),Z2684,Z2684⟩,⟨Z3647,Z7199,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,Z7588,(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z4990,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2133 u106 106),Z5823,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),Z6720,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4429 u36 36),Z7783,(R u15 Z308 15)⟩,⟨(R u90 Z1267 90),Z5136,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2347,Z6068,Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z6921,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4636,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1514 22),Z5487,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2539 113),Z6218,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3488,Z7065,Z3488,Z3488⟩⟩,⟨⟨Z722,(R Z4850 u102 102),Z722,Z722⟩,⟨(R u104 Z1850 104),(R Z5715 u36 36),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2744 113),Z6496,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3725,Z7238,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z139,Z4092,Z7629,Z139⟩,⟨(R u22 Z1025 22),Z5010,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u44 (R u42 Z2150 42) 44),Z5868,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3108,(R Z6752 u92 92),Z3108,Z3108⟩⟩,⟨⟨Z364,Z4502,Z364,Z364⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5156 u36 36),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2363,Z6104,Z2363,Z2363⟩,⟨(R u63 Z3265 63),Z6967,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4706,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5604,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6272,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3555,(R Z7115 u92 92),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z749 79),(R Z4872 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1912,Z5747,Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z6548,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3773,Z7282,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,Z7353,(R u65 Z25 65)⟩,⟨(R u79 Z789 79),Z4903,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2002 u40 40),(R Z5778 u36 36),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),Z6599,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4160,(R Z7682 u92 92),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),Z5042,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5998,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3166 127),Z6840,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4558 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z5191,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6146,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3316,Z6995,Z3316,Z3316⟩⟩,⟨⟨Z688,Z4748,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5659,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z6346,Z2652,Z2652⟩,⟨Z3617,Z7171,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4006,Z7441,(R u1 Z42 1)⟩,⟨Z864,(R Z4957 u102 102),Z864,Z864⟩,⟨(R u104 Z2076 104),(R Z5803 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2992,Z6670,Z2992,Z2992⟩⟩,⟨⟨(R u22 Z267 22),(R Z4334 u102 102),Z7729,(R u22 Z267 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5093 u102 102),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2319,Z6035,Z2319,Z2319⟩,⟨Z3226,Z6904,Z3226,Z3226⟩⟩,⟨⟨(R u90 Z491 90),(R Z4604 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1494,(R (R Z5464 u36 36) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z6190,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z7041 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z710,Z4809,Z710,Z710⟩,⟨Z1796,Z5701,Z1796,Z1796⟩,⟨Z2690,(R Z6463 u92 92),Z2690,Z2690⟩,⟨Z3663,Z7219,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4046,Z7596,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4997,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z5831,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u127 Z3057 127),Z6727,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4458,Z7839,(R u15 Z320 15)⟩,⟨(R u90 Z1320 90),Z5140,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2351,Z6079,Z2351,Z2351⟩,⟨(R u127 Z3252 127),Z6928,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4646,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1527 90),Z5505,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2543 49),Z6223,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,Z7072,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z730 15),Z4858,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z1857 104),(R Z5720 u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u54 (R u22 Z2763 22) 54),Z6522,(R u54 (R u22 Z2763 22) 54),(R u54 (R u22 Z2763 22) 54)⟩,⟨Z3735,Z7244,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4106,(R Z7637 u92 92),(R (R Z164 u20 20) u36 36)⟩,⟨Z1069,(R Z5015 u36 36),Z1069,Z1069⟩,⟨(R u42 Z2154 42),Z5872,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6769,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4518 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1344,(R Z5161 u102 102),Z1344,Z1344⟩,⟨(R u42 Z2367 42),Z6112,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3269 63),(R Z6972 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4716,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5609 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6290,Z2594,Z2594⟩,⟨Z3572,Z7120,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z753 79),Z4877,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1920 u102 102),Z5751,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),Z6558,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3799,(R Z7295 u92 92),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R Z7332 u92 92),(R u1 Z6 1)⟩,⟨(R u15 Z762 15),Z4882,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1931,(R (R Z5757 u36 36) u102 102),Z1931,Z1931⟩,⟨Z2859,Z6568,Z2859,Z2859⟩⟩,⟨⟨(R u84 Z175 84),Z4130,(R Z7644 u92 92),(R u84 Z175 84)⟩,⟨Z1075,(R Z5020 u36 36),Z1075,Z1075⟩,⟨(R u44 Z2197 44),Z5960,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3128 63),Z6817,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4534,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1366,Z5167,Z1366,Z1366⟩,⟨Z2390,(R Z6124 u92 92),Z2390,Z2390⟩,⟨(R u63 Z3274 63),(R Z6979 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4730,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1630 u24 24),(R Z5621 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),(R Z6303 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3585,Z7131,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R Z7411 u92 92),(R u65 Z30 65)⟩,⟨(R u79 Z794 79),(R Z4912 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2010 104),(R Z5784 u36 36),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2947 113),Z6616,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4176,Z7693,(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),Z5047,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2252 44),Z6015,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u54 Z3197 54),Z6885,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4574 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1419 u20 20),Z5443,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u44 Z2466 44),Z6156,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨Z3324,Z7006,Z3324,Z3324⟩⟩,⟨⟨Z695,(R Z4758 u36 36),Z695,Z695⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5668 u36 36),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6414,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3633,(R Z7190 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4016 u102 102),Z7483,(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z4965,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5810 u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u90 Z3006 90),Z6700,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z295 u102 102),Z4358,Z7745,(R Z295 u102 102)⟩,⟨(R Z1256 u26 26),(R Z5117 u36 36),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2330,(R Z6054 u92 92),Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z6909,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4614 u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1500,(R Z5471 u36 36),Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6196,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3455,Z7047,Z3455,Z3455⟩⟩,⟨⟨Z715,(R Z4828 u36 36),Z715,Z715⟩,⟨Z1813,Z5707,Z1813,Z1813⟩,⟨Z2700,(R Z6480 u92 92),Z2700,Z2700⟩,⟨Z3682,(R Z7227 u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4076,Z7606,(R u65 Z117 65)⟩,⟨(R u84 Z1006 84),(R Z5002 u36 36),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u42 Z2143 42),Z5858,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3071,(R Z6736 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z341 79),(R Z4476 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1331 90),(R (R Z5148 u36 36) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2356,Z6091,Z2356,Z2356⟩,⟨(R u127 Z3257 127),Z6936,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,Z4688,Z579,Z579⟩,⟨Z1536,(R Z5589 u102 102),Z1536,Z1536⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6242,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3536,Z7101,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z742 79),(R Z4864 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,Z5728,Z1873,Z1873⟩,⟨(R u54 (R u22 Z2773 22) 54),Z6535,(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩,⟨Z3759,Z7253,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R Z7339 u92 92),(R u1 Z18 1)⟩,⟨(R u15 Z766 15),Z4893,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u54 Z1941 54),(R Z5762 u36 36),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u88 Z2892 88),Z6579,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u84 Z183 84),Z4148,(R Z7651 u92 92),(R u84 Z183 84)⟩,⟨(R u54 (R u22 Z1085 22) 54),(R Z5025 u102 102),(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨Z2231,Z5970,Z2231,Z2231⟩,⟨(R u127 Z3152 127),Z6829,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4542,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1383,Z5181,Z1383,Z1383⟩,⟨(R Z2398 u102 102),Z6131,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3294 127),Z6984,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4738,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1655 u92 92),Z5646,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2632 113),Z6314,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,Z7144,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7424 u92 92),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4918,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2062 104),(R Z5788 u36 36),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2956 113),Z6627,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4186,Z7702,(R u65 Z238 65)⟩,⟨Z1168,Z5052,Z1168,Z1168⟩,⟨(R u44 Z2261 44),Z6020,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3213,Z6891,Z3213,Z3213⟩⟩,⟨⟨Z455,(R Z4584 u36 36),Z455,Z455⟩,⟨Z1468,Z5452,Z1468,Z1468⟩,⟨(R Z2503 u108 108),Z6166,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3352,Z7015,Z3352,Z3352⟩⟩,⟨⟨Z703,Z4765,Z703,Z703⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5672 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2681,Z6446,Z2681,Z2681⟩,⟨Z3642,Z7194,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,Z7584,(R u65 Z68 65)⟩,⟨(R u84 Z949 84),Z4983,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2122,(R Z5814 u102 102),Z2122,Z2122⟩,⟨(R u63 Z3025 63),Z6714,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4423,Z7763,(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),(R Z5128 u36 36),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2343,Z6063,Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z6916,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4628,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u22 Z1508 22),(R Z5479 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2536 113),Z6203,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,Z7057,Z3464,Z3464⟩⟩,⟨⟨Z719,Z4845,Z719,Z719⟩,⟨(R u104 Z1845 104),(R Z5712 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2738 113),(R Z6492 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3699,(R Z7234 u92 92),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4085 u102 102),Z7620,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5007,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z5864,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u44 Z3091 44),Z6747,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z349,Z4492,Z349,Z349⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5153 u36 36),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u42 Z2360 42),Z6100,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3261 127),(R Z6959 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z593,Z4698,Z593,Z593⟩,⟨(R u90 Z1545 90),(R Z5598 u36 36),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2569 113),Z6256,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3542,(R Z7110 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z746 79),(R Z4868 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1896,Z5741,Z1896,Z1896⟩,⟨(R u63 Z2815 63),Z6540,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3764,Z7264,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7349,(R u65 Z22 65)⟩,⟨(R u79 Z786 79),Z4900,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,(R Z5775 u36 36),Z1977,Z1977⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6591,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z189,(R Z4155 u102 102),(R Z7666 u92 92),Z189⟩,⟨(R u54 (R u22 Z1095 22) 54),Z5030,(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨(R Z2238 u108 108),Z5991,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3163 127),Z6836,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4552,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u92 92),Z5188,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6136,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),Z6991,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4743,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5653 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6336,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,Z7159,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R Z7433 u92 92),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4954,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2073 104),(R Z5794 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u42 Z2968 42),Z6662,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u22 Z261 22),Z4326,Z7719,(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5056,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2303,Z6031,Z2303,Z2303⟩,⟨Z3222,Z6900,Z3222,Z3222⟩⟩,⟨⟨(R Z480 u26 26),(R Z4598 u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1482,Z5460,Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6176,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,Z7035,Z3380,Z3380⟩⟩,⟨⟨Z707,(R Z4803 u36 36),Z707,Z707⟩,⟨(R Z1788 u36 36),(R Z5678 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2687,(R Z6455 u92 92),Z2687,Z2687⟩,⟨Z3649,Z7201,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z87,Z4038,Z7589,Z87⟩,⟨Z960,Z4991,Z960,Z960⟩,⟨(R Z2134 u106 106),Z5824,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3050 127),Z6721,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4431 u36 36),Z7807,(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),Z5137,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2348,Z6071,Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z6922,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4638,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u22 Z1515 22),Z5498,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2540 113),Z6219,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,Z7067,Z3489,Z3489⟩⟩,⟨⟨Z723,Z4851,Z723,Z723⟩,⟨(R u104 Z1851 104),(R Z5716 u36 36),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2745 113),Z6499,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3729,Z7239,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z141,Z4098,Z7631,Z141⟩,⟨Z1063,Z5011,Z1063,Z1063⟩,⟨(R u44 (R u42 Z2151 42) 44),Z5869,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R Z3118 u108 108),Z6753,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z374 u24 24),Z4510,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5157 u102 102),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2364,Z6106,Z2364,Z2364⟩,⟨(R u63 Z3266 63),Z6968,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4708,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5605,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z6279,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3559,(R Z7117 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z750 79),(R Z4873 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1913,Z5748,Z1913,Z1913⟩,⟨(R u127 Z2840 127),Z6554,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3774,Z7287,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,Z7359,(R u65 Z26 65)⟩,⟨(R u79 Z790 79),Z4906,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z2004 104),(R Z5779 u36 36),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2932 49),Z6600,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4168,(R Z7684 u92 92),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z5043,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5999,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3175,Z6842,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),(R Z4560 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,Z5192,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6147,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z6997,Z3317,Z3317⟩⟩,⟨⟨Z689,Z4749,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5661,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,Z6347,Z2658,Z2658⟩,⟨Z3618,Z7173,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4008,Z7443,(R u1 Z43 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4958,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5805 u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u90 Z2995 90),Z6672,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z269,(R Z4336 u102 102),Z7731,Z269⟩,⟨(R u88 Z1228 88),Z5099,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2326,Z6038,Z2326,Z2326⟩,⟨(R Z3227 u118 118),(R Z6905 u92 92),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z496,(R Z4606 u102 102),Z496,Z496⟩,⟨Z1495,(R Z5465 u36 36),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z6191,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z7042,Z3397,Z3397⟩⟩,⟨⟨Z711,Z4810,Z711,Z711⟩,⟨Z1799,Z5703,Z1799,Z1799⟩,⟨(R u84 Z2691 84),(R Z6470 u92 92),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3665,Z7221,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,Z7597,(R u1 Z92 1)⟩,⟨(R u84 Z999 84),Z4998,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z5833,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u127 Z3061 127),Z6728,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4464,Z7850,(R u79 Z328 79)⟩,⟨(R u90 Z1321 90),Z5144,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2352,Z6080,Z2352,Z2352⟩,⟨(R u127 Z3253 127),Z6929,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4648,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1529,Z5506,Z1529,Z1529⟩,⟨(R u49 Z2544 49),Z6230,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,Z7081,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4859 u36 36) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1860,(R Z5721 u102 102),Z1860,Z1860⟩,⟨(R u54 Z2767 54),Z6523,(R u54 Z2767 54),(R u54 Z2767 54)⟩,⟨Z3739,Z7245,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4108,(R Z7639 u92 92),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1070 u86 86),(R Z5016 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2155 42),Z5954,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z6781 u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4520 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1349,(R Z5162 u102 102),Z1349,Z1349⟩,⟨Z2368,Z6120,Z2368,Z2368⟩,⟨(R u63 Z3270 63),(R Z6973 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z618,Z4718,Z618,Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5613 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),Z6292,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3575,Z7122,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z757 79),Z4878,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1922 u102 102),Z5752,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z6559,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3800,Z7296,Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31844 ok31844)
