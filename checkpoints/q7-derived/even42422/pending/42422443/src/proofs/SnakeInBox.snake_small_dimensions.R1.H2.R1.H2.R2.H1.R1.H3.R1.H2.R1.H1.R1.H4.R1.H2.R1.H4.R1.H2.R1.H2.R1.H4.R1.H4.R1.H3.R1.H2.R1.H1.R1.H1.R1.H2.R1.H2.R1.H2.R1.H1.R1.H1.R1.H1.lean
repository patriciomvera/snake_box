import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s25757 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860468) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 123156980039726) (lf 15100813469) (lf 15100813469)) (node (lf 132506252353743) (lf 129753513033766) (lf 132506252353743) (lf 132506252353743)) (lf 8389304373)) (node (node (lf 92368171745412) (lf 85771570872336) (lf 92368171745412) (lf 92368171745412)) (node (lf 1360147563759878158) (lf 622656) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 6510272597) (lf 114361155321906) (lf 6510272597) (lf 6510272597)) (lf 2056431)) (node (node (lf 7674566190327676371080) (lf 116553870213144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11585104750433446281242) (lf 9298167936022699835476) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709890896033) (lf 8117504252211544850506) (lf 123709890896033) (lf 123709890896033)) (lf 3391803)) (node (node (lf 12550627467) (lf 113260167282716) (lf 12550627467) (lf 12550627467)) (node (lf 1035941177349128326) (lf 120955675049996) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16846266603) (lf 3187075))) (node (node (node (lf 1335435) (lf 1335360) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 116553870213172) (lf 127005338443943) (lf 127005338443943)) (node (lf 133605092925651) (lf 103366038880306) (lf 133605092925651) (lf 133605092925651)) (lf 17181884648)) (node (node (lf 13624500363) (lf 981863889644290064) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 1135023662652096576) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139083) (lf 127555966140476) (lf 138003542139083) (lf 138003542139083)) (lf 3162371)) (node (node (lf 12013756563) (lf 119852807847960) (lf 12013756563) (lf 12013756563)) (node (lf 1126002723126591642) (lf 7674512142180183867400) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1892547) (lf 3342661)) (node (node (lf 85837127663781805736230924) (lf 9298140883638609985564) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535388921925) (lf 7453376395475658784780) (lf 44535388921925) (lf 44535388921925)) (lf 16175177957) (lf 89619861962768))) (node (node (node (lf 13221601413) (lf 15033983072) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 131948912148532) (lf 101716168335497) (lf 101716168335497)) (node (lf 696403) (lf 120958896275516) (lf 696403) (lf 696403)) (lf 16846250203)) (node (node (lf 10537279629) (lf 85767007469592) (lf 10537279629) (lf 10537279629)) (node (lf 65424633258023) (lf 123159127523406) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605901) (lf 129757942218856) (lf 68725718605901) (lf 68725718605901)) (lf 3490065)) (node (node (lf 116558702747794) (lf 7822176177757792567324) (lf 116558702747794) (lf 116558702747794)) (node (lf 138551150198940) (lf 120955406614536) (lf 138551150198940) (lf 138551150198940)) (lf 15638241477) (lf 3211609)) (node (node (lf 121508719730829) (lf 11274911784) (lf 121508719730829) (lf 121508719730829)) (node (lf 59929625468997) (lf 114359142055956) (lf 59929625468997) (lf 59929625468997)) (lf 16040714415) (lf 117660831105048))) (node (node (node (lf 13355901063) (lf 981901277938794580) (lf 13355901063) (lf 13355901063)) (node (lf 15772115115) (lf 954863182198341686) (lf 15772115115) (lf 15772115115)) (node (lf 120960574963908) (lf 129757942218856) (lf 120960574963908) (lf 120960574963908)) (lf 1153060609606910172)) (node (node (lf 1187857) (lf 102258474123288) (lf 1187857) (lf 1187857)) (node (lf 31339772813353) (lf 138553498501216) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766869) (lf 8117477222917199183932) (lf 139103053766869) (lf 139103053766869)) (lf 3162407)) (node (node (lf 1677893641) (lf 1134992876326256668) (lf 1677893641) (lf 1677893641)) (node (lf 11953868503918561476612) (lf 1146892) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1908841) (lf 3211625)) (node (node (lf 1269911) (lf 8265096200508301541416) (lf 1269911) (lf 1269911)) (node (lf 1071971074416656582) (lf 7674728321559367811092) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 141303419314385) (lf 1134996726765027356)))) (node (node (node (node (lf 155655) (lf 100066497495094) (lf 155655) (lf 155655)) (node (lf 352291) (lf 1008901980485681198) (lf 352291) (lf 352291)) (node (lf 131956429430990) (lf 1458226) (lf 131956429430990) (lf 131956429430990)) (lf 7986667575)) (node (node (lf 2885787659) (lf 8855193839290336739344) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 14630469696) (lf 131403384971431) (lf 131403384971431)) (node (lf 189122443133012) (lf 108863999754296) (lf 189122443133012) (lf 189122443133012)) (lf 8658067569)) (node (node (lf 936836693155217544) (lf 138546787123224) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001394393267) (lf 76974940848136) (lf 138001394393267) (lf 138001394393267)) (lf 1153045214430625952) (lf 3375425)) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 50033081294923) (lf 8560117989505461846028) (lf 50033081294923) (lf 50033081294923)) (lf 16040943787) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 123156241842240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 138546787123252) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133604958691475) (lf 114361155321906) (lf 133604958691475) (lf 133604958691475)) (lf 140753999036600)) (node (node (lf 42333143965709) (lf 9664299024) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376620322978) (lf 1135026961187029056) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855771) (lf 115461874925636) (lf 138003407855771) (lf 138003407855771)) (lf 3318163)) (node (node (lf 1220629) (lf 954876376337989656) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 97865662087176) (lf 68723839311931) (lf 68723839311931)) (lf 1925283) (lf 3162443)) (node (node (lf 103914386186381) (lf 7822203205952626606120) (lf 103914386186381) (lf 103914386186381)) (node (lf 51132458688581) (lf 8707773006888699510796) (lf 51132458688581) (lf 51132458688581)) (lf 1957999) (lf 981874338628845584))) (node (node (node (lf 1006706695) (lf 16912769148) (lf 1006706695) (lf 1006706695)) (node (lf 101166412513416) (lf 1008922871206674484) (lf 101166412513416) (lf 101166412513416)) (node (lf 6241820741) (lf 114362363281476) (lf 6241820741) (lf 6241820741)) (lf 2072701)) (node (node (lf 3154255887) (lf 92362466721816) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 119860995244116) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 7748515317645549535288) (lf 68725987057749) (lf 68725987057749)) (lf 3326229)) (node (node (lf 1237015) (lf 783712100559470620) (lf 1237015) (lf 1237015)) (node (lf 1441222253865304096) (lf 8117414143935113560072) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 7047274535) (lf 3490139)) (node (node (lf 8117414157133615939724) (lf 119858042454056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 100344827939109294114947084) (lf 103364025614356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722695761) (lf 89620667072540))) (node (node (node (lf 13745036271621) (lf 1135024764781297750) (lf 13745036271621) (lf 13745036271621)) (node (lf 15906349227) (lf 138550679928886) (lf 15906349227) (lf 15906349227)) (node (lf 990909030104334484) (lf 120957419880486) (lf 990909030104334484) (lf 990909030104334484)) (lf 1139548160517701820)) (node (node (lf 10035389073414974177288) (lf 116553870114840) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772715033) (lf 981901273039798348) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709890928797) (lf 8707854098070271393852) (lf 123709890928797) (lf 123709890928797)) (lf 3244331)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 125358554259650) (lf 107761535320076) (lf 125358554259650) (lf 125358554259650)) (lf 1621353597059760168) (lf 3260781)) (node (node (lf 1318945) (lf 8265123222106065813544) (lf 1318945) (lf 1318945)) (node (lf 1071970524325265550) (lf 7748542319452104507412) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1153054011731804368) (lf 981877088682983464)))) (node (node (node (node (lf 1138821) (lf 1080963977066709046) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 1008906378532012084) (lf 1466531) (lf 1466531)) (node (lf 1080987069898670224) (lf 1622086) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023607)) (node (node (lf 9597722763) (lf 954842291477315600) (lf 9597722763) (lf 9597722763)) (node (lf 130853629149326) (lf 113254932774976) (lf 130853629149326) (lf 130853629149326)) (node (lf 67626206978123) (lf 120958627840056) (lf 67626206978123) (lf 67626206978123)) (lf 8657969217)) (node (node (lf 5570207763) (lf 14362001432) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 6936606350433440595976) (lf 102816351084699) (lf 102816351084699)) (lf 106994141370981130044981282) (lf 3506497)) (node (node (lf 33537050976269) (lf 981870486714155036) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410416439435) (lf 7674692288364302270476) (lf 120410416439435) (lf 120410416439435)) (lf 9224444023324234301610) (lf 3506559))) (node (node (node (lf 4630585349) (lf 1597516) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 14362001460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056162730178) (lf 103366441533496) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8389615675)) (node (node (lf 9887797112474236461066) (lf 123154966773776) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3825639475) (lf 14227767372) (lf 3825639475) (lf 3825639475)) (node (lf 1126020317460381850) (lf 129755660517446) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326217)) (node (node (lf 46732801155093) (lf 1080980466318344216) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221977629) (lf 114358336749576) (lf 35738221977629) (lf 35738221977629)) (lf 1876069) (lf 3359055)) (node (node (lf 103914654638229) (lf 100066832859176) (lf 103914654638229) (lf 103914654638229)) (node (lf 51132458688525) (lf 93468420816916) (lf 51132458688525) (lf 51132458688525)) (lf 16175194347) (lf 100066497314840))) (node (node (node (lf 4765048839) (lf 119857706909772) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 1080981565829988404) (lf 1400875) (lf 1400875)) (node (lf 696341) (lf 127556637229126) (lf 696341) (lf 696341)) (lf 114852675792889672121417788)) (node (node (lf 9731956871) (lf 963862685005709336) (lf 9731956871) (lf 9731956871)) (node (lf 135801968418983) (lf 119861129461846) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 8707773031077955321912) (lf 68725987057693) (lf 68725987057693)) (lf 3391773)) (node (node (lf 12282159251) (lf 85766202359836) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 8707854069482969071624) (lf 614467) (lf 614467)) (lf 15638257863) (lf 3473761)) (node (node (lf 270351) (lf 927833887450169384) (lf 270351) (lf 270351)) (node (lf 12322920481182758518798) (lf 120956211920916) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 13577380161132323242064) (lf 10940022812))) (node (node (node (lf 9740061023700435124228) (lf 1135030262339436640) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15839232170) (lf 12482773050) (lf 15839232170) (lf 15839232170)) (node (lf 5839151127) (lf 7674692302657953431590) (lf 5839151127) (lf 5839151127)) (lf 1056879)) (node (node (lf 79724190736521) (lf 12214255640) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737953443865) (lf 1008926169741606988) (lf 35737953443865) (lf 35737953443865)) (node (lf 1008927827197329564) (lf 8117477227315245695044) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3162419)) (node (node (lf 3959644179) (lf 10469507100) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 129751768203276) (lf 1630279) (lf 1630279)) (lf 15638241449) (lf 3482023)) (node (node (lf 6509830173) (lf 11677368366) (lf 6509830173) (lf 6509830173)) (node (lf 44535523155985) (lf 8117513229723985657876) (lf 44535523155985) (lf 44535523155985)) (lf 7718199347) (lf 13087653934)))) (node (node (node (node (lf 1138823) (lf 927843788759089210) (lf 1138823) (lf 1138823)) (node (lf 56628540137479) (lf 1008908577555300404) (lf 56628540137479) (lf 56628540137479)) (node (lf 102157552558725185994768402) (lf 1802332) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577781943)) (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 131948912148544) (lf 32439284441139) (lf 32439284441139)) (node (lf 12765696388745191309338) (lf 108864268189756) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 17249050849)) (node (node (lf 12013707411) (lf 16912449560) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 8707493781512778776584) (lf 846779546229620890) (lf 846779546229620890)) (lf 1876163) (lf 3195205)) (node (node (lf 85835946946058649289785356) (lf 8265096193911231774748) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 981897982089117834) (lf 7674728317161321299980) (lf 981897982089117834) (lf 981897982089117834)) (lf 13429734148749317144652) (lf 837759150552727568))) (node (node (node (lf 9463472261) (lf 14362894422) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 16912449588) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 127555697705016) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599003)) (node (node (lf 9731940491) (lf 981863889644388368) (lf 9731940491) (lf 9731940491)) (node (lf 3825639445) (lf 16107044940) (lf 3825639445) (lf 3825639445)) (node (lf 68725987057755) (lf 120960238452816) (lf 68725987057755) (lf 68725987057755)) (lf 3375377)) (node (node (lf 117108525670547) (lf 1135039055815114776) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107357) (lf 103363220307976) (lf 12685107357) (lf 12685107357)) (lf 893029) (lf 3162451)) (node (node (lf 121508719763613) (lf 11274813480) (lf 121508719763613) (lf 121508719763613)) (node (lf 44535388872717) (lf 103364025614356) (lf 44535388872717) (lf 44535388872717)) (lf 16040943823) (lf 1597464))) (node (node (node (lf 13355786375) (lf 1008919577168183374) (lf 13355786375) (lf 13355786375)) (node (lf 12550791339) (lf 1135030259721961524) (lf 12550791339) (lf 12550791339)) (node (lf 121510330785989) (lf 129755928952906) (lf 121510330785989) (lf 121510330785989)) (lf 141304224653533)) (node (node (lf 13892706443) (lf 95661001654296) (lf 13892706443) (lf 13892706443)) (node (lf 1107986675685179542) (lf 123159932829786) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718491165) (lf 7674728343549600366652) (lf 68725718491165) (lf 68725718491165)) (lf 3359007)) (node (node (lf 14429905047) (lf 954848888547082268) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 7453151215494289850380) (lf 1663171) (lf 1663171)) (lf 16577781959) (lf 3162467)) (node (node (lf 1288047087359016974) (lf 1008898681950797864) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 131405666967751) (lf 7748461254658811691028) (lf 131405666967751) (lf 131405666967751)) (lf 132507192074449) (lf 963877533110681628))) (node (node (node (lf 92918464454791) (lf 9663873040) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (node (lf 135254360342726) (lf 114360618450986) (lf 135254360342726) (lf 135254360342726)) (lf 2105595)) (node (node (lf 114908697043081) (lf 1080966172666970136) (lf 114908697043081) (lf 114908697043081)) (node (lf 1531963) (lf 8265105231896812109908) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 8117513256112264724548) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 12550643867) (lf 1008892084880932892) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 103363488743436) (lf 127008023109831) (lf 127008023109831)) (lf 7315742795) (lf 3277173)) (node (node (lf 4362346513) (lf 819750794793762862) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192781) (lf 103365233573926) (lf 62128917192781) (lf 62128917192781)) (lf 16846315699) (lf 10939367476))))) (node (node (node (node (node (lf 90117) (lf 837769597188259894) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 138550143057966) (lf 15100813457) (lf 15100813457)) (node (lf 123709085573265) (lf 1392682) (lf 123709085573265) (lf 123709085573265)) (lf 1675407238753976404)) (node (node (lf 92368641532038) (lf 92368640737296) (lf 92368641532038) (lf 92368641532038)) (node (lf 1360147563759845390) (lf 13825065024) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 5839167513) (lf 120958225186866) (lf 5839167513) (lf 5839167513)) (lf 2023663)) (node (node (lf 936828446616682632) (lf 117653516058648) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11585104750433446215706) (lf 9298239993616737894484) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140752589652176) (lf 8707800062571324244042) (lf 140752589652176) (lf 140752589652176)) (lf 3440955)) (node (node (lf 14698111115) (lf 116558702215196) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 129751768203276) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726091) (lf 3219847))) (node (node (node (lf 1597579) (lf 10939367488) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 119852807749684) (lf 100616656707719) (lf 100616656707719)) (node (lf 118211795902611) (lf 107764085456946) (lf 118211795902611) (lf 118211795902611)) (lf 140753999036600)) (node (node (lf 7453250302387237781643) (lf 1008885487811166224) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 1008923970718318656) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733373595) (lf 129754989428796) (lf 121510733373595) (lf 121510733373595)) (lf 3187075)) (node (node (lf 14161240211) (lf 123151745384472) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 8117233999950018412552) (lf 1548349) (lf 1548349)) (lf 1892515) (lf 3162439)) (node (node (lf 86322065875085) (lf 8855446047466539712540) (lf 86322065875085) (lf 86322065875085)) (node (lf 51132727140427) (lf 7674755338759085572108) (lf 51132727140427) (lf 51132727140427)) (lf 16980517101) (lf 927831143100301328))) (node (node (node (lf 13221666949) (lf 16107462768) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 138546787221556) (lf 128105521160359) (lf 128105521160359)) (node (lf 5704933397) (lf 127555966140476) (lf 5704933397) (lf 5704933397)) (lf 16846250171)) (node (node (lf 10537246853) (lf 954848888546885656) (lf 10537246853) (lf 10537246853)) (node (lf 11437233557518980268054) (lf 131955220676686) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 51133398229021) (lf 7674692309255023198258) (lf 51133398229021) (lf 51133398229021)) (lf 3522833)) (node (node (lf 116558232961156) (lf 8043537106642709839900) (lf 116558232961156) (lf 116558232961156)) (node (lf 1441187618913452064) (lf 129751499767816) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 15906676933) (lf 3359067)) (node (node (lf 6936696433977169445004) (lf 113260972589096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 51132458639373) (lf 120956211920916) (lf 51132458639373) (lf 51132458639373)) (lf 8855513644349823500462) (lf 131952334995480))) (node (node (node (lf 13356032135) (lf 1008922875703066708) (lf 13356032135) (lf 13356032135)) (node (lf 15771984011) (lf 12214435894) (lf 15771984011) (lf 15771984011)) (node (lf 990909030104334484) (lf 103365233573926) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153060609606910140)) (node (node (lf 9346855575561) (lf 4295393304) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813337) (lf 138554572243056) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733455517) (lf 8707773033276978577468) (lf 121510733455517) (lf 121510733455517)) (lf 3424553)) (node (node (lf 3825410069) (lf 100066027552796) (lf 3825410069) (lf 3825410069)) (node (lf 11953940561512599404548) (lf 97865930522636) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 62129454227497) (lf 3309929)) (node (node (lf 1269903) (lf 8855392010868080934952) (lf 1269903) (lf 1269903)) (node (lf 936862535504150670) (lf 7748515297854340235284) (lf 936862535504150670) (lf 936862535504150670)) (lf 1153054011731837160) (lf 837761900606865448)))) (node (node (node (node (lf 286739) (lf 927841589735833654) (lf 286739) (lf 286739)) (node (lf 417827) (lf 12214255668) (lf 417827) (lf 417827)) (node (lf 123159329751184) (lf 1507384) (lf 123159329751184) (lf 123159329751184)) (lf 2023667)) (node (node (lf 5033271307) (lf 95667175669776) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 15033172032) (lf 131403384971407) (lf 131403384971407)) (node (lf 1549291054145634328) (lf 111063023042616) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8658067553)) (node (node (lf 1204243) (lf 622616) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 6124949611188743929864) (lf 103916399583387) (lf 103916399583387)) (lf 140752589553824) (lf 3408193)) (node (node (lf 15944730714125) (lf 131951865233436) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 8707691942095406694412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846250187) (lf 3539325))) (node (node (node (lf 1089541) (lf 131952334995520) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 622644) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410953375891) (lf 115460666966066) (lf 120410953375891) (lf 120410953375891)) (lf 17181769912)) (node (node (lf 9887580933094851559428) (lf 113259361976336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089971177395601554) (lf 1080987063388209216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990912328639266970) (lf 120959433146436) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178761)) (node (node (lf 29139004465171) (lf 1008919572671741976) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064504349) (lf 101164197019656) (lf 33539064504349) (lf 33539064504349)) (lf 1990851) (lf 3195211)) (node (node (lf 121506572230797) (lf 11274715176) (lf 121506572230797) (lf 121506572230797)) (node (lf 59928551710789) (lf 8117504218126684389388) (lf 59928551710789) (lf 59928551710789)) (lf 7584211023) (lf 1008895936393117712))) (node (node (node (lf 1543577607) (lf 16912449603) (lf 1543577607) (lf 1543577607)) (node (lf 127555698237606) (lf 1080980466318344244) (lf 127555698237606) (lf 127555698237606)) (node (lf 761941) (lf 120959433146436) (lf 761941) (lf 761941)) (lf 8389501021)) (node (node (lf 5301739535) (lf 11274616856) (lf 5301739535) (lf 5301739535)) (node (lf 101717107859607) (lf 123159530176596) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 8117450199120411656248) (lf 53332555767837) (lf 53332555767837)) (lf 3424537)) (node (node (lf 3691192343) (lf 783712101364776988) (lf 3691192343) (lf 3691192343)) (node (lf 1441222253865271328) (lf 7748515291257270468616) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 6912794663) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 123156577386536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1695823) (lf 107762072190996) (lf 1695823) (lf 1695823)) (lf 111225898279995991999184976) (lf 819744752848519196))) (node (node (node (lf 22541666230281) (lf 1008926174237950042) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906201741) (lf 954863182198439990) (lf 15906201741) (lf 15906201741)) (node (lf 120960574849172) (lf 6936804525309719674918) (lf 120960574849172) (lf 120960574849172)) (lf 1153060608667254972)) (node (node (lf 10035389081661512728588) (lf 123151745187864) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953542185) (lf 1008922871206674508) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218653) (lf 7453376426261984362564) (lf 139103322218653) (lf 139103322218653)) (lf 3309867)) (node (node (lf 1946378259) (lf 837755297698627612) (lf 1946378259) (lf 1946378259)) (node (lf 116561454579844) (lf 111060070252556) (lf 116561454579844) (lf 116561454579844)) (lf 16175145191) (lf 3285391)) (node (node (lf 2214830105) (lf 8855446054063609479208) (lf 2214830105) (lf 2214830105)) (node (lf 1712209) (lf 8117477200926966628372) (lf 1712209) (lf 1712209)) (lf 1153054011597586640) (lf 1008898686447255592)))) (node (node (node (node (lf 1204357) (lf 1135007172595253302) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 12482723892) (lf 1368103) (lf 1368103)) (node (lf 131956429430928) (lf 1654858) (lf 131956429430928) (lf 131956429430928)) (lf 16577880279)) (node (node (lf 10403029131) (lf 1008885487811067920) (lf 10403029131) (lf 10403029131)) (node (lf 130853629116558) (lf 116553870311488) (lf 130853629116558) (lf 130853629116558)) (node (lf 51133398212635) (lf 127555697705016) (lf 51133398212635) (lf 51133398212635)) (lf 8657838145)) (node (node (lf 5570453523) (lf 14630469656) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 7231754255613330292744) (lf 138001260109995) (lf 138001260109995)) (lf 1892581) (lf 3522881)) (node (node (lf 51129237020685) (lf 1008892084881031196) (lf 51129237020685) (lf 51129237020685)) (node (lf 129206509461643) (lf 8117414146134136815628) (lf 129206509461643) (lf 129206509461643)) (lf 1941613) (lf 734172510832263184))) (node (node (node (lf 1409392645) (lf 13826023502) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 14630469684) (lf 1384489) (lf 1384489)) (node (lf 8043744303020015894674) (lf 107764488110136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8255135803)) (node (node (lf 9887797112474035109892) (lf 131951059927056) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 4094074931) (lf 14362001484) (lf 4094074931) (lf 4094074931)) (node (lf 1810525) (lf 114362765934666) (lf 1810525) (lf 1810525)) (lf 3178765)) (node (node (lf 46732801187861) (lf 1135023662652096536) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311925) (lf 120955406614536) (lf 68723839311925) (lf 68723839311925)) (lf 7315726437) (lf 3408207)) (node (node (lf 121506840682645) (lf 819747496258879528) (lf 121506840682645) (lf 121506840682645)) (node (lf 59928551710733) (lf 1212436) (lf 59928551710733) (lf 59928551710733)) (lf 16175194343) (lf 10939269144))) (node (node (node (lf 9597689991) (lf 123156241842252) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380318601250) (lf 1008926169741606964) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241820741) (lf 114362765934666) (lf 6241820741) (lf 6241820741)) (lf 139105067180253)) (node (node (lf 11745239183) (lf 1008898681950502936) (lf 11745239183) (lf 11745239183)) (node (lf 828762948696850582) (lf 123159664394326) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718556749) (lf 8707800052675719594040) (lf 68725718556749) (lf 68725718556749)) (lf 3473693)) (node (node (lf 14429642899) (lf 10469408796) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 81373255860236) (lf 680003) (lf 680003)) (lf 15638257831) (lf 3490145)) (node (node (lf 221207) (lf 954855485617045544) (lf 221207) (lf 221207)) (node (lf 114912858300615) (lf 129752305074196) (lf 114912858300615) (lf 114912858300615)) (lf 13577380161132323209296) (lf 13087506460))) (node (node (node (lf 9740061028098481635332) (lf 1135039058432458864) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15839084684) (lf 102259682181178) (lf 15839084684) (lf 15839084684)) (node (lf 135804116164807) (lf 8117414160427787976742) (lf 135804116164807) (lf 135804116164807)) (lf 1007735)) (node (node (lf 114908697059469) (lf 100060658843672) (lf 114908697059469) (lf 114908697059469)) (node (lf 11511025036863824265240) (lf 1135026961187029068) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1135030266232520860) (lf 8707773037675025088580) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227955)) (node (node (lf 6107389979) (lf 85767007764508) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 6789149493632830849036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16175145129) (lf 3506545)) (node (node (lf 2214797329) (lf 95662612316206) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192783) (lf 8707854076080038838292) (lf 62128917192783) (lf 62128917192783)) (lf 16577880275) (lf 102265520603188)))) (node (node (node (node (lf 1204359) (lf 1008908582051905594) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1135009369000722484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438002440724053245970) (lf 1900648) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577650871)) (node (node (lf 13624270987) (lf 9664200720) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 138546787221568) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439179) (lf 111063291478076) (lf 121510733439179) (lf 121510733439179)) (lf 2105585)) (node (node (lf 14161191059) (lf 113254932774936) (lf 14161191059) (lf 14161191059)) (node (lf 1126003273486450858) (lf 81372987424776) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1876131) (lf 3227973)) (node (node (lf 85837127663781805736280084) (lf 8855392004271011168284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053955576127045770) (lf 7748515293456293724172) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 13429788191944845590604) (lf 89619861864464))) (node (node (node (lf 10000343173) (lf 14631067738) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999369) (lf 116553870311476) (lf 57728185999369) (lf 57728185999369)) (node (lf 1744981) (lf 107764756545596) (lf 1744981) (lf 1744981)) (lf 16980598971)) (node (node (lf 10537246859) (lf 783712100156669976) (lf 10537246859) (lf 10537246859)) (node (lf 4094074901) (lf 16912449612) (lf 4094074901) (lf 4094074901)) (node (lf 53332555816989) (lf 129756331606096) (lf 53332555816989) (lf 53332555816989)) (lf 3408145)) (node (node (lf 117108525670533) (lf 756690502795198492) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091067) (lf 107761266884616) (lf 16980091067) (lf 16980091067)) (lf 7315693637) (lf 3195219)) (node (node (lf 103914386137229) (lf 92364077531176) (lf 103914386137229) (lf 103914386137229)) (node (lf 59929625501773) (lf 107762072190996) (lf 59929625501773) (lf 59929625501773)) (lf 16040943791) (lf 10939367448))) (node (node (node (lf 11208351879) (lf 1080977171206242382) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 1135039055815114804) (lf 11745452171) (lf 11745452171)) (node (lf 121510330785941) (lf 127557308317776) (lf 121510330785941) (lf 121510330785941)) (lf 141304224653501)) (node (node (lf 11745222791) (lf 95661806960664) (lf 11745222791) (lf 11745222791)) (node (lf 1107986125593821334) (lf 131956025983066) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709890978005) (lf 8117450201319434911804) (lf 123709890978005) (lf 123709890978005)) (lf 3408159)) (node (node (lf 963870385950048390) (lf 981870486713958428) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 7674512144379207122956) (lf 1728707) (lf 1728707)) (lf 16577781927) (lf 3195235)) (node (node (lf 1319067) (lf 1134999473396219944) (lf 1319067) (lf 1319067)) (node (lf 114912858267791) (lf 8117396136133673811988) (lf 114912858267791) (lf 114912858267791)) (lf 141303419347177) (lf 981874339434151964))) (node (node (node (lf 92918464454789) (lf 79169937670160) (lf 92918464454789) (lf 92918464454789)) (node (lf 25841409253391) (lf 138550948364346) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211594469526) (lf 120957688315946) (lf 118211594469526) (lf 118211594469526)) (lf 2105591)) (node (node (lf 114909770817677) (lf 1135009369000722456) (lf 114909770817677) (lf 114909770817677)) (node (lf 33539064487979) (lf 8855401042256591503444) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321745) (lf 8707809066472044118084) (lf 6510321745) (lf 6510321745)) (lf 3506487)) (node (node (lf 14698127515) (lf 1080949679992602652) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 107761535320076) (lf 118211393151111) (lf 118211393151111)) (lf 7315742763) (lf 3309941)) (node (node (lf 6509830161) (lf 11677466670) (lf 6509830161) (lf 6509830161)) (node (lf 53331750395921) (lf 114360350015526) (lf 53331750395921) (lf 53331750395921)) (lf 16309182643) (lf 119857706909748))))) (node (node (node (node (node (lf 155653) (lf 100066497396790) (lf 155653) (lf 155653)) (node (lf 123156108116112) (lf 954858784151928878) (lf 123156108116112) (lf 123156108116112)) (node (lf 132505178595473) (lf 97867943788586) (lf 132505178595473) (lf 132505178595473)) (lf 1675401740256182324)) (node (node (lf 92368641532036) (lf 7822176171160722800656) (lf 92368641532036) (lf 92368641532036)) (node (lf 11142328842320922066958) (lf 14227767360) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510272537) (lf 103366441533496) (lf 6510272537) (lf 6510272537)) (lf 140754267586798)) (node (node (lf 936836693155233932) (lf 123151745286168) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399648939) (lf 8855446079352376918102) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709823778976) (lf 8707809069770579001418) (lf 123709823778976) (lf 123709823778976)) (lf 3506491)) (node (node (lf 14698373275) (lf 117658213859356) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 7231952416195958210572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906726059) (lf 3391869))) (node (node (node (lf 1335443) (lf 113260637044800) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 123151745286196) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361361107) (lf 108863597101106) (lf 133605361361107) (lf 133605361361107)) (lf 17181884600)) (node (node (lf 1155085) (lf 1080943082922835984) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 1080981565829988416) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139035) (lf 111063828348996) (lf 138003542139035) (lf 138003542139035)) (lf 3219847)) (node (node (lf 14161436819) (lf 131948912148504) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026805) (lf 91268592222216) (lf 35738222026805) (lf 35738222026805)) (lf 1990891) (lf 3211591)) (node (node (lf 103914386186389) (lf 9298167905236374257692) (lf 103914386186389) (lf 103914386186389)) (node (lf 59928820162635) (lf 7748542315054057996300) (lf 59928820162635) (lf 59928820162635)) (lf 16980484325) (lf 954852740864573456))) (node (node (node (lf 882786900221427845) (lf 16107724912) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128104447402121) (lf 954876376337989684) (lf 128104447402121) (lf 128104447402121)) (node (lf 5704933445) (lf 129754989428796) (lf 5704933445) (lf 5704933445)) (lf 16846119099)) (node (node (lf 702640716170477700) (lf 1008892084880637976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512781245968695318) (lf 138552290541646) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718605853) (lf 7453367412465659838520) (lf 68725718605853) (lf 68725718605853)) (lf 3178773)) (node (node (lf 954848892909928580) (lf 8264898035527627112476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1441222253865304120) (lf 7231952413996934955016) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 129757943210180) (lf 3391835)) (node (node (lf 8117288054694580748428) (lf 116559507521576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59928551661581) (lf 127553281785876) (lf 59928551661581) (lf 59928551661581)) (lf 1974385) (lf 138549404860440))) (node (node (node (lf 7305658333200028598407) (lf 1008923977362178134) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 116560447045686) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120960574963860) (lf 108862791794726) (lf 120960574963860) (lf 120960574963860)) (lf 1153060609606779068)) (node (node (lf 44531361882121) (lf 426008) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558569) (lf 954876376337989708) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 8117504244514963456060) (lf 139103053766813) (lf 139103053766813)) (lf 3506473)) (node (node (lf 3825410057) (lf 8855256896282189807644) (lf 3825410057) (lf 3825410057)) (node (lf 11953940565910645915652) (lf 101164465455116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1621357445551800420) (lf 3178861)) (node (node (lf 1237135) (lf 9298113868637915480104) (lf 1237135) (lf 1237135)) (node (lf 1071971074416656526) (lf 8117450179329202356244) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1085498367919587536) (lf 92369916002344)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884785264377910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 100060658843700) (lf 1368227) (lf 1368227)) (node (lf 131955422773392) (lf 1540156) (lf 131955422773392) (lf 131955422773392)) (lf 2023655)) (node (node (lf 2885902347) (lf 9664102416) (lf 2885902347) (lf 2885902347)) (node (lf 96218677297294) (lf 16107044928) (lf 96218677297294) (lf 96218677297294)) (node (lf 189122443116568) (lf 114361557975096) (lf 189122443116568) (lf 189122443116568)) (lf 8658067521)) (node (node (lf 1543675923) (lf 13825064984) (lf 1543675923) (lf 1543675923)) (node (lf 138001394393259) (lf 76974940848136) (lf 138001394393259) (lf 138001394393259)) (lf 942183) (lf 3440961)) (node (node (lf 51129237069845) (lf 138548935098396) (lf 51129237069845) (lf 51129237069845)) (node (lf 99740291233316286277107722) (lf 7231970430594467725324) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16846250155) (lf 3359103))) (node (node (node (lf 872488965) (lf 138549404860480) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 13825065012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605092909203) (lf 120958225186866) (lf 133605092909203) (lf 133605092909203)) (lf 2056315)) (node (node (lf 81000833945388945089052676) (lf 116557896908816) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1089973376418857106) (lf 1135039055815114816) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1126020867820241050) (lf 129755526299716) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3211529)) (node (node (lf 29139004497941) (lf 1080977167783411736) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860085) (lf 103363220307976) (lf 68723570860085) (lf 68723570860085)) (lf 1990819) (lf 3293515)) (node (node (lf 121508719730843) (lf 954855485616848936) (lf 121508719730843) (lf 121508719730843)) (node (lf 42336231399437) (lf 8707800028486463782924) (lf 42336231399437) (lf 42336231399437)) (lf 7584210991) (lf 1080953530431176720))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (node (lf 127554691580040) (lf 1135023662652096564) (lf 127554691580040) (lf 127554691580040)) (node (lf 696389) (lf 127556503011396) (lf 696389) (lf 696389)) (lf 8389500989)) (node (node (lf 5301985295) (lf 92364077334552) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669479) (lf 131955623329876) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057741) (lf 8707746009480191049784) (lf 68725987057741) (lf 68725987057741)) (lf 3490073)) (node (node (lf 5838675991) (lf 95667980976156) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 8117450172732132589576) (lf 565315) (lf 565315)) (lf 16040927463) (lf 3375457)) (node (node (lf 8117414157133615890572) (lf 131952670539816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535523139655) (lf 111060607123476) (lf 44535523139655) (lf 44535523139655)) (lf 13577380161132323242088) (lf 837759151358033948))) (node (node (node (lf 79790579942186610048679940) (lf 1080983768276009050) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906349197) (lf 1008906378532192310) (lf 15906349197) (lf 15906349197)) (node (lf 1761367) (lf 7231952430489609371686) (lf 1761367) (lf 1761367)) (lf 1056891)) (node (node (lf 10035389081661512728584) (lf 131948911951896) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35737953542169) (lf 1080980466318344268) (lf 35737953542169) (lf 35737953542169)) (node (lf 139103053717661) (lf 7674755369545411149892) (lf 139103053717661) (lf 139103053717661)) (lf 3359023)) (node (node (lf 3959660571) (lf 8264979100320919928860) (lf 3959660571) (lf 3959660571)) (node (lf 125357547602052) (lf 114358605185036) (lf 125357547602052) (lf 125357547602052)) (lf 15638257833) (lf 3375473)) (node (node (lf 2214830097) (lf 9298167911833444024360) (lf 2214830097) (lf 2214830097)) (node (lf 53331750412365) (lf 8707773011286746021908) (lf 53331750412365) (lf 53331750412365)) (lf 942163) (lf 1134999476013858856)))) (node (node (node (node (lf 1335429) (lf 102265520652346) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 102259682132020) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 1704016) (lf 1728595) (lf 1728595)) (lf 16577880247)) (node (node (lf 11476770955) (lf 1080943082922737680) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 119852807848000) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12765561280206010400794) (lf 129754720993336) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 2105597)) (node (node (lf 10134659219) (lf 15033171992) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109979) (lf 8117197971152999383048) (lf 138001260109979) (lf 138001260109979)) (lf 1925349) (lf 3547567)) (node (node (lf 51131384569877) (lf 1134992876326453276) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314768011) (lf 8707709956493916209164) (lf 129207314768011) (lf 129207314768011)) (lf 68727060930667) (lf 89619861766160))) (node (node (node (lf 4630618117) (lf 14228414548) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 15033172020) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929188018558074372242) (lf 114361557975096) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980599027)) (node (node (lf 9887797112474236461060) (lf 138548129792016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3557187605) (lf 14630469708) (lf 3557187605) (lf 3557187605)) (node (lf 53332555817045) (lf 120959835799626) (lf 53332555817045) (lf 53332555817045)) (lf 3293453)) (node (node (lf 83418980732527781374738436) (lf 1080981565829988376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723839311901) (lf 127552476479496) (lf 68723839311901) (lf 68723839311901)) (lf 860261) (lf 3457359)) (node (node (lf 103914654638221) (lf 7822239234749645635624) (lf 103914654638221) (lf 103914654638221)) (node (lf 51132727140421) (lf 97866467393556) (lf 51132727140421) (lf 51132727140421)) (lf 16175194319) (lf 1335320))) (node (node (node (lf 10134560903) (lf 131952334995532) (lf 10134560903) (lf 10134560903)) (node (lf 10994736874783047434250) (lf 1135026961187029044) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241820693) (lf 120959835799626) (lf 6241820693) (lf 6241820693)) (lf 139105067180221)) (node (node (lf 13892722831) (lf 1080956277062172696) (lf 13892722831) (lf 13892722831)) (node (lf 1107986675685277862) (lf 131955757547606) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51132995575837) (lf 8707854095871248138296) (lf 51132995575837) (lf 51132995575837)) (lf 3490077)) (node (node (lf 12282159239) (lf 85767007666204) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 81373255860236) (lf 1614019) (lf 1614019)) (lf 16040911047) (lf 3514795)) (node (node (lf 221199) (lf 963862685006004264) (lf 221199) (lf 221199)) (node (lf 131405666967755) (lf 7231952420594004721684) (lf 131405666967755) (lf 131405666967755)) (lf 13577380161132188991568) (lf 927831143905607708))) (node (node (node (lf 9740061028098951421958) (lf 702640708586242064) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 129754989936780) (lf 1008908577555349562) (lf 129754989936780) (lf 129754989936780)) (node (lf 118211661586583) (lf 8707709970787567370278) (lf 118211661586583) (lf 118211661586583)) (lf 1007727)) (node (node (lf 114908697059465) (lf 954863182198259736) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416639145) (lf 9298113889528636407886) (lf 12416639145) (lf 12416639145)) (node (lf 1135028616763703452) (lf 8117504248913009967172) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3309875)) (node (node (lf 10537361555) (lf 954848888547180572) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 8560036924712169029644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1080992019110461608) (lf 3539313)) (node (node (lf 4362346521) (lf 954858784151732270) (lf 4362346521) (lf 4362346521)) (node (lf 53331750412305) (lf 1359910) (lf 53331750412305) (lf 53331750412305)) (lf 16577880243) (lf 10939269172)))) (node (node (node (node (lf 1335431) (lf 1080966176089964602) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 524340) (lf 100617059377319) (lf 100617059377319)) (node (lf 102158438020455122562727954) (lf 1933420) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577798329)) (node (node (lf 11476885643) (lf 79169937997840) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 963886874261880896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139091) (lf 114361826410556) (lf 138003542139091) (lf 138003542139091)) (lf 2105569)) (node (node (lf 12013723795) (lf 116553870311448) (lf 12013723795) (lf 12013723795)) (node (lf 1126003273486450842) (lf 81372987424776) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1925351) (lf 3260741)) (node (node (lf 85837127663781805736280076) (lf 9298113862040845713436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1053962173196812426) (lf 8117450174931155845132) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16175177963) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 14631329882) (lf 13221568645) (lf 13221568645)) (node (lf 1333122668064743462) (lf 119852807847988) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 6241820755) (lf 111063291478076) (lf 6241820755) (lf 6241820755)) (lf 16846315739)) (node (node (lf 86321394720901) (lf 85766202163224) (lf 86321394720901) (lf 86321394720901)) (node (lf 1499191) (lf 116562057658446) (lf 1499191) (lf 1499191)) (node (lf 51133398294605) (lf 127558113624156) (lf 51133398294605) (lf 51133398294605)) (lf 3440913)) (node (node (lf 85771907383428) (lf 92369446043676) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021021) (lf 111059801817096) (lf 139100906021021) (lf 139100906021021)) (lf 827461) (lf 3293523)) (node (node (lf 121506572181645) (lf 954855485616947240) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132727140365) (lf 108861583835156) (lf 51132727140365) (lf 51132727140365)) (lf 16040911055) (lf 13086851096))) (node (node (node (lf 13355835527) (lf 1135020366734786638) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 12214337590) (lf 15772016811) (lf 15772016811)) (node (lf 117112149942421) (lf 127557442535506) (lf 117112149942421) (lf 117112149942421)) (lf 141304224522429)) (node (node (lf 13892706439) (lf 11677319192) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 8707746011679214305340) (lf 139103322218715) (lf 139103322218715)) (lf 3473695)) (node (node (lf 1677910025) (lf 1008892084880834588) (lf 1677910025) (lf 1677910025)) (node (lf 1613893) (lf 8117234002149041668108) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 3309923)) (node (node (lf 1319063) (lf 8265069178910537269288) (lf 1319063) (lf 1319063)) (node (lf 131405666967695) (lf 7231970434992514236436) (lf 131405666967695) (lf 131405666967695)) (lf 132507057856721) (lf 1008895937198424092))) (node (node (node (lf 79174032212100) (lf 1008885487810838544) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026049810471) (lf 954865381221695546) (lf 61026049810471) (lf 61026049810471)) (node (lf 135254360342678) (lf 7674692304856976687146) (lf 135254360342678) (lf 135254360342678)) (lf 2105583)) (node (node (lf 114909770817673) (lf 524312) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439015923739) (lf 8265123246295321624660) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976316379168) (lf 8707854102468317904964) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3309881)) (node (node (lf 12550627475) (lf 1134992876326354972) (lf 12550627475) (lf 12550627475)) (node (lf 1035945575865442498) (lf 111060070252556) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7181262891) (lf 3252619)) (node (node (lf 6510092321) (lf 11677564974) (lf 6510092321) (lf 6510092321)) (node (lf 62127843418129) (lf 120957419880486) (lf 62127843418129) (lf 62127843418129)) (lf 1126035163082014898) (lf 123156241842228))))) (node (node (node (node (node (lf 90119) (lf 12215148598) (lf 90119) (lf 90119)) (node (lf 319523) (lf 963865983540887598) (lf 319523) (lf 319523)) (node (lf 132506252353681) (lf 111062083518506) (lf 132506252353681) (lf 132506252353681)) (lf 2023543)) (node (node (lf 1138699) (lf 8264898028930557345808) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 14362001472) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510256153) (lf 107764488110136) (lf 6510256153) (lf 6510256153)) (lf 2105473)) (node (node (lf 936836693155233928) (lf 131948912050200) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648923) (lf 5460866824533992112136) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589652128) (lf 8707854105766852788298) (lf 140752589652128) (lf 140752589652128)) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 119857237147676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 8117396131735627300876) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3416479))) (node (node (node (lf 1597587) (lf 119857706909760) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 131948912050228) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410819158163) (lf 111062620389426) (lf 120410819158163) (lf 120410819158163)) (lf 16510681272)) (node (node (lf 15944059559947) (lf 1134986279256588304) (lf 15944059559947) (lf 15944059559947)) (node (lf 837769598262853778) (lf 1080983764853276736) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 114362363281476) (lf 120410684874907) (lf 120410684874907)) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 138546787221528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 1114120) (lf 35738222026781) (lf 35738222026781)) (lf 1925315) (lf 3260743)) (node (node (lf 121506572230805) (lf 95668786282536) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535388921869) (lf 8117477196528920117260) (lf 44535388921869) (lf 44535388921869)) (lf 1135039063399416036) (lf 963859940119330832))) (node (node (node (lf 1105927) (lf 16912449571) (lf 1105927) (lf 1105927)) (node (lf 128105521160329) (lf 981901273039798324) (lf 128105521160329) (lf 128105521160329)) (node (lf 5704933397) (lf 111063828348996) (lf 5704933397) (lf 5704933397)) (lf 9298289549712696230074)) (node (node (lf 1171471) (lf 1080949679992307736) (lf 1171471) (lf 1171471)) (node (lf 11437512781245968597014) (lf 117661971955796) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 53332555767885) (lf 7674728341350577111096) (lf 53332555767885) (lf 53332555767885)) (lf 3293461)) (node (node (lf 116558702747780) (lf 9297915703657241051164) (lf 116558702747780) (lf 116558702747780)) (node (lf 11806492703664571351072) (lf 7674674271766769500168) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 7047274567) (lf 3473755)) (node (node (lf 8117414157133615939732) (lf 117659019165736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 59929625468941) (lf 101165002326036) (lf 59929625468941) (lf 59929625468941)) (lf 62129856913489) (lf 756694358065217564))) (node (node (node (lf 1122313) (lf 1080981569252753494) (lf 1122313) (lf 1122313)) (node (lf 12684976269) (lf 123157516910646) (lf 12684976269) (lf 12684976269)) (node (lf 117112082825364) (lf 114360350015526) (lf 117112082825364) (lf 117112082825364)) (lf 9445872513899808129212)) (node (node (lf 10035172900632860393480) (lf 5100699672) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 1080977167783411788) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218709) (lf 8707800054874742849596) (lf 139103322218709) (lf 139103322218709)) (lf 3162411)) (node (node (lf 84626873552489231146975240) (lf 837755296893321244) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 97926681115943859833552900) (lf 103363488743436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13282160193960349040680) (lf 3244397)) (node (node (lf 87971266216078) (lf 8265105207707556298792) (lf 87971266216078) (lf 87971266216078)) (node (lf 1071971074416623758) (lf 8707745989688981749780) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1153054011731837136) (lf 11275624488)))) (node (node (node (node (lf 1106053) (lf 1008906383028650038) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 954863182198259764) (lf 1400995) (lf 1400995)) (node (lf 1080987069898670224) (lf 1605700) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023639)) (node (node (lf 5033517067) (lf 79169937899536) (lf 5033517067) (lf 5033517067)) (node (lf 130853629149350) (lf 16912449600) (lf 130853629149350) (lf 130853629149350)) (node (lf 51133398278219) (lf 115461069619256) (lf 51133398278219) (lf 51133398278219)) (lf 8657969249)) (node (node (lf 3422724115) (lf 14227767320) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393243) (lf 6789032397843495747592) (lf 138001394393243) (lf 138001394393243)) (lf 942187) (lf 3473729)) (node (node (lf 51129505521685) (lf 954848888547278876) (lf 51129505521685) (lf 51129505521685)) (node (lf 129207314800843) (lf 7453331359479384997900) (lf 129207314800843) (lf 129207314800843)) (lf 15772246187) (lf 3383707))) (node (node (node (lf 1409359877) (lf 1335372) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 14227767348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361344659) (lf 127555295051826) (lf 133605361344659) (lf 133605361344659)) (lf 8389615707)) (node (node (lf 9887797105876965343236) (lf 119856431841296) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8929061901273685835922) (lf 13825065036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126020867820175514) (lf 120959567364166) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3293449)) (node (node (lf 46731190542357) (lf 1008922871206674456) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860061) (lf 107761266884616) (lf 68723570860061) (lf 68723570860061)) (lf 8929278100447367282850) (lf 3391821)) (node (node (lf 88521223348365) (lf 1008898681950601256) (lf 88521223348365) (lf 88521223348365)) (node (lf 59929625469003) (lf 8707854071681992327180) (lf 59929625469003) (lf 59929625469003)) (lf 7449731119) (lf 1134996725959720976))) (node (node (node (lf 4764803079) (lf 117658683621452) (lf 4764803079) (lf 4764803079)) (node (lf 127555698237576) (lf 1008923970718318644) (lf 127555698237576) (lf 127555698237576)) (node (lf 5704818709) (lf 129755526299716) (lf 5704818709) (lf 5704818709)) (lf 8389369917)) (node (node (lf 9731956875) (lf 954855485616750616) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 138552693194836) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555702301) (lf 7674755362948341383224) (lf 53332555702301) (lf 53332555702301)) (lf 3375389)) (node (node (lf 5838921751) (lf 837755296490618908) (lf 5838921751) (lf 5838921751)) (node (lf 581699) (lf 8707745983091911983112) (lf 581699) (lf 581699)) (lf 16577798375) (lf 3408225)) (node (node (lf 270363) (lf 138549740404776) (lf 270363) (lf 270363)) (node (lf 12322920481182758551566) (lf 114359142055956) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 13577312605488510992464) (lf 89620667170844))) (node (node (node (lf 9739988966106397196292) (lf 1080987066810892384) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12617859212) (lf 1080963973643862070) (lf 12617859212) (lf 12617859212)) (node (lf 5839151175) (lf 7453331373773036159014) (lf 5839151175) (lf 5839151175)) (lf 1056887)) (node (node (lf 10035389081661512712200) (lf 138546787024920) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339638497305) (lf 1135023662652096588) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135030266232520916) (lf 7748542345840383574084) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3506479)) (node (node (lf 6107144219) (lf 9297996768450533867548) (lf 6107144219) (lf 6107144219)) (node (lf 1026937276495052932) (lf 127552744914956) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175145189) (lf 3457393)) (node (node (lf 4362346525) (lf 95661807009838) (lf 4362346525) (lf 4362346525)) (node (lf 62127843434573) (lf 8707800032884510294036) (lf 62127843434573) (lf 62127843434573)) (lf 942131) (lf 11678277678)))) (node (node (node (node (lf 1597573) (lf 102265520750650) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 954865381221548084) (lf 56628003282983) (lf 56628003282983)) (node (lf 50033618231379) (lf 1720402) (lf 50033618231379) (lf 50033618231379)) (lf 16577781975)) (node (node (lf 13624254603) (lf 837748699823554576) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 123151745384512) (lf 1466419) (lf 1466419)) (node (lf 12765696388745191374874) (lf 107764756545596) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17249050865)) (node (node (lf 10403094675) (lf 16107044888) (lf 10403094675) (lf 10403094675)) (node (lf 138001260044443) (lf 8559919828922833928200) (lf 138001260044443) (lf 138001260044443)) (lf 1990885) (lf 3178821)) (node (node (lf 51131384569869) (lf 8043735265026314502172) (lf 51131384569869) (lf 51131384569869)) (node (lf 1053962173398212802) (lf 7453367388276404027404) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 68727060930637) (lf 819744752043212816))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 16107044916) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206032956583854226) (lf 120958627840056) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16980599019)) (node (node (lf 86321394720907) (lf 927820693310636048) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094107701) (lf 15033172044) (lf 4094107701) (lf 4094107701)) (node (lf 53332555817037) (lf 129755928952906) (lf 53332555817037) (lf 53332555817037)) (lf 3326221)) (node (node (lf 83418980840614172431630340) (lf 1080987063388209176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570810909) (lf 101164197019656) (lf 68723570810909) (lf 68723570810909)) (lf 7047258181) (lf 3490127)) (node (node (lf 121506840682637) (lf 7822257249148155150376) (lf 121506840682637) (lf 121506840682637)) (node (lf 59928820162629) (lf 101165002326036) (lf 59928820162629) (lf 59928820162629)) (lf 16175194287) (lf 548888))) (node (node (node (lf 11208302727) (lf 981897979403911246) (lf 11208302727) (lf 11208302727)) (node (lf 10994736881380117200906) (lf 1080987063388209204) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5704818709) (lf 127556905664586) (lf 5704818709) (lf 5704818709)) (lf 139105067049149)) (node (node (lf 11745222795) (lf 1134999473395925016) (lf 11745222795) (lf 11745222795)) (node (lf 1107986675685277846) (lf 138552827412566) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725718556701) (lf 7453367414664683094076) (lf 68725718556701) (lf 68725718556701)) (lf 3522845)) (node (node (lf 14429642887) (lf 927827290380206108) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 7231790286609372577804) (lf 1630403) (lf 1630403)) (lf 16040911015) (lf 3539297)) (node (node (lf 188431) (lf 981877083783921704) (lf 188431) (lf 188431)) (node (lf 114912858300559) (lf 7674674278363839266836) (lf 114912858300559) (lf 114912858300559)) (lf 132507192107241) (lf 954852741669879836))) (node (node (node (lf 9740061028098951421956) (lf 79169132363792) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 15839232140) (lf 12482871354) (lf 15839232140) (lf 15839232140)) (node (lf 135804116066455) (lf 103365502009386) (lf 135804116066455) (lf 135804116066455)) (lf 1720445434587955310)) (node (node (lf 88520417976457) (lf 102258876825624) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416630952) (lf 8855401038958056620110) (lf 12416630952) (lf 12416630952)) (node (lf 1135030266232471708) (lf 8707800059272789360708) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3359031)) (node (node (lf 10537361547) (lf 981870486714056732) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504384708614) (lf 101164465455116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1925227) (lf 3178869)) (node (node (lf 6509830169) (lf 1008901980485484590) (lf 6509830169) (lf 6509830169)) (node (lf 62127843434513) (lf 101166210285606) (lf 62127843434513) (lf 62127843434513)) (lf 16846315731) (lf 1335348)))) (node (node (node (node (lf 1204363) (lf 1135009371618508858) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 5100798004) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410953392339) (lf 101167015591986) (lf 120410953392339) (lf 120410953392339)) (lf 17248886969)) (node (node (lf 13624369291) (lf 954842291477413904) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 1008922871206674496) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439131) (lf 120958896275516) (lf 121510733439131) (lf 121510733439131)) (lf 17248952545)) (node (node (lf 14161207443) (lf 117653516156952) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486385306) (lf 6936642379230459625480) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1990887) (lf 3293509)) (node (node (lf 85837127663780156267462668) (lf 8265123215508996046876) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8634058124478159274122) (lf 8707745985290935238668) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16980484331) (lf 13087408144))) (node (node (node (lf 10000375941) (lf 15033720928) (lf 10000375941) (lf 10000375941)) (node (lf 10920940896786378440712) (lf 123151745384500) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5704933445) (lf 114361826410556) (lf 5704933445) (lf 5704933445)) (lf 16846315707)) (node (node (lf 9731940485) (lf 10469212184) (lf 9731940485) (lf 9731940485)) (node (lf 30239992635415) (lf 117661569302606) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398294557) (lf 129757136912476) (lf 51133398294557) (lf 51133398294557)) (lf 3457297)) (node (node (lf 954848892909928580) (lf 756690504405811228) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091037) (lf 114358336749576) (lf 16980091037) (lf 16980091037)) (lf 15906709733) (lf 3178841)) (node (node (lf 121508719730837) (lf 1008898681950699560) (lf 121508719730837) (lf 121508719730837)) (node (lf 59928820162573) (lf 111060607123476) (lf 59928820162573) (lf 59928820162573)) (lf 16040911023) (lf 117658683621400))) (node (node (node (lf 11208417415) (lf 963886881576763476) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 100060658925622) (lf 12550758539) (lf 12550758539)) (node (lf 121510330671253) (lf 127558113624156) (lf 121510330671253) (lf 121510330671253)) (lf 139104127525053)) (node (node (lf 13892968591) (lf 95662612267032) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558581) (lf 131956428636256) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709890977949) (lf 7674755365147364638780) (lf 123709890977949) (lf 123709890977949)) (lf 3490079)) (node (node (lf 31337759285257) (lf 1080949679992504348) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940565911115702338) (lf 8707529812508821061644) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 9076870068535266164902) (lf 3178857)) (node (node (lf 1319055) (lf 7896161319033439420456) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 7453367392674450538516) (lf 131405532717255) (lf 131405532717255)) (lf 141303419347153) (lf 1080953531236483100))) (node (node (node (lf 756683911430455428) (lf 702640711002193936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1360147563759878182) (lf 8265096210403906191418) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 135254360244374) (lf 103366038880306) (lf 135254360244374) (lf 135254360244374)) (lf 2056439)) (node (node (lf 720655664502898824) (lf 5100797976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67623924949035) (lf 8855446078252865290324) (lf 67623924949035) (lf 67623924949035)) (node (lf 141302345474257) (lf 8707773038774536716358) (lf 141302345474257) (lf 141302345474257)) (lf 3359035)) (node (node (lf 14698111123) (lf 10469605404) (lf 14698111123) (lf 14698111123)) (node (lf 963883583311200390) (lf 114358605185036) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040960235) (lf 3449251)) (node (node (lf 10805813393) (lf 116559910174766) (lf 10805813393) (lf 10805813393)) (node (lf 62128917192721) (lf 127554489745446) (lf 62128917192721) (lf 62128917192721)) (lf 8389550133) (lf 131952334995508))))))
set_option maxRecDepth 524288 in
private def p25757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19da3acc78d0ced14463ad85108dbf1d6428846dd8eba14420ecc6df03b11b6636e81d88d4f1b640ec400d8d4e0032350c6a100191b460f884fd0e9e1e1c368816d033618c43a6878f0dfe0ad41804e078086117c1b7438d86a20e3220ec353083910fe227843e9bbf08346ef4b0986aa2c226f1c20f1bc537861ad8de09b3715746cd4daf83f636ba6dfc57d1b7d36661ac8d989b4317ec6d04d7f86b235fa6acc34d1ab135be1008d6e9a4f0d646934d69869e35a21b6c35506d935461aa8d5086d70d541b5436f86aa0dba1b4c35506d10e7e1ac839e87330d641cc439786b20e5a692c2111a4910c61ad8430845f0834117422b841a08aa118c20d04610a9e10882a685570844155443986b610e2219c35b086508a6106822887070d5c1c142af84220aba154c21105510ab610882ac84cb083c132438586ae0e121c0c35707010df61ab837c86ff0d5c1bf439b86b20e6a1cec359073910de1ad84369a430d6469041cd84220732702c0411a69352e1068d4a9c0716dc2f4477f820e016c11646cb8efe1b2a700c64b18311b6e36d81d89bff00dc1b246e38efe1b8a37cc77f0df134fe69f829a9bfb16dc2f14dfb80d62cda6fcc179038537de30283650ef71c7c3bd4df5821e379a6f9c6c70ef537c62ad85530c4537be06d80d700510d961a683649bdb139c283419197a2327c0c88b809bd71104228844d17c5375e6f58dd711960b9c4d84dd785e2375a6f5c8fd14ba0ba44dc443586b610d25a4c1ef064e05b40cd4b2383e21d5c0cd86d78e2a1b5a58fc63b063516ce2d985b10a5d2c4606081ca960f2c4458f8195032e2c1a58fcb2303222c52588cb1f1622064c5a44de98cf619fc3304de7869a00dc09b86c906c910d62fd84349bcb1a5c2d18662886b049421a4de386b2163c2974de1823610da6efc057045d37762ad85570d090a6e105829a9bb718ec18e4d718d2e35c26ecc35b0869375e47882e511f937562a3804f0ad201cc6e9c7630d5f1d2c357476d841a154c11546ed8eda1bb26e8c0c90505373e31d831e9b9707fc06081049b9314dc2b445bf851e16ee2df85bb0a5d0d861a68360975f37246e58b9d07562eba6e5cdc91b960ea45cf4dcd8a6e0d926e5c3af1b932ea45d383c1172d371e1de83b9074e33c26e2cbc702c22cda6e1c67f0cf218a2354c3510afa1aa46df4cfd87620eb467e4dc1806a36f26dfc209011e095a6dec53b06cd1c7e3a5871e8d8f1d2c36346c98e421c1c3644b1987820f0c58c4dbb8a2a145c3234d038aba340a6dcc133033536de29f85531b1536d62d680c9050136ce06981049b631a341a34daf8d1e0ffc27e466b818202ec335805b005136b608486c49b57362c34a86849b07080c6c14da98c3a187c3424da782c2114409b46f1811e0952084c7810de1040e08481df0205369606a81009b4714e46274da1824a10e2356c6ad0e31367e01883629b3b0d5c02e80df0709366e1648d029b33025c1cc4d979a5a00a40ba81e69b2b1c246c9c78f0dd936463a78d8f8f0e1b426c6c76d0e61362e31b86350a5d360e0698106845b08341164d27812e0e6a681c20d1a4d33de65d83ab19652eb65d68cf71b0633b25d6cd03075a0eac5d64d039a060f145d14d898b160e6c1cb80210c7a14ba6c3c1d501d536160b784989b070ecc1d58b989b0316b42e94d4381be350a6bfc097073935f631e8425095935ee272833f0cd135de0fe8d771af313f438887538eaa1d4a6bbc1fd069535d601f8d47005135ce3218d718b621a126b7c4e90a0d35b6322868486db010c1b641cd8bf6049415541cb8396076c0e64d6b85e20ba452f4d698a9601441bb46ad8f061ab26b3c0f900fd35962db85e69ac700fc09e4d6181f203126aec1190c5700fc0dd813c8c4f18ac33d86268efb192c1e3859a8ecf0d8c2cd871b8e361df43b346e79aba1b9a6afc61b02b20b5a394c7291abb1e0438b4d5b8032004403e4d598a7a00dc22b83669aaf176c2eb86849aab186c0ac847c9aa71ca43c086b29aa301041b64d4f8b6a179a6a6c1df03ba0a4c34182d8828f16dc14941418c7212b2042c14700260502041c085001e020a6a4c3591a91352e2a982430596017c11745eb9a8e04f22f2c5e50cfa17aa6a4c58f01420e6a6a3c117022a079a69fc6f10f021dda370c5691a7e1b826a2c3550a860db26a1c5c107c9342e2e083e88cd7068c0d780bb03ce045468546698cd219e43354d0b841a031401481a3035e342a3b6c78f0ed91c8e3c087288d471a8c3914d418e4634fe3c0875e980f15ec2bc8c069a7b1e04373472b8e4a1caa69dc57b1a751d861d78caa8d4b1a943b047258d4a1c9269dc7650b351aa61c586a90dd534e62cd8d378e521e043b24d3586aa15041b6472d86aa0db2354c6a90e591ba63be86e89a6715242b44d3183ee0fec03584fd01de34be3a886bf8ee21afa696c15302ae00a2695c15502a200a2694c5e70a7e17a2693c063045d349608c82aa9a4701e403d80289a4305dc0bd839c9a3f0f1466b4d1d83be078c0e44d1b841a147c15082309a330adc6054d17994617246504d139a26343c68acab707fe22a2689cab91a232b7c1fd88b29a1f0fe41f78ac09a1b016c685c05f03cd2c26020836e889300fc0a2443f887e11245f8402d9612342c0168b529a172c6c584c02f00662c22684c1fd068d) (q (ReplayFast.packedGroup 6 0x1a440fc8e5a9e83083c106828e9e7f1a6c2b985e29d2f17e474b4edb805237bc76d4ead85220a4c12e82210a5d101e10184071d593cf628581df07c93cee2c285a69d37033474d4f398cf61a0c2f14f37830a19142564f358d2a1892799c69d0c493cc606780d100513cbe2748f2d8d3a384a715ce2b069518c60b6863106013cae19d8dce9e53186416d4f27881a142a163c609029e0b1a792c1eb1e4713643c54f218b2e23323c5c32f0f153c7e696847e9aeb02541078d749a0f0fcc4c54cf1975e1e0467883c51a0d3c76091811f03cd268626684cf096e268278dc03d01013c6620f84789e2f0fa42044f15899a133c263899c9e2307d47884f13840213a42824f1186661a3417683469e1f1a3431784c11ce93c360bc81e69e1705e418f4ea59a363a92784c5c101be0f9a3bdc77b0c053c1e0d88d4686070c0c380c7010e153b4676883629e0b36541404e2583fa3892724c6331c913c0e1f683fb11553c060bc8dda9b6b07e46da86911b261c241a54db982de12fc6dc4eaf83da1a240548eae9b0f07b436086d51b0d3bfe05481ed07f639ec697cd2f01d53ac634781fb1d611bee0a7860903b21bec1624efd81b6089414946d98db203aa77dc41f08f93bc6778817f054d086e026821a9dbf170476f4ef99c16103277bc28d1deb079416d4ef1839a3bc41544ef3825a07ac0cd46518c5e1942778c5f909593bbe01d807c9ddb05441694eeb82ea04e40e24ee985320c02773c119054d3b960ac847e9dc737bc1494ee186b60d642554edf81be0a4a76ec01b02791b5e36b819c8f1705b4318878b03391b4626886d09db7096c1484ed9843a0a3c146868303ca0b6276bc41f1aa93b5612c8e0b81be382a769c0af0d6f1adc390400d84ae013400686ea9da315a4767c6a50e313b362db829104d63592765c03b1b4e00a2764c1e3020d3b1e01e836a9d8b15641c14ec38b46179a238c70702de18bc0ec8471092d3b066c7819c9c4307f47104cf799ee329a75fc2030d32142a75ec68d0b2e395a75dc7450e9d3ae61a48eb7833a3ad636a87109d67032c0754eb18b56032c6cf4eaf8b2e3a12275c69909d53ab634f850a9c4f1a64713417782ea05dc6914eab817a365a754c2511cf305b473c4ea782ea05dc0144e79865e39e2752c2cf05551b6635f86d88e671d143994ea382ea04e40e346678cf619fc3334ea197022dec1d48b7c9d3f09641374e9d87123a6e2d783ce9d3318fc18e8e978bea1a1274ac5af05013a4e69083e89d2300d40594e8f80b201f2746ce8d07860ec46524e8d99560eb465a4e8b8b1a0992744c643063d3a1e31c84dd0ccd3a1606485ad1b3d3a0e12c8e5303c6373a740c16d064e067273fc3350d1a0d2273ec0c901d539ee268868b09f936063a8876b0d7e1d346c980c90b5a36046e8823901d939e631883029cef1a3473ac3490ebb19443ae870a9b7b03546e54daf8d1e36f46d74e7380820daa727c6911c9d39c60ea8e5a9cdf13742834e6d8c660e2424c4e6b80f602fc0814e698c8a12c2733c5a10a5d399605f80b90051398e25884af083e13da730c3ff1c41397e0648e5a9cbb00fc0624e5b869238ac0754e598c7e05f415283209caf16b47274e5581a6394e12c82909ca307341904e4f9c5e39363ba85d08f13165c34484d902de18bc1c486510f1212623c5c6510daf1b5c3c54e4b82e618cc1814e4982e61262723c26504e539160698dca9c87015c1164d879b0e0672720c553045938fe2a1836889d7080427585089c7b08042854e3b82f612ba71cc5ab079d38de2ae83829c6b05bc2628e338c5e12623c4c7070f1117560c28645095d173e2ea86710b9d38c60f884fc9c5f07bc716c691069138ae36087109c53034c1484e2789d6384a712c6930691388e0698e0c9c431a4c6bc83489c3f1dac2e94e1d99560ee45c04e1b876e2dea70cc19d1b2213f23bac7130ee9385e10185069c2b080c28546cd8d9a1c42709c2010a0d384627e87530ee5383e39886b89c1b16dc1484e0b8b820a42704c5af050537de2a083688da7067407786bf0da5373631784969b830eb46244dbd8ca21d743a74db78472306a6d3c05300aa079a33bc1d90ced367e07585d10d871b0c3ba4d898b6a0f9a6c2c53d1bed35c63178d849acf032c0764cfd8a7a303a3c8c0d705191e3e2db828e8f1b04942fd82ac8f0f003c00d81448f0b0294081466b807e19aa3b3c34d0ecd1e0e0178da68efb14e43be4781876633f23bcc3c51b811dc60188dcc8edf18dc6b846a9811e1aa23aac20d1b6d1d2e1a68dbc8e930d346cf46f18afa1bc238ac3591b11106e01c8d6687171a5433242538412094a12bc20904ad0956104825486e70d3c1b94377869e0dda10dc20704350a761a8838a8417082c14e4363869a0d8a1afc34d06bd0d9e1a6836686a70d4c20d4375869e0dd220cc35308311c4e38a87128d871c5436141d98eaa076236ac7550da91cde3aa87368e0f1d543a446c18eaa1b02366c7550d991ade38386b68d631c1c358400d8e96003235ac74b0d691cf63a5873c8ed71dc43b747358ee21cd23aec7870f091d163c387448e5f1e1c39747018f0e1c023acc78f0eb11a9e3c786a68e871e3c3a147318f1e1cc237fc78f0dfd1bde3c786f68eb71dac3bc47418f061d0236fc7810dbd1a863c086a08e731e0439c46778f22) (ReplayFast.packedGroup 6 0x10da328c16f0dae19420e7c12d02cd067e0cf81cf034136462688e7b1b220682368c68b0da13b3e1c080db051937266e48ecf06bd418e0be8d22984b017c1174bb1856a2ec25decbbd056a309262cc78d05b52dc66278b71075a3162830c9ab119604b449e505f890a2b5282ec18506412aae031822c954b2aac483848515494106340867d2081416e18382aca0b3080c20450578cfa1a0c31450558022006404050539a96079a828c05700aa0b6a827cded010941361d983cea0970f640318380a0931be41635047809e3e52597c02f165d41160df80848f230f546a48790a087079407f504189ce198281fc04f00e140f678e8438816b19f4341862081630f546a44003816a000c0584071806201c281dc0591f853f4e01a8fd30ef101c603886ad0e9140e6069828ca06f1d443b585caa06b0a242e14b8f971e0eac5c6503383fe041a818d031188e0ecc5b45031878a0eac5b5502f875a2e52816c1db03c603fa3c8c5c30f220e6a815c1ff038540a61ea8d269b0b00dc22b85ef1b09159e02c838086c7159c1b1502783fe03fa812c10f0535408e28b851305923eac00d82ae8cd708343354ed18a6e3b4276dcf411db53ab62dd8eac8ecf14ec3b34fe38a723f8a2ccc3ab0b311bb62d686ec9d4b017c7524eb187ee3ac2757c3fd1d5d395e3488e569cbf07e472f46d1865a1b42804c54d201134fe15a8d3e9d3b033474e4e6d82e639b273ec1f91cf939860fd8e60a0030554800421b8472086a318c32f0c6139fe0f78e7e9cf707c473d4ded8d3237b23bcc34d0ef11dc61a687708de308243784d098d2634226c4c0d51b1140860ed81e30209407e29b8748a03b113c1b2501b8a7a0d9280cc49b07393b9630d8ee4a02f15342a78684a023138c808501586723a8612c8ea0a02702540488290a023107c807c17b095940361008504a01701841bf50098afe14fc29750078aaa0e02802c68302ae11fc801c05d03cd400611182d89fff0fec1ff8ab89ffb08ec60d4ffb95c23fe6567848712313fde0ff80d103cd254674b82ac8f8303540f347bf8f7e1f04297487583de07e40fa8874920325447fb8a21025a24027fbc133025e238a4a8c8bd12a204c44ba4ff5864a0c9c4ae4ff38b1e0284272839c9fe316e42974d778d2635da7f7c67d0d0219827f6c6950c413f260f8819a9ec307c40ce4e8183de3a0214dc5ef0535044e2378112891f04b44d7408b891e3f240454d3f821e17bc69f8f609e57096479549dd87de27726b0c039012a35827f5c2c905513fa62a18d509fcf0aac19045658b2a15927f2cecf1b913f8e32586029fc33b3c1b14fdf803e04f27eec119027901461e6805081670d9c35b80b29fb71adc1b144938926124433b450d8076090420cc05701010dd608c82ac86e71a8c39c8353083214341c4837280a301442a58374958f2b1c2428aca9fb328fc4aa84bb14793a562928438873f02842c7839e925b0fb41f989248e83246c1fc892c8d93033474a41358d9204d238cc7410e313f5e34885ab03f20fdc7eace1f06953f4e35b80ae9c3f387c3874fd185920bda6d0c35b1b413ae62c183969ce313641fe80a903da1a2419a8e711d713a863228185063d39d6346862f1ce916662bc853b0b313a367468ea09f9f2d545e683ad17953f36106824a9c6f018c71b4d079a0e26026d6c69b0c51082e08785ef056a04dc6d6820a8acf3b3c2b34d1b8592346c1554fcb8aea16d46d44f9b8aa63eaa045c08b07623e6a594cb29056a2c6a7e4c50f08393f1e2ee85a71f8b16042bf8da89f8715441c04fc18a3e08ba7dfc58307353ef630185970ac93eee28e822c9f73163c1ce4fb7867e09da057c08b076602ba7dac4ef02f613da7d9c4ef09ee3ec60bd84b09f5f3554155429d811615e414e4fad8a8e013c1ba4fab859208ba10dc54904352d8e15a8b628ad3151c2b4429d87660a727d4c2c905553e9e2cb8acc9f4b0f141b14fa38a2a144c1e9838100320e6a69cc08b0af20ecc69c829c9f4307bc75c47698eb61da27cfc59304e13db601c8f6c9f3b004c00f80c48b330d9c38d85988efb15ec3be4f9b891e0e32395c72b05393e6635683649f2f06f40624f9580620d9435680709f2709dc137858504c901ce35880728dcf1b9c1b14f918a3a169a376cf450dda37427a8c5831a4d1c7638e85ef1ea13e3e24d84309beb115c6fa4f8d809e01ca7abc3c306ca1adc7ab40ab811202aa7c5c2a9054e147c7c4c01b04613e1e04a82649f0b07041384f838b1e02841324f818afa0a727bfc51d073537ce08782b51ec21e0e6f987829ec314d415a8f609efb0ddc28683529ef71a4c25b8d769ef314d46ea4f77819a07627bac16100e53d862f78f609e073c0c56083f111613dce2ae806304613dc62c18d7e9edf15041b64f6d80fa3dae00c80c49ed30f4c6a44f67893635fa7b2c05907053d8e047857d07193d8622886049ebf04942fd82ae9ebb160c2d34f5b8a823d1a584c54116113d6609b8df30c09286e1938a1a9eaf02240594f55803e050a7a9c951129e0ca44b04f518eb618127a7c547009e0dda7a6c5471b9117c62a88382822717c408983529e97046c0a14f49941623941738a1c9e8f00f43964f458b5a17426c4c4051b113d0e7a18a1d0652284a7a1c32d066629c237bc329029e182414c82df058a36c437b87089cb7))) (q (ReplayFast.packedGroup 6 0x4076017901c9d4b047475245578b12155a284c6990a1141c60f991188843184c21050698c7241c2272c63909c940a630d9068955715745554f018b0e40a219ec33d1e013f1e29f8fc6a2fb0f6480351578bae455a8bdcadf15b612ec4c54bad992a321c1e28b76973f2eb45cf83b7077e0e945cb4cc5874a33128bcc013003602028bbc54d0a8215d28bac49f030d36de2268db699e703e413b4ba98b0e0e5a5cfcb9f074e0ee46794b9f973e0e845d45173939a272c1fc89c0997b005400e808095ff15342e14afb95f62bfa641ccbd190634fc5e851718a863d1a366c6cd0685457e02b915e974707842564b6d87522e8a57ec4c3099e2bf25b5cb6d07422daa61ecc3d16cd27761de83c3194d27464e689d107f227728b7c45508a62f2a8b6c5d9020545ae0f79034a2d326044c583ef12fd458e10184031b4940de06980fe95f72bec4988935890224d257dc48715f538463478e110ba140d68b1913c93cf120c4f34b178d1e40dc27e45578aae40d2585c9b91aee272a4d9cb17046e2c2a466c8cd13760b9c4d949d193b20fcc4e851678aaa0f642e15165a2c638b289dd13b1571458e3ba91389f03023c7c04bf188a2112c2208bf0987b30ec1d68c3c97fb317c11c8bfca2c3083c1384af7890a2bda4eac9d5090a23325eccbd5088a2f62592d161166a2c9411b8b2aa2c3458411d823517fd45865fb82391871318629d853718c1457e2ab822ca2bb30741d58c12a2b7115c2238cc8a2b300246f34db788a22f2a5fccb271b6e2fd2596cb2d188608e45fc51578a9a455629f8574a2a72b4c2418914a28b0c9c8a25141a2822ada8a8ca8105e2242a8a7c5b91afe43b28a6d14f16612b0e1f68ac28a13139c284500586fa401c8a1914d093e40128a7cc5b04722fea67dc44d088233ea889c211222545368039143003610da632c04f009a3192887c5fb221d434e1d283b71949231646290d2a2972a34540914987f22a2a70fc6911c3e38ba8a3c4bb15d145160b68fa0a1cb0fbc74e50d3a1ca434a8a1c6830aaa426c86d51419a1e2b7a740c9891d0229e289fc1f503de22fa7e4c16f09763f2289ec691069544ee1f98aaea2731a442e845cd8d22173289bc6910b9a44d63ba8e2c820307740f2810099c333841da83a319ad338667083a119b5231687281f503de2312899c12508cd44c6052826ea25f03e470a512d86b6005c1aa802708c704f4231512b9df613ca875c17f21d544a621284f6a24f133427e51258b0e0f541cb4e198b120994879809903cd33c62708660975f07ec70c4781975e33c43c083c7078633ca891c4df1c25386605484cf1c314486107826ea23f3e0c1394ea98dfe3aa288ec4e70cc9446e195832d12f938ee26f8e3aa15704b48554f11812a09c20d0c1eb025a0cdc26c81a11e2144660fa81eb10fd445e2bf85a6a22b1694297489d913a2292889d0f9005141ce3499072a2233e746b1510f824a10da886c4dd0cc1442e1a08270a2133c0c454510787fe0fec54c5105807201f2881cf6b070122761fc889ca203046c23050ff802a00840624f6b801e3daa142c0cd050943f632f8e16a1f70cac53850f9823a41aa831c18120c543de10180d50806041287ac691068d43ce04e90e2a1e3148c29485c28587052c16150ef875a2f9a875d0eb096143b606a83e2a1d712bc21384f6a1d30344032442f885e17f2873c68104ce0c74871503f875640fa872c1fd03e207dc45e50e38b120992870c7c10811437e0ff80c101fd437670b8408a1b715541be504383ba410a86cc0d102aa0192867c513219d435e00e8019001e088c69580649e3f426478f496f864a0cc4199896ea147077485150d584e609dc19c8264a1a724140f58978a1a3083c13950ab866242ac0d0ceb503412a465468a8b07e60fe454850cf8a2a170a866c4d9098a2bc2865c1ef066242ac75a819888531a04341852b0bfa10a401450c98d0219f485e50c786420d02862c5870735430e06a84088127024c04881e6a18301741c050bf899e274a85ecddd046142ee462813311d53b260ed8ec8a173425c23350b783c60c82850c1dd214142d60a482daa16705bc0ec4a3d899a12e451e477f8efe0b6a858c12f13593bde107820d04223bda6dcc3311b71412e2aa904aa15f15342ba50ad803a0e02855c1ef06620d1a854c20d0491429e28f85250b8542962708d7ca147079408350a183ca0412210c42108f905060f08140a13f083410882d4a13b0b6c3c68d549fe316f47f8502f99c640bc66e509b88fa11e40ab8380a1330d6c1ab8478a12f08441ad85fb0a5d353610e8d4ca12b00e4040509380c20b6a848c20f041a40e2839c1fd066241ca847ce6d0e671ccc74e508d82622502845c131025e2522721c6f905891dfe721877e9af31a4c0fa84cd1af23c42844c12f033d13962728e3a9b2304b46c8508782b20b6a6c8c3371b214216843908512bd421e096812f14954216098899a96472c8c27e5083a0fe2f12840cbc1056a30a283fc2b5185d41f60ff87c0a0f7139c235507983c20b6a83bc00f070141ce2679072a0eb1a4c839cd791a1141c626e84ae95f7121457d506f9a8e056a3c4ca2b0f1228ca836c4031c2941ae09081e68e970eac3a5506982b20b62833c01b00f9416e090905aa0cb07bc19a8db0a0b303fc82c81028e8b1d1438546d79e3a) (q (ReplayFast.packedGroup 6 0xfcc4e1526183e212ec5914997896e133c2638996a4bf4154132525d9cc613ca92dd25904e53d962ac860f1ec949662c6830d04c9495e82a839aa4ab016478d5253899a131c4f2457f8afe16043424f918a263e42928c5bb0a5e1614148524fa10a231c09988eca49b33846728cd907862e42925c6111e69492634a8628a48f15fc2c28e28a01b06f480652459dbe43149224ccf8756333a922cd49051d2c162438b04a3df108c8efc153241531861a08276872703641c94c4f98c2313c2998c4c912b295c1fd889491ef242419688f697bb11442268bdca32f3b7c6a44cc9888233228c8c61105b5446e27b84f321d7126c23350b3a1d613ca1b1c5370a920d8a788cf1104ed421e33d86830bd1407e2d1827087270e4c1f24fe58d3a477a7dec6950cc619fc7f64fbb81a60a4a7d6c0d50b6a10141f245cb87de172a7a2c3fd1e89186e30d90869f473f9480f4fa184c23d4e32183209d530e743018fba8eb748d46eb44a18b1612841ce472787a64762352c56f237d180e7dc8e0b0731159633f86628a2312848c84377845e1db402d8290801711bc2a3834f088217b4352800b00120ddc39386a30e4a1d6c3af85110aca180a3bbcfa307a61cb400780111efe0e02352c5ed0a8e14e423783530e761ce435287771f7939b61e983809a6f1a8c7d6438d893610da053c0cb03de44f47eb871121661c3c3b587110e6e1b0434881f9237a16ac0658533079e03ac2bc80a70b3634dc1c6478b83da02a4742432f89b21e2c19785930d9e3aa4138496785ce40d2197c16d065e0672328c4c50ca10a6e7a9896f2236259a10cc6490681042608482070bde043c36f86a104320a6a157ce97055d1d1e21d808523351cd628b85a68c670fdc8b241d1871218cc0b98e6d09321d1c0e88735079d3d66235901908cd24b62f681111eb124ae0bf84270955248e18382ae81df00ec8f740e981d2074407747418e8224dc49183ef12551d0649687409d771a340b784c51f413a760659196893313f475d84988ec30eac3b04303864e38bc0b683028ce719cc1804baf87f62eba6e0d1d91dc936360268c538a6e3e525eccd8d1d391ef68ad8bd88f771ef43dd8028988f311c6e08c52988f0e9c1dc8c46a487160c1ce4a5f91fe297c1718a1ea0df15b42b8852e8d6f41bc0f340ad8d6e02b2920d0d1247f14a428d85a6a47b149c28c85a6a477144c1c151a5841e469291cc2011c9948de2b9869b05ea18a2835c15120d648d630882d6a4673a9c0e152318b66178a769cd4710fb00ec0a1419583ea07e443e419383262d540ca8b7895df263c57784d115d5022610480890d411d267698748a45f11bc7a7522d87f2442220ec111088e17b420e522b8a863d72914c0410189489e0bf81268db3032436c52258c1e11e2911c55106f9484634c84dd0a05060e0c19210a443080c282521f825a292290ec989146a04b448a521b8c7a14bc1c784aea43313dc79b5217830a191418e50ab85da42aa90ac5511ec9484e44383fd13d53e9e5678fa7156148460bf80289fbf00447ef520f8c1e11f40ee8e4c8ebb1d741a3520d9d6a0d1a8dad1b50a5d482e307847ca3771a648dd52098d3a3852734cf47020519060c28e688c7b18f4320852ea40f03541f35205813e0e72901c54f0c2614ba900c041012e03128ffc36d08c947f634e8502a3f71a6428151f98d36354a8fbc69d1aa547d626f900c89130d9438c8488a3e703dc3e051f18122025c1f251ef823600a28f6c69f0a0547ae2a1836ca3d3117c8c941719a7a023412b81710d41088e00d8223054d0e362bc838ca2131a3c27e507583fa41d2781d1091e062adc1fa8aaea3cf3e0c1f251e58c221a12733c59d1ccd3ee60508fb8a3c711d43e051d980c647628f0c56f0ad614ba8efc60f0c4547766868230a3b72394035888ca3b315741c046178c2e11fa8ebcbbb056a308a8eace970551474e49e806b117d414e8298146a3a32fcc5f383a917d9473e65f8cb507662e028e6c5f70be61a128e5cfbf1a92035e06b8290a393116471f50c19f8615448608063028d471e2a9822ea38b04cc09788e6a38722a44e0806b1215470634d8d649c13033470451bf8c1a182c29751158b3e44528dec5ab07ee1742715c1f91c55316630d8c58a13b18440ac909ca377139c2814d538c1e1882057c0af1aa60a728dcc1f900d638ae71580eca36f10042da869f0bd1301634a866096c72d8c5a94bb1976230128dac021073946ce23a8061070501de307847e80eb01dc0008074a36315041b751af981608de60d823717e946b62ac8684a33f3d0c8cf51ab9c6e0a4c2e090daa3531a7428351a79e8200a46f7805705254696106829480ff005400e807ea34728dc44683f7145946860fc9164a33f2a3c1928a7aa15b148c856519d8a3e43028cdd16f1956115c5e8519980fe014c02c83e6a32f0fdc72d519580b201fa8c9c04306d546462c58396a31f13b4334518d8d0219e42f14c5982b23b946aa8aab18b1462e0528274a31319e433f86209a2f345c64e51878d0219e42f351858ade15ac6c54e4d8d3a142a1a2c6911c9a0d128c1c69b0bd13ed62a885748b970e242d586890b2e130431785cb0ee61c1c39b849903aa0f3a0cbcfb5205613da0c9c193032e2f228c0c5430b4d457e144915ea2ff1a3c3458aaca2332b8454583351311) (ReplayFast.packedGroup 6 0x5e43f887e50fd21f1c34681ef0ca1124e75d82fb1ced0e26108820f063205e43e48017041a083c108831902f2078c18d86810c5a1fc4296851b0a52148c1fa8c75092631cc27288271046169c27991b518de0e24412840107c913960f78e7689271fc426c84c510a10fd61078f9e879f0844106820f06360c6433f9078867b164c29542fb8b26462a160c79d00d61ed2011c7ef041a083c81c802283a30bac19287e28047008c3f790c51e4e4a0c20740238fde2164011909110c21f541fa92830f59008e42c87ef00464314108820d041e42447a0878f051a1a0c2d486810f5a031c0f181e51dee0c84347879b03fa1e643cb81d105820cf43d787950dee0b7c83a84b909920bea19ec1fd067e1e543c982df053205b483a86fb099612ec3d382fb8f4a3bec3d442c1842208341078cc318fa0b0463841d18f361e643d1820f064649dc194912104e21ebc7a887a109ca07443d44023804620820a7c01d002a01f2011c85903f603843f790c5041a083c19e814f05f6218c0118f41051a1a0c2d480c71dee19dc40542fb867a08441078c8105f631e20a7c693218a083c3ea9283029e0c8c194832710e61f7c89082711e823d4442a85a909ca0744436414f819607ec106820f1e820a3434185a90d02078c0f28ef71022053c17387c2829f1a4c68490750e2212cc39b83d1079e0dc41c3847f095e219c4368609029e124a19ec7ef10b20cf4108820d041e3d043c7828d0d0242dc40e47d5a18a0834107878f10b50cf60fd90c50422319c710802310321fc442b84bb09721f5419e885c80473a7401183c7105d319e862820f0646469440c912104e202942c98eb090b33c9c3f790c510b24a0c43785ab0422083410790911e820a343d588610d061a0406381e31dee0c84407881b105219de108820d041e1a440fc8c8118f2319c160c2fd057f0bfc15f82c10ced4a0e106820f0f1d38ae0658e2a90c33c9c3f790c5250621843d552839e4e1fbc86283ff07ee216293bc79b0f320c9c3c94e618b5640d2431ce611c4221861f987a28fb710e423247d78fae21ac3ee84bf10c51f5e43087db096a1f5a430c4bb09962182938c1f505e21e7a8d2c211041e0c6418d81e30d02469291ec7f5100246e619487f2a25b07e401150cd85e246e2862c0df0b824692793c7ef21223d041068edf041e1e3c14681df0cfa3c9a328c20f04e209bc2c980a50ca142666c7870b06853f561fc90749f9318e41c54f978422083c19d8b1e92df0844107833912dd3b861fc84cf1c413a1606091209c87083c80f4ddf841a318a339c1f300d6059a162c67305891fc60c287f099ff080c6f64cf98c220bda675d197207133262e090c497d3154c1228dde97c716ac3cf4bd9837a025c72e499d95c243344c444438886305a432c537183504d601b813490bf29241ff8890908318342af4135826a0d9241ecd77143920e61998994906713446bb4831802e18fc32191e0832711342208cf88323064c0c847f18422083c32283208def1e5c3cd87950f5e1e6437b87a68fb343fc89047d3896212ac31c84f68f7f1efc199833113391efe526833512b11ee643a83428f3f1a447ea47038a7e169a319c1fb0a570ffc74245278d3637f2290c5ad17b244e228cc6810cc9118e30882d8887f18ec19d8de4887b32fc3b08cb4882f19fc332435b825a3f221acc5b50bc50d5e0ff80c1206d0d560ef8e52827f084c7044017a132005a013ce430e05008e2d58632802f008c942835710ca3cb4011802706aa005c1ad8463250a0d5c3ec85270a42146429587bf0046009c1aa801706b6217c09f812f087e2f9421e8be286af008c1ab912d0f710d5e0118f2d1081008e84c8839250621043cf8359080e49dc84c88390046005c7cb80c503123b8441e88310fa60d5c4194359a1321fc441c435786b20d6c20b838906ae113c5f44ba5990e322c1d58c9497431134664484d8812104c38cc0d507d10d86246871906c121163468e2a8f3f4a1c3cf8840906f1a442e9479f8f3e20da1abc35506ae0d641ad8cea8f3f1fc43dc883109b610ec2039277107a1f4c419879f071202a45d047f18d3a1ee421d84e709b648f4418883d109a21143e9859719fe0e24419927120da1fc4757879e97430d5c1ac835b174211bc5d24837a13220e23e9c7d3106d384632084f29a0b16b470847b99a0a1ee267fc35706b20d6c67f4d05890620da3e9c4e90fa533fe682846f19fd2e6e2268441173533ae677846f19d51e2e1fe878aa51316b41fc8e10a50f4264942447188e21c4473f528590724a0e24287b89ae30e246b852818c2218920cdc1ef02de066a93fc6111e650b5630882d48e531ca414e496f82f20c6214dc29b12dd3e5e01180171f2d36fe69e8dbea46f184491b527d8a7a3e5293dc67f0cf2189293cc1bf08cd49de1ab83590b6a10041f0527584ce38a2939cc2d056230da0e8c4b703a13b8626f8ee0a4e317041ab835901be0fa2937c1e103ba071a84cc60f213149b62da83e09dc305ec7704d0b81be342a918c5130a3e15ac91851939ce6464c0e2503187f2165c7084b719a063b7a50dd03116e10a6e19a829a92df0a6c4b78a1a9b771c0483244a98952061c19f8dbaa4d70aec1598bb4a00f3b7c8038292a4d319643298684a25744ac27b526787a63efa932d1cd086d37e619c8df8a4c7)))) (q (q (ReplayFast.packedGroup 6 0x4da032c5230aa615440328028905315bc418863d030d209e1878340904b18e433142858b5e0a12320cd270c81208e2669030903f0cfc0e5445d8086046c22e8142903b154c1228574903700bc7ba45558aaa46b240cc2eb20e5005e00b9250902f005c88a4815802e48c2409c0171dc51a9600b86a481df005c0774811802e41ba407c0172369203600b921a8c7b005c31e480b802e480a0c1c0170305202600b9232900b005c8d34803802e3aaa3f9c0171d4d1fbe00b91848fdb005c8df47e9802e47823f2c0171ccd1f8e00b91128fc3005c8314177802e05da3efc01721ad1f7600b8ff08fb3005c80447d5802e3b6a3e7c0171e611f3600b8eac8f97005c6ba45bb802e16ea3e3c0171d951f0e00b8e648b67005c2d945bf802e16fa335c0170cd51d5600b87548f77005c6d547af802e365a3d6c0171b151eae00b8d2a8f53005c6964603802e348a014c017005114be00b852e858b1c3438486f90dfe0b1206bcd490c062ea406b47a78bee127421c40ad806a0d941e180ac8efb0ad460443cf879e21c23b4c77d0ed23f8a3d2c33902790086012801d004200543dd8485109d1e8e3e8883b10421e3c42447a1a3c63f0a3cdc60f1b591e66108820d23210e2628b83888327112c0c94797898235c23cac5ad106d1e4e19d8e828f1f0cd475d46fb8c7233c237bc09521cd19de0908922832b07f40ca463383f244f2295c60b1fd913ae349917e872716e41c944e5802e09e40118dee89271554802442983e22c8a1fac52d08510e2628f90b8867b453c90342ff83ea42aa17ec1eb1b210b8626a8afc857f07bc6dc427d8a5a00946ec8deb106909ee5fa8c0b046a2c9a0e8c677067a083c138859309ca09bc0e882e10046083463b8c6304fa09ec3d6879b0f420afc8b283eb07f213ac3d542bf89ca0b840fe8e270f5509ee27282e104f607ec0fc86fa84f708340e88c63041e31dc1fa80a509ca0b8413d82bf0d1e1a4437d42bf89ca0b8441586931c4e21ba13dc02304f6124c17f827d05fa074427282e1057e14ac41588111cbe0e241f584eb10dd14ae27282e1004614ac6cf83eb07fa13ac4294493841e09c4108820f05c22c7c40b833d0f32074401185930b4620742d683fd234220520e8c1d1067b3a1427242fb81aa0f920e8c67703a1039e03580e683a313941708e270c66008c19e81d10c66084410782e1163e008c3cc881d0fe6206c0fc85ad07fe0bec89e82df092507463198211041e0b8458f80230dee1e6440e87f3103607e42d681d107fe0bec89e46f78c66008c19ec20f064a1ff43ca87ff0dee0cf2319c4e5041e0b84011879b1056448413880a50b26389c414868f0c651bee7138828867b07f48908271014a0cf2272cc0d0422083c1708b1f09ca1f343e483250f9d13963ec82e109ca1a6410786770df644841388e150ca21a640118279041a100c07c90f1049218743acd2691c2d1bee60686fb09ca0b8434c8211041e2c7c1068759049a44bc89047598fc60c9c3f246fba24208cc272867705c21a641068651225e2fe2328c51b0a4615d2304c6991d0d181e16a880489cb1394108820f05c22c7c30387cf0c122052303c4e50422083c1708b1f0c0e1f3419287c88c0f084410782e1163e139419383310fe5139610782e109ca181c32887cb203e20144088ee1101119463038211041e0b8458f86510f9a2054108820f05c22c7c33b881d1dc2205a328cddf0ca2181c37d83f5004609ec13e82e1041e0bf414c82bf203e1bda37dc1fd03e21f3a37bc68f0ffd181e27286510422083c1708b1f0046083440d87dd101e05b41fa8677105221bc0f786910b5a318c13d82be89cb083c27288290fba19dc43786912262214c108820f05c22c7c40d91450966130c7e4886a89cb1394328860705fa0fd2303c211041e0b8458f860689cb1944011820d09ca09ec63146078c0e1f32272c211041a19dc8b0859309ca07f4712871103b205248c844e5804613943e746779c860b821c4c211041a1a4c71287110e1207641c4875889cb20ac41181f109c919461078c028c130cac3fa460783e2084410782e1163e008c13885930b46205c40e84e5899e4a22249c2d510050bee387876b0e221b04011820f22720bec73e42e185c2009400a84931002181c3f08331027a13943e24607900225bc40f83251819124e249896f181a0ccc91e4493981a0ccc19a87c8865b1a7c6b742e185c20cb4249881512de1f3c01280150fea1ecc09e84e5825a2f2216ac211041a0b52249c211041a124c40282d585ea0b52249c3f505321fd21fac21118fd0cb6890882d065a1e6c06087cf066e1fd2196c82d07ea0cb440a43f581c244844b790fe85c30b841fa882d102a3034196c32d0fe90fd61708c0d10920ccc8dc43cf890a21a21c4c60721690c6e69784fc86330ad461042e185c21fb41e788130422083c18c81790fc2008c10a882d041a318c198880085c30844107831902f20b8418d87cf06661f2218dc0230422083c18c817905c20c6c1e78389042a1fc419a8827098a0fd413787f1041a124c634851b0a52169c279840721fd124e1068c008713201419a87ca86371f9419a87c685c3008c18d82e1042a139218dc211041e0c640bc831b0c5a0f3c3f88805101a1f2c0f784c509250b8610683cf09ca0e2417082f718d51396108820f0632) (q (ReplayFast.packedGroup 6 0x39da5a9c03716a544c6279927909dd2dae6238b6a8e571fb46dc457d9a8e3c7423343cd874201462be808f079a1cac028420b82c2082a897c485156544a635286249a3f45444e04b8f971e0ecc68f4dc19b82186a890cab7157625fc2689115956e388454051138f4e119a87fcf391b592676439899ca1df254c2678a34a1cf1f3c81350d7806e2eca81fcc89207e322a837c0f720dd434e74b87e8a18b185416b50b983ca352c1494ef582da10a20a3cef5028d42de4d18a56a16b185416d50aba0ba092284cc7ab05ed422e89484f2a0f3369c84a506f81e223666a386029177422c45d813311b13c9e190863f1e4d418e04b83e8a08f2ef48eb9047165141762a991dca07b47342334ddf9bbe1a12818c28904914096341867d0c493d8e31f86431021185e2a886169ae71a146b98f62a03f1fb43104df18b060fa25d3c3a1174d188e6f886230c2208c2401c0b71005268e49b812d134540760f0925c8c8b191482e411d82fa079c08e8320a02314f48eb5009a39a3762802c8590705400e7f88093030d3ff66ee91dc9f133e241554b5f8cae2d7a7f8c0fb01e6079a7f1c05b045d201600c88049f93232c4e584871389307e60f82b5176d3e7e28f8dd89f371a548f24f7d8b6e09e4011869b0fda1a127bacddd045d07c60f881ed110d184e0e686129ec718fc2974805801e2012551c4d112a912062408a9d953a2a7c242890e89031204243848315453d5e5108a4d149221a451d4f3d83ee21da798ce5906423c9e321852e97db47345edcf1d1bb12d7e32e868496b343bc5f6461996ae2d7c1d58b5888ab115422b8cca88a7114c5ed46158c3218542974ef78b161a123c4c953147228dc3c48a2c9dc716142974ba997522a2a76ed085249e243a76dc6550cb61a1252eca5d05c623f2765ce1503cd11de03084769d8b180c3e780a29d871ea48054ebb8fda188a758d02d205533966a48b9e99c333846728cd894df0b9c5374ead83ce1eac8ee4b238d2a198a402c01b100906de34982fe8357078c0ef81c6826b06dc0d581e68013113c0b0901d026a1c840048b2290bf217c5254eab85722f02753ce0b081d3a761738a809d0f056c0f34ce599c23392742c2890aa63a0a672cce50752337a741c7ed0f7539f628982309cdf17740814e6985923dca733d0a70fb1399608c80289cbf05e40e24e4384c21642718c67b0d06179a70ac11d02b51ace13480a2861709cc18582768117022c35947b19e6e3e0a303c6070f6137fe4e389cb090a232a414ce970555007600d801d003215ac4144df58c7a12ba6f7c31704c9377e31e89029b7320c43424dab920611926cfca37145a0fcc51a4127820a408409387ce9b2f4704610447788ee3b126c8cd8b0bca38147ad81029b173fa42a18e689aeb33dc8698cb7074232b26b8c4051a9d35a634d85731bf934ee06c80cf08210c6618c8bb89a67481c8cc4d2f939a220c4e5920724c5005e2a180169a5b14fc7da4d2b8d3239ba691c1250bf63ea2684c5351a6533c618881e6998714f46ff4c81856a409263fc47d02a6050a63ec03b0bd531e604e81e6839f07bc17681ce98eb1d543814c7383ce1fcc2f54c7181ee03c463381e698df1a0c2ac82fb07012d265a4816502c22eda5a4cb2b02c62c6a4f3cffd164d277e0f78327241a2d2215fc1ef0662426415f4903a39a40f2240c9050902240a468c8d113ce278424289de93cf121c4f348d1919e234424088d298d71fb43124c67834617aa4d0c859070121ce4d088729843015c1228e408dbf147c28b85748a97152c36f4c0182de498255fc161157d24468a98481090e24425d4ca87090a23f255fc53d157d1f9e1f687e696471ac440d4089809e022257ec45f20892bce1218f9a8d5b1ab440d4ac1801e3b7255fc2b51be9022e391873901150bbe13b827304c20d02175cabf05de0bac47e4abf91960bb44dc4a95807604f2536c5530ae926465708991123128f62378d689323121456b496f94da0b7c51f4923952a12e454d487390e6265425c899090e712ec2688af290e30b0452144b5896a132c8a344b5932212d44c7486f8c1a182c34187e51e7d21b62668d7690d71a5c7614869899a41d23fbcaab1dc91f9e5608abf090a2432245c46f02c20444245873f0d461ce47be46138c26054c23d42c1947a28fc2608a52829f16b489b407f8fee053c03f8b2705821f9a3b4c26d03a10f3e10683ce829f1da4106814e90cf0f1c656460785c60bb4303486387f6133471047b38d12165c7a247b18f660b7c3d847c58c1e18923cecd530cf240423b4c79d003a005403e8b270f6a07441088025041e00540348c0318120ad42f78bb3027a050c0dd81bf031210ec5b08c190ed230743e28cfd1eae303a3e2c1d10a520cfc8c043cf97f21f9a010c021099a0f3c3e248618b2e40d241ac4c51069217634e8f3c90b73d8c3918d3a8f2f04b45d9414f8ae6053c12647338e661e5a42cc0612005215e3478e3090ab02a46c34853899a48b2428c7f30389213e06f91aa90930374014483b87f241ca41bc0c301761ea20a0c41f1df613840a0482d905a3cd241ac16f1b9a1d14832482d9fda36a43ec8fee90572aac6a191d8893305bc0f8849887bf160c2a185510e5a003c008838107060e741ef880b0c7a355c34286952455184e23c8ee50c260aaa000c0010012) (ReplayFast.packedGroup 6 0x12cc8c28ba920ea1f9c3b4443f8ade15ac08085a3004218448b690d10f750cbe2b7856b00421844080876f0b4600748dc9051212a32f482a8e8304e616dc21f90e284fb0acc61641018202008434d85f8820300848dc827d0bba04040aa90a3212a4282080c27d0bba364401086111aae175c2b7856b003a1a6c8dc92350f320b6c0808d730c7a1f948ec80770e2a473436881031d9233d473780a5118a2e5c197846119c11b4634d802104fa175c2b587990fca47343088d570ade00748dc923502021c5416d91d900ee18f416e862d0bba36442c99051212a1434610903d1bd6388c72284f704d223147fd8a9d0f7e493425f875c84fb008400e869b23721b442ec877f03ba07940ac815502a2365c06080bf1c0a1f0c3ea81d10bd60d043f88b970fee09f26cbc0210efe1a6c0f281dd03c21b442ec91e523724344821905504e609dc92c858d20a644a2680c2f111c91dfe34d80210da217648f283eb1ae215bc2b58611003a48d43cc82db05ba18f48ec80770efe030405f80f301f638145cb8ddf0bd611ac6f58869a3f221a23bfc69b1ae20084308801d05b6476491a80770ade15ac36885d90f3235cc8dc877f205a318467ac3571fee39023bfc2dd05b60fac7ad850d01ea451407e82771bbe265c1918deb10d11b468dc86d103c20774851907921411b460108611003a15ac8e0869b0bce461c16d877f1b2e076c0ff81030dee431c138429b85361b425d5c3c119711dfe00e91b9004238c43bf4b9d85ae427c3d546d19e862a3a2d9ca2b0da22ada169d0c5041a0b4a1dec3bd076a2e322d8c3a31a022eac1d68cf487470e8c5ce401d8b6616c434d80210c22030407980b9042202fc3d580fb03ce04843e185f90d36176400e8684902b23f409689708bf3184431045b18bf21a6c40a85e31bfa16c413b9203225e07fc78a8340902b16cc01086110d3617e440a45b18b661a6c2fc80210c2246e49168dfd0bc616c482a923184e6480c132522d8d36205610888150bb215bc3428e970a5e486e2c682728b6717e434d85e7042217942b785b3237247042d8802105420a8c90d80c11ac635c46938e05102a425c1c48deb1aea2ac290dc10324be09ca906c31104e1386e9068b831c362dfa906d20d194e0f1465d520d877e0ee4656520384e60c1413b50d39a9209ca588c69b0422175c869461585d626aa2fcc5a1004208442ce861516221fa42fc8d56a3f33d5c3df8aa1066e25d28f1c3410f9e372a588c2111621478627b84f3093e119a8dfcf93019e437a8dcd237004146d62b9824e9beb12c422c8df4a35b0cec3c68466a34f38141275199a39a11f27e6c7e10681008601091990ae63f344378dac91e33d2416f82ed11e1469619d8264a3431a6c718862498d331a44e59075137146666eb8021181541ce312860f1bfd26d64da88ce85cb23fc17288f29feb0bc417288f490e721cc83a4fe78d361892782cf05068d3eb649e89cf066a26e20c0c01f03023f9a53ac9ab127a272c83989b894333eb4547496d92da2864512832b14e928667fa8331143125b64bc8ff512d92c0626a84d9160131560be87c2865f2b8455b8a8b14f22624346832e880b0f1c1d98c5482031014080475d8d1a1d728c8cae1156e262488c8a8b20ca136473cceb5033d0086010857305ed36ee5708989151636ec73c4d89849a083480f4021880e008441f8d889cf3262473c8a78904b19a441284f09cdf09b4737518b95c228d43008acaa30b35d455b517f8c7a17f28b0cbf91f91008601085a305ee15cc78a4f579eae1efc51051538f5211f28a8c29b20e9008601081d105ee3fe634d857322a133863b48ff91e863382010c2f70ae60bdc0108d89041a0932010c2f705ba01e45d383eb080a362441090ad064613e483a915300ee00828a9c02523f2056a8a8c86f0c41362617b886f1b1137960e887ef1bc93c5634b90868da32aec53b86d112fd265627c8f151329444e889846aa29f254c50e833514710f3e65e83cea25f410c70c8272a10f3ce4310499595de132426589949f5b1334268897e9b8f16843f68d898d361882694c4cd099e25f2588c69b0b3a168480f4197832e2c425d3c69b210e18825cecb9d1b8e2e9a3b4d12f1215040634d8fad1b1216d46b885830bd234a42b5861d1aae453c08187690201453e82a8cbd0c7a0e728a3c60f2491451607e80f503cd424e3f78da89e531a6c40a4ecba1f20a9a055c03501550e663f68fec813f027c1cc4e87816e02f40144daba23611aa67cc1ef069532666738b91078a33622fbc3b7077e2e32080c63d0b16203c1ce8d7f0bee0064080920b070531de6ee822a98c7402c6314c6d95561544849838298c72aac794837c8fef36ac3fb861a973b33d46e38b9c968b31b411c8b44879b31dc64b8c9d18c632641e68c9a995f0a8417b4c69939e272c268893c839307440e481cb00761fca4a1c4b7099e250a623c7ab0052079c09082da972f101c2794b6b830648125b4cc4716d62da2093d0a1024d2bc66348cb918f632d465583cd195d2bae67c862090d32ac45658acf10d22a124dac9bd05ce26d21d1c3bd07460ed45cb46778cee3b2a4cbc46b08ce06b424f84f29327369c7434215842a382225fc4b515e22bac25f8992896b265c25a50bf899642fa4f4c9e9098625124f3c9e7181544e65408abb227e))) (q (q (ReplayFast.packedGroup 6 0xbdc041843f0c22308429f91571efe20746d48edb1f7631d2610c6111b6e24dc06383eb1fda188434e890f145e2ac45658a851af22b3a080c0fd01ea1844080914520b60ab41888274926f10fc49b8d97184245e421d8f5914363b0c38ec71d06cd24de61091791d763a5450d89369d2b119c2358f5909363a5249bc9371d870e248294ebb8c4e119c2358c21018e020c07e80f50c1e107c7f68eab09e60bdc77281591d863c3450d878d126d308665e843f184214fc6cb91570aea1fb423592691f2130868bc843b0106031c21f846b08ce1f5c610869d1aa62e0a610c0b50e3a03d420483e900b23d947f68f91070646cc89586150f1a303c6108366893f127c21c4df9958e0e725aacbcb16aa0f145e94db98d8646f2089cc11182e044c6044b8388d6139c39a8c3490cf2e0c5bd886719552e0e6dc83c107862e0a6dcccbf078a2e02680c5870b1636a2676d08512611e5e29f87970e05334629b8f4d006a3f82063c0c71829323632d8eba98df243c517812d1305031e0638c2985d6302a5ccc53f22ae3ed490347c79b72321a3cbc7ed1e691d763e38c0a818f031c041875d24aa3d6c7a38515119a495a3aec08320aa1e5c063843f17321d74614920722ae386a614cfb50a7e386a3aec08321424084063879720aa48245cc87c103fe0bdc65e91790c220b947f6875c97a343ac2354b999f7e386a573ced118352b1e2c38ef6941315ec6014a07940e466a3cbc2f70c22020c65e905522f2408485082e50f2e10fc6cb8a09018d2a46563890e94133d6c7ac898f9b6e2ac23cbc2f70c22020c65e905522f2408485082e52412263c04190a1204200f40408ff724aa10fc3cb88cd816a481a3cbcd9f0e821e5c466498f8106482417b8611010632f482a91792042428417282f70c223fb404190a12042031c21f8ce120fa263a503c49b1bd51c7638e8cd0931f36dc88d846b123a263c5778a3b13ab04b45e84937926e333c60749379b6e0d9a1d8cb99076233b2444d21307f60fe444447c785722eca30ac1ff1bf114361598c2887e70cc45e442eb8c2a0bac6808a1c85cb14343e382da818f020c90480c685433e6c17b4285816a3eea11bcf3b04dd031e63783a701060fcc92a90ed1eb610fc063869504e64624142823705c90a1602b915f04ff47947ba42378c223fb2063c08307e631bc1398277191a0c8c12890d1074e428492a807721da00f47ad843f13aa09fc1728237182a184416d82a115221d0490182ad03ea281c1a0801f0686372c8718d2f0e12031c3438d931e0a1b24504427f887e084c1d38c15126e2a443a081f506861c246c98a0704fe0a14504c5ad15cd281e50384851411323672282a384b20d02150c2db05420a8c8f14c6fa2e20fce1f98083214201dc5b4876890571eec76d81d087e70fcc4158083214210fc02c8fb5207631bc82a8d970a7e350c17d902520b20bda3e3c03b0f8e3f721f9cb69010610fc55b8ab9182a0fcc55789d1816a0bea172c2f705ca46bc4e88c8c90572da404190a1105601dc3b4c769156d424608d8a94a0f304648995059a4620b6a829d203055927564ea89d88ce71b2c3394b7d8c2215fa57bca41111e0ffc51f436799fa0d9c3bec77d17650e9e57b8b7d074e2e0a5bec3bf074a2df257bcb7f19660ecc65d43a7874e32da1f6c3ed15ed3fd6267898c9eff365c3814e778cea39da7a0c6951d752996566890f13fe29943bf8a849d870f4c7bf85669d571a743104e6f83be0fa2733cb61181e0eb46094d6ba48a35aa711c58f04ca485c7dc4ddf8a56205a6ecc5a5073136165d98d8518112dc65b88f089b5737646f5475d96d236ac3ae4dc189ea36842334db988ae2f1a6cbc51d0a2a15d2582cd491c5124de3a08a9105e2274249acb05126a24da582c483160934be3428fbb24b12d4e1f58d2e8e3b00d45a94367981e0d9c38e8c089b23172460e439f873e3e0a6b8c40907d235ae7dc92171f052f8e0fa8be29a0f1a042fe87dc873f485c1cf4cf59a161022670d13b156d26d68898da885d326d47fa8a6105d2243a3e3c1ff0f8d2336683898885cb0b944664a6b889a112c655444388862eca502ca0515da2a4c535877f1239334e2dd829299a32dec0198bca999f00d45b04c758c763e4a623cefd0fa91cd62928734986b11ac23384db087130b63468e2a8d8b0dcc3624c2198260eb45b04b9799162ddc1d68c86960307740e140178fee005a290c69b1b71126625d849889530fbc290430f861e12a23bfc1f50efd20260e8880887470fac1d14a9da15a3b0a4b3c5d71ccd24b62c08c7490273d0440943898a4a0e223e6c7f70f9916fe2df87f7a12201fa3f3c49b08b214541ce801f0a2e10da238c4c508e1029e1fb80a68e9300c43a444a9824612a23ebc5831eb1111e223892c8eff16b44b3400b8a6a002a0b8c20902e11dbe00e90588ebb13dc60c919b0e2b265458089988da31b441db8cce8da333441d08cd280a330446098bf5182a0144601443f803a020a203ceab18690cbe663845717ad0076203801c85cb35ac1724101a0a2311a00ec1010b46007478a402182da3bca00ec69b0202168c6b880210c221dbc00e832f087e030405f80b91a4e38145ce82dd1bca0c8c36881dd03ca428c3d585eb0bb247945af8c190c7211ac3eb46d19b8215bc2b586110ede1e6474185d91fde) (ReplayFast.packedGroup 6 0x28aa74cc0111ea938564c18a85159a2ac44ff8eed115935ce05187a893eb224451089f51496336e0fc899e8897112c66d4a0b91ca27c451b8a1d0efe282a6b5c1d10b4a1eb43324a11944a28444fb88eb0efe295a678c7ab05b5336645a83fd15c52e365478a0315c629a43bf8918936326c446589cd13721dfc4d343dd854e475415490f907ba429a3aac01b1f550ef65c683bd0786336225fc38b0eaa3fb2170c4b505c212fa470c90f138a01ac456432991c223bc19488e299b7113466d4ce783ea267e2d69034897b12fc25e84d5133d337e1608a5895df05ec25547158e2a2bba13ec27d1881335e05480e899ab443c750878c999b3f143814ccb88ce07344424bc18b06481257bcacd15962ac4542883b1305224e4498af6949f2f0461f4895949e120c4754893912622525e0c2bb1781331641c9120993f3c0c8904b4f8b16349a58cc0f109ed2c4e58c8b4f078e2c4a5c9c01d06b30d642f247d380361f4a5c8c63d0961102e1db83a519ad0d661ac840a971b2e345c883b5172531a67d68c6893673a6477b89b2993b0f6c4d04c918f5a198a647c85903ce268406c802898f32de464e80e51671319604c8c7893673a644d94bd983f23c3a5bad2230706006406e924307c92a5e3068b7494bb3d244788a5c92df25bc54b431386263aea531ce9d14c52f5634d801d00fe14844a84b8b9946192c64f4b87958e35fa5c2ccd919be0eac6734b4d878a2d324ebc09120c526f60508d6a8f7f06f472e44558f7e453a229c45508a62f5204dc09b03cd1f1e3e389bd07860f1466a49bd97160f045c3455f8abe35ca4ddce1519e10dde1bb893f8c4e1a6c00e807f0b3a44a21bbc24906ee43fa239c46708ea11ca405c941137a278485f8d768fb727644dd893f13ae12ec6bb4093812603123e3cccd19960f1c5c2448b88c6375a1bbc2eb06ee33146fb8e050ade1cb413b82730086004c2b5869f003a01fc6b78c6b0a4a09842c7858d1912122c28381db1bea1f6a245c4e706810dde2b58377003a202c6628c65080213e400e8c892446321c64a8bad0756322c6cc8c8f17b21f1c24d848a991f0f046484c898c1e3cca632ccc51c623cca245cb371912323c5e38c650915202e8e18b368c2f185c297880b233110c68e68430988f16dc6234ef784c214ba663c27b1bfd331600e807f1e5233141bbd1a10bb21a6c00e807f24f618948f286a506ee08aa662c69b04f641ca612c64509e50dde12e837695233b94612491192222a423e9c4f120121f4a368c6d1199a33146634eed8d221e2a613c01b184d2f5e1758b36968f2d1c0b08bd69b8b2d244644cb79b8a232a1d4c3a9196d3b0e61a90a712053aee2c686468ab347642ac4e95a1f20aaa23bc47707d13a2600e840a9a3334646064e87a4f630126bcc3e71a6703747204559a0520df4805855905b12c3e2e08b0e9a43270444183fb1395343e93d91e496eb183c1c14b0f81be0a524d9ce890a5d08d658789b3047608d45ba447388ce11ac239912a86ef154c1bb4d0380261cb265ec019003645d442c4c278032061c686406f806201ba5c4cd0d1d0d2dce7728c26961f2e24587823916e53096612847e98e307d489e4c279a06309403b4c21834a34325ccce3708f73554681847908f6156c6124b6d8a823ed2580c2b11811224e1fe83f911252be61dc8cdc8f7f1efc547833712e11efe1998331131916c65478a8b09722a22254cf43233e28e21f6ca33145628744f88a37095228b21d8c7bf15090e8e1d185b107da0ec254dc57f0e050b861708998918304cc09888c0907320e450f8955066a290a380c7011c9523362cf8dd8910b49ac18c483990722a6c19b897290730cc441c4863910a27944de886313c11d067dc8d4287db0f0c5b641ad83c22c02078c1b9035a079a040c081212a0154041803918e2020404180f92412020484a805901e23d6c02a808301f2007401c8077016a1da469983ed182903c6040808301f24824078449f88d6127c23340f18102020c07b90951b4e020c00e808101f203c484a805900aa01dc3a086df1b2e45e482a8c150ed20fb41f18b99067a3d6461084a715f11d0600e8769182a23341f6c7411a1e0fb48a04af99bd630545df82e507f22be4608846f182d3086156905b24192efe60790d706cd2d660c184b095f705f47984a51836a06a40f3495fa1f23bb249ac2bb176518666a38142887f10fc17b45cb92b625844ab895f0b96255221fc6111d551066096842885d318645ac83b3078a2f7a172c93515f50a8e52b88ed090a2942080c273054609da063cbbf056a309a040d055087e031c080803b083245e40a1808100b20b9454a8f2f00aa01dc1748d97010603d407e840900b240941f48d211b4d0ba68d78dfe85cb04048bc8a95018e020c07a80fd0076020402a8f0d028632f417b861120a20b941ba878d034e145c7a3846082030ba40808be39eb6189a518ca3511ca1214518410185ee0ba40638f471e36015428b9179197a00f420c91710202020a49bc48712151e5e2418ab2871b4064292838c85d31e5c49b8db717c60ba46054be385ee1e5e49b8db70f2e1d7451747979b6e1e5c49b80c707d610fc16e8c210ac2365c30f8be31562286c43384a107aa47925f1c39b14362bb4572891d17c62a4a40ec1f50f3d1e5e21f8cbd103a189c6cb8796903b)) (q (ReplayFast.packedGroup 6 0xd0405a83551c9921a66db8cfd005a0d9c7e78869181d36262c2826e9a2727fc72b8acc99cf080c07f80d11e912d9e74e8cda8b672d9c2d94c3f8d3a407a5b3c1b308222d9c6068455095205e41008f91101530f6101903696cf06cc2088b669877221447d4b67816a2d9c610ce0b1c522dee148840d03be39325b3c259165b12a46064869806e1222432cedf1f7610323c3c8cb1372273467389a68ddb382c7dc8d0a882310442d9c43f03651046126820d11990ef66db8e14837300c401b8b1a836737642d981b9041e09a413581b3077a1e1c21d841102060fac07082dd16f62aac6078ccf10ca0d9438b87210d461ac46068c11164e306c88c804f1e9e121403745b383720b74107826904d606cc1de87871b12040c1f58b7b04b2410c12882dd1b760a6c1f585b3187a2d9c61d8727078601dc8a88ba8882306e40d98dd9077a1bb4107826904d61e1c12682f51f22104456082308f0f40b47ba902a8ddb0d5c134825908970a6c606441188aa1cd461043bd85ba06e413481b304d6040c1f58dd90812035486f886909ee115422541b3837209ac134825105ba06cc20886ed077a2fe2376c9b9139a220c6da89a6882306cc0dc826b04d209341dec411042616142c984130e6a0ef42078b690142388c80c82c91a4a37ac2338b2c8823084c13582690b26104c1de840f16d2194c32c80a11f72388c7f98ddd09c20b2470a82310f0e281a1dec8a9156e2ae45408c4113fa1a4c37641b3837209ac134825904b630fc6ec8d13050e0a242c28413095206cc20883bd07ce2dc46a191ab203235526ecc1b91b1316141078dd8987f06e412c826b04d2093411082891b1212a420981b3187e3bb45b34d898b0a083c2d28e829a273b7c2084ce1849a0bd47b94c9f95622b2c56683f910d12b0e8a08ce107f22b0a5bdc24d17f231a2596cab1159622b41fd8c14818702ec061802893eb0b247c541b983722cb44fa826d181a12a48c48f0a965b0b740dc826d13ea2dec1268bf922e62cb25bdc1b904da27d439a845516f6308616e8b7f17ba221457b90791f512dfe5158a37143a28d48778fd496f73e446b180851582444408d83cf1c1638a47a886812166118253acd631427444408a81171fe127d60dc826d03a223324eeca13143a0c9c4a94997a2e612f653a89c0896b38dc6aa8f7285c312d425e82e0926f12dc267898691a31a444ef4873a022411a2dfce0b23b216fc8ce828c90bf205c3d685fc903f267460c471589da207a215c77d1d39103e2078e1d1971103e4ee8b7b076a2dfa1e7c23105ea08b21d1c1e303be070a0dcc26f03721c5419c83a3079e103c8169043020607fc870440f8b260b7442f840f0a3e10ac12682f5044608c2215c2f718b20b245fc88d0881f1e347f582a917f209346aa88d0879f0e8c1e781b90e2a462405a829103c6077c0e2804509ca382c27791cb1f6210ac48843a3879e09bc0dc8715036206941d1840f20864384081440f85ba3e44207880b849a0bd48ee440f9f22308440543a3837209bc38a8e99036241141e78e0b206e103c7df83a3231624dc558485f9b6e1df442f89f48e2b0f3c39a8f9104de06e4042832305ba0d048c480b50e2a093417a8873205a3954190823100363ea2439c205193e13dc7058ea723960e8c2ea918b1e0621cc5404715a2c20bdc15e82c909ee36dc38a8c8283730f3c728824d1e62344c17a826f067201147c887351fd611ac4cb81b923ba382c81b8d891d4e47bc78190811461344e7988e5104de0f3c17a8341132e344a798ce51049a09bc1e782f51e6206c409c813b034a34346c48f589e63394413783cf06822b0417a824d1e623d667c882309e630bd405a829103c6462419087351a493946728826f1f6a2fe479883391f8a0bda798c3cf1ca22fe416e8fe1079e39445fc8f309ca3394413783cf05ee0b2c7ac8fd1205a0d5c7fb8f489fa30b2c7e8900b00b63d22805c0f108d53f4670584109eb30bdc164826f079e0d04322899d09e63062728c26f079e48fc16e82f70c2239445fc8fd120860b6c08c8f591fc3040c1f58c689fa33ed417b83cf1e620ce47e2cc591bfd3cc616e8f309f6b02d41474e519fa2394481688631eeb04e47acc13b21cd218e43183409ca30bdc1658e51036204e409d81a51a1a31cc7aac0d9082139467e88ac1068239447a4cf910459394605a829103c6218a689c46723123942431d1890641202e5fc832322e6202c0df8a6b10c6274a208c4111a263052405c4f714d6202a610c22d18421e1a798cf3118d12b9e6678ae69b1302d42728290993f3dcc7c884130462477400c805b030a490c1f18b69193d0f3e137865b0b3e16946c483cf203d3a9e81b8ea69e872a345718335131523ee516888d143a44b451b48f791ee0c9419988fa83671cd462081b314552cb6634845516593cc644189cd07fe272a424cd7715be267c50040d981b2212278dc57f22ce1a124b9ca1f12e60cac5394d15864a25a2620cd1515710ef61de8c408367293c1ba81b293d31f7420645198cfa14624a1c94313d13c3e540833112fd3c3655c8a8112fe395c4fe44178cf6105a782d0dd08193bde6ee88169ddb0ee461d4cdb93e228dc4468cdb14393aee51b8a0b111a0ffc51a477b9d3a282a286d01b0a7a1dea0d9c50d187d069e0d981a703cd3a7651b888d07fa) (ReplayFast.packedGroup 6 0x10aa056c051015613940328197036602b42c987c10e6a1dec1558884815b08cc01d87c1028610ec6088c1b0a8e305441f8c0f19b21eba028c0ab09ca01940cb81b30f6a09b4134824100a2209c6ad85930fae0ef2055c2f5100a072419c81b301561cd415440ab80ca1e740e48269100a062407c80e107d6139411981970b2602b45058bb121062ef48eb8f4d0ec61ad40558b62815b06cc032879d100a07240df80f501fa03e429a923f031203846a38ed30c0610ec0438b61181e02b460c41c9900a01943ce80f501fa03e403c807b09ca065c0d9826f0392202439a885f003e097c156884090bf074446c48419d3213a405a8d70900b0bd40d980650f3a01ec07e80f50bd60fac272859314161df439a8e948f3b20141f584e500ca06cc2c982dd19b60bd45c687c10f3a20fe777882b00aa014c60681a70c9e3062415ceef100f06c40d28da6900b139403281b3104e0bd43e083eb0b26282c3cec79d0ef91396032824109ca09a47da479d8e6a0aaa272c06504821e7401c826b09ca40e43e0479d80ca09040d9859304de0964403882b1c8a02d44028eef0f3920ae120828504823b7c41382f505361f041538c3a904f2b04777480780ca090405a88648f83004c83345358a7a14d462647af8a6e37223cec28f052609ac1d146b3937a09ba0cbc0b5032d11ce0c18b908703096c272419780ca020412087c11f7601ec0d982dd032e48247b280591f2248fc1c083831b7a0bec2c18b6b100e4284905912b212211ac8cd8c9e832f019402c808103663e4491f83810706100c1e982f50f3a065c239846702ee46cc8a2419781fa03d491f80f907d601ec2c9882702ee065c35987ae904f13dc8cd8a648f3b019404080fd036603d402c8f9107020f4c2018383247e03e403d8ed318e631f46a381e10f5211d43ce8ec504be11848988b2c900f02e43d491f28f831f0403281b30102090417a805900fa00ec0098f650c421a742c98f910e6a0e041558edf16ce420475d47c180ca3d9475584128f6b1154606466598ea19920d9c0b503661ed4032808104821f0442086951bbe385c32f81d08f6b019404082f504821f0405a85930f6a21046ef47b58046210c41f8821105e1ed440383f90efd070e76981c28f8301947b28fec8f0f0904040475980b2441230dc6991c2d17ee06985bf9c161dba281c0991ee513fe1218a6c86ff140427f80f103ce209c34243558c36318a159c4611b7610e204cce0b0131036e8d580db01be0dfa0d9c07f119906061598c2a813316fc8ec85131d9d01465b4805080cb0194666818080cb019471380650d32060429f81b30aea455c2a78759030206cc29f8a6d22ae019404c826b051e20aa04cc18100ca14fc0d98a6d0f0e15d48ab8d2d0a9e1a6480b92690c76140c04c8f048367019434c859f0302164c12187c104d609b40e881b3040640e440882f51c9a37b48368d2b07da0fac2fd41b38f8209b41358181048601942c98f9d1996358c2738355077a37ac76f8cd5036520ae7ce859310be46ec415485f8b26217c53a907a90bf3e74415c44907791f060c080650d321f041018c3d21ee03fc06790fd03a23e4c4b3863b1b511f060c0824300ca1f043c3c6550cbe1a6428183eb081a3b7c3c38da88f8309bc03285930f8246ec0428355077a37ac5ee825919aa49ac4ee47c18302090c0328593081a3b7c3e08e1509ce332a3e0c44d181d01960c08065199905f630e8a9a80cb060429f8d1100ca05f419f80c121be347432986590f8105f6415817d04da07441358d110302187c30e838b0a3235ac25f86390aa23dc442490a315e243a41708dbb0f8521260798f16905701940c086531b3905f603281810a7e05f431d861f0f83405c2ba417d9a22040c03281810a7e34b48ab8a6d0812187457b40659a220604121882b0f820cec7cb859f0a7e09ac05c80bf1b9e40e40f081e31d9205f43e1806521d2459c74147c190560cec0c08ccb1a2240b44159043020610243e081e903020cec13782591bb60fac31d859f0a7e164c16e84b30cb2405c30e90971e3611e44248ba890573444415833f06ae03048df482b8302217c415826d199536ee880846a9997187c2b68d6a9057217c0c082431a2214fc08183eb08123b7c30f861d0ada35ac415878787aa1e1a57bcedb0131217e0c08d110a7e0b7432f86530cb207446dd80bf202e187417a8b7f10be0b745bf8af7010a36da42fcccb08b63f7442f45fb94ca02146f585fb110936ee16e810304de102417a8da90b822dfc8718011003e0a9c09e888481333b7c1378f93195202626ced1571b5134462098ce796ce30525bfc9dd16fd32a68cb8f82813302641f44c49a4fa3122620cbf905921df2272c4e505192e0e14487d496cf310468883fd07f222c258fc077122123ee6a4826e8f0f09b419185930cbe0cfc7468f0c8b6711342208ca8882336741494355945e30345428331130506ce58f888513ba23ea0c0c5b304da10440d9859305ba060461e810307d60d546738bf90f0d0d561018f91205a202a0c0c1b30302093421f4181836610fc16e859306aa2d9c2d9826904da10440d98181067227d43be8869837e3cb20c0c7351f220d0417a91890462060400d8ac11f5213e42c983bd17061f5c236886886ab16cc1348e0b081a06cc91c85b304d2382c20684110366))))) (q (q (q (ReplayFast.packedGroup 6 0x36fc3af438584ce0e8a188c481044603ec079824d05ba030405f80b905ea0c44031855d165a338478e91df109e0e12188c0b504e2093400e8311110a29646b8431186223b2c3098d0d1375128e34092748903088c07d80f3049a007405f80b904ce10247058481165a3c7425a44818446099c00e84091c16030407d80f3049a083417a9189016a21242518341090204743e1805f1a1a06143ce8c1889470cec34a8c05217a3ff42518c26890303041a0826709e623640c28ea51fe1088e13b8481049a09cc46392030682088c7f5869508563a5a240d02d049a231c24082f50fa620f4101869d23123ff241ec481118e1f4c67082dd0efa410c03b827306460fac00e8a530812077c05a83e905461da47c1833b108620f44fb47d384e6034c12c83410d2a1bec6a98afb0edd131e513907514ad1206463827310e61f4c2638c3d04b212041a0489592ba04bc47544818646410c16e88950efa0fac8c480770902301244ac0db0c1e3fb2240c4b3090241d444a8a488fa710ac007836a898f338417a88c710e61df4816824d11a209cc821902d0fa60cec27b84c7183123461018d0d17051f4e1a08f830d2a462403b8c050fa642f2463d02d03fe409c1ab80cf1856147440548738a8a09cc126820d04660bd4439822104ba09641448e83068121ce05a887286cf1df4139801d1f06286c1b38a1f12aa29044738a1522de04bc46848739ee61514139820d07d60b7407088c70676098461f84f7233621cc7ab48c79ee609cc81683411f061a5438c8b7b040603fc5ca8ffc8c63007449c88c70c6223e2552c01d154931d63268cbe86273a5c189868498e707fc5294c67950a3e9c689898298c7365c328853f22ae3dfc3f6926898a7292c5268597147530ee7108a1e985718547234c259bf233d25f5ca39146e165c51546638cfa1a043314bdd860a3b2a5e4c1e321e6479a5e3c545203d2f063f68f328aab15541c14b95819e496a1bfcb5f06fd27764ee8af195e20cc468a4b4b88822d2a5c7c63b1645027604e86850b1a37ba5c6cf0f14552e0e6fb83691cfa09325bdc01d08112dae855824e968314f46d14b2d841a018c0144b219d6a066a587d0cf215d1eb62d58e4e899707443d6838a8853132c2144771a1f21dc257dc0db0dd92be61bd8ee495ef262c4c483f912fd2bc687d89709547325c59c8c5319410c461888eca94b309645bf471b8a72166c38d8d5894870fe451a48439486210c52c4a4394862a8c51f406f80de00c47cc47719d2a429c414409f8946027a2b2c67b0ac9146628c8770852b38dc14a8b0f21b52b9e5c7902e955300741f58da515852996761846694a7007452981028f3b1e7419d899c94b325842678a5893ef289452c89f71d7a25724b3ca271aee295a0cbc19712cd29564c584d915c5294e86180fe941b1f0c8214a0b83de1e7a4dec9cd0b2e273a4b3c95d14a6130c51f4195832a259a451c195137a07cc45149f384c209c24dec19512ce24121dac3b5195917de2fb8af91729248e1e083ab17d5108e00f842322a5184e7728612896f248c26684b692cf07ec79e48b79c12374445b48fb834a04f2147ce0d1fc60a3a43ac87511792366612834085830b0466f489d8b4605f2438c43900ed12de49184b715510b0643882c1096e295242fcd2711f5210e26684d912b919ae50f9075147d04e609c866a908313cc845917e87730ee465c44c7898e292452c84d3147d131e2638a3b0992290a263c4c7099a293241fc59f1d051c562b7871490131a6488e48058fee334a3ffc02515f5185606086148a47148c79447d7842239923d7c20f1dc51e8603f801d0ffd0ad603f801d1085042615a81088f3b03ec801477f841a3a123bdc07b1d891d063d085f08e5718f46fa47158d361caa35ac20d1d591aa60ed8c6688e307bc238443983c207946b941c7827604e40144175838e05d40bd84388ce71d045874665a20e2272329c16302ca2c8204dcbc10136490a2dec5bb0521146669b8716856f146415b82b91791146664282bb178d13964738a0d143e27cc3bf8a4083af1a441a590cd0e1a075c33944bf8a8608de1b68714832f3f6425b84cf12b505f603281971a2208dc0be43e387ca0f8c2de838282fb1a742a191811f223d1c3968b7d001e0bdc118817d049908de6888065046e09a40cb8e0b0a86445c5bd4197846e09a40cb807f00ca150c2c9859f0d2a0cec32f865506d2344461f91bb08ca405c2ba8ef90f1a0bd43be877a888b31ec3548cb4882f38441a0423780ca08dc1f6cfe91b12460211bc23700ca150c34a84170a323fa4688872d002219948fe84bf10c908de0328fe900ca150c11b80650a8611141f68ce6888b139c1b4442b85ea093414490c887db01947f480650a8608dc2a1807f0b3e1a54329901f1bee447420943bd9312261424288be87732d040728b80874739641a041b39fba06ca1cfc21f1705072610f87d4836704f41a081171ea5065e8f5806580ca01440c0c247010102b676d8f9080a30144040806481573ea428f8faa80a3014413680ab0466065c60a8c1118362d84607854707722b9a028c1d100ca014403d80ab09ca164c05680c11b9636f413780cf0f9e0e8c7c981190272046c90b839f07da30346078b690302111455840ad83661ed2028c2f50156019402880ad067220ac60a87c1054e) (q (ReplayFast.packedGroup 6 0x11e00b8ac1010a3f7c151827d0c3e1874121801d04e634bc340917d008e0f7460284e1067630948714047802e09f41519043158218747ef861f048609cc697917d00ee43442c488110ada00743c8902d0ae20db402381972406458c42087810ed10a8e0dd8a7484fb124c08180c10926005c13e810305463ef4151803f1ac6045c7ee80a5241204a416e801d063a12cc1b3829b23222dfc68b84eb122e2a3417f898a863b02146dd8d628547021490482f5003a099c126850305461a5437d833d09010a8e01f8d63022e3f743ea427d8926040c2498017010a482422f9189180a1174021813d022e12b44ce91ef1fba1f5418e829b1a2e09f41514509a3123012249c49303fe03045298493018209dc2498869002d131e20f899c8927005c53a82770926005c53a83eb049a0c8c4629043002e2b040428fdf05ea0b7410982730fa649647b98231217a01dc289868706da13042598ba9068e41d43868ad32092299a260c8670ed1124e00b8a75205a080c61e869d0c42183440543f581a63eec1fa88048857080c28443f389ce19a2111c4d90982261a063cb31189201345fd402d8ece307200bc02d03a2005c121856105ba00742b6857105ea187430f842b0b262a6c2bf84cb0f76204425985a90f3a01941f582231c0a37dc52984091d62410c21081e91dbe031c5d48d770f3e26244d183f2885700b40e880170c3e15c42b68c9104ee03043da437f8c3e074437b8da9136616347c343679bb6485c279430d994e32cc5e78cbb1aea15e438d419784e60074901825f04b23e842e18d2e808f09cc821834103fe409c1ab837e805b0c3400b804702060fac81683230486158416e801d067e0cec01685930a7e01942cf865f0cb619541348d351bee405c81c8013002a205c74182f5054e35f42d48e170efa231400e819714222c5c263402d861a0cec19f8017008e040c016824305ba0074868827307ba102476f856d0ae20bd430e87bb21c6004400f8d35054e0d9a1eec2730676410c1018c3d06fe03fa186c017008e040c7e3904304e60c340ff902706ae18541bfcb951c3236a2186c017008e040c7e38273003a4904191834124060c3412c8261002e040c7e383eb04860b7400e856d0c3a36a440887910b8617f48b1908b0baa1df44ce91cf0cd5011e21580170486099c81c80c105ba011c2b6857105ea18741bf833b07ba172c76490a30c8207342494641814a19143d18f268b970f74191801d07d6172c0e68deb18cd172e3be84f70e8e3d5a1eec46b08ce073446c437f802e187c30e82f5008e10ac060824305ba0d041ee90a306fe07348d6849388fa2442240cac318290f7613390390182007407d83dd06ff1df400e8b7e808f09b400b842b1682090c1339039018202e405f83230ac208cc16e801d01c2080c083856d0ae20bd430e861f2412141c1f580f309661dc424983410ffe191427a843b08ce299420a804706fe2a743d490470f9220043fd88350fe9011e32280c1014a158400e80e10b521a0487883210f8605a40238481003a172c36786411452387c52d46cf83de07ac4714641833a1b3c6c787430e1637346d88a2289270fac101801d01c237b46958b5f0b52429c24986d71bd6411c5108a4b103a23a2318c6891e4910ae7028016820f080c06a8403020d0b9600e891707f2245200bc09f002e040a161cac30df60cf214bd23b0e59005e0608017049a083414b91890d2a14ac77b8b22852f093400b833b052e14ac7f54297802e0cec133824d013e0b7400e8ebf05ea02d47148f73240e2b0c8408b7e802f20241268d230592027c735864105ba007490480b5002e39a421592070e5a2b0c2338deb149e3d5a00bc24d1012027c90488c5016a348c851920b0592084c3208297014a0b7400e80171caa38a4343829b04d6345c1518aa505ca0d1c232870d0e1212cc37c86ff0c620bfc161896485470074151442b8a26145c7c44017849a00740698221085609c40328735002d10ae126821f059210ac12c91d48c83202404f8e6b049a428c6918341241202d49058e551cd2481c320846712211906396836b0a2a119432084f29013202404f8ec9110a0b7400e920923120c745bf4809813e3b243eac26710c51e7600e8d8b00c9156e2a1806487db2cd40b08bc487472a344c58adb0f1e2b8a063c01d018e259a04fc3a3013e007403283ed096b167c2a181d107310fb600e83ed00c912065948f9523ad0e8e04f8269049a09b4816904306220bd4056c20d003a01942a18269015a006c7fb88cd0b4e1cd41a08fa91ea502b686482310ab602b2188c0b51c51088e101801d00ca3fa46a28e3f206e09bc008858504ca46040fbc63b1011031e00e8a111aee238c4f781f71a09002e0058c16813f09341888403044603ec079820d003a030405f82f50d3a462405a86210c163a5404f821f0faa38a472a8f1d04ce35247de8b59110a0a6c3c4409f844603cc17a80fb06221a7412686210c163a5470b91890182100c1068233003a42f47fe80470036027c063888516460e8c73984db08aa1e221d1d18916461a74310860f0c1603842a2849f203e2f6c4f98deb05362a8a063c0f305ea03ec34e86210c163a5470b80b523120304126840323b20834119801d0646099c2c88c3f0a6215147398ded09b60d0417c878921062ef45d88569018e) (ReplayFast.packedGroup 6 0x9ac7668f6b1c820f3438a829a88732da4454883918f10ee62ce83b887bf007403f86a51aad0ee629f85dd077247b471f84e71c0e176c71e801d1eb63fa42eb807f18d636a44188b1106820a6c4428c7911190ee62ce853f0e5a004400e8f5b01b638fc1b685dd0bb6175c03f87e918d647346d48465094249b41becf031829036e2a8853f0bba176c2eb801d00fe1f942d1859d01b62aac1ef837707720df45ba863d1f950ee6305853f00fe36a48e68e970c2e18f484d920f03ca0f947b886b32262064c2308acb159e22b455884cd07710f7e2a8853f0e5a38fc0078fc3070610840f283df07c9036e21c80db239a11ea2e5c4b50aa609ea22bc4571985170e07c87588b732b04029800f0d5206bc6d345b3836a32745284579926a303228cccc11686146465844ed846e451c2bc833f1c4e014433384ed122115e611b9248835b11f40e888370359132e1f58ac31b7a2d9a028c5a3097e08dc028859f0b4a0cfc0e88f40897f12fc19f85651fda08de11b833f0586074434a856d0ae23242186c0ad21bd0b0e25f82c3061912fe25f8e3e861b0cfc2d28237061a15b4265430d867e19642cf85a503a231aa11bc579046e16cc186833f04e10c362dc833f0cd206f46bd80c1046e15e47138fb90c92104c5b3830c8b7308dc2bc8fb70b670b0c1aa42379bee38142a08236897f3fa425f4579867e37922bac7ef23190a5614a8d0a8a5b47444918be5075e2f7a272c66109ca18dc31a88108a0b092c04044e59b86198225ac2330102279a256c7e9231111de0f28476894f005c5754493830a191475281e68903145c28987551f5111ce0e68f371de110e676f90c0885f10046a7442d9bee47da204c5050a0e1a7c206432d87ea0cb420643f59d1210221eec2f106950e4e2d583ef10c103ae81a87110d821cdc82680ea86cf0ce4723431d80f2020216ac08102050a960de8a74848b03cc3548ff08423389c82741e9a2e201920f0cd4711f61ada0c1c45b1e95056e2bd8256816300d47ed8e90815b020403d85710e5a056c05680b114be07a2082d1350f2902b605680b10ed2060c05881e9020a0fac04080ad048a091c2b0902903c23b7c4b782a505aa08441918cf285ab00745378924854b27e417388de84231e543ba8e248307164c05881e9020a0fac04080ad048a00740ad8183081223fc4798edf05be13920c1c15b0162298c0f4415b810209141239029016202b43b440b183d2041404085710ada02b400e840903060f540588f5d0b06056c74140b1820a02c407c8272830702c408280f904e602c4040801d015a041420480f90ae201e403d8183247e445c38c826f242a10e48a287f31f99060e04080ad03d215c42b6824702c6056e0e882d50c0e0cfc0ad40b1810202b40828571048e02c4107801d081216e433e8c6a8163020403d8079048a15b42b88105003a02b420480b1041e03f407c8247054a48547b287bb04221e040c181770e8211cc8988cf2830749ec27981831cc502c618e80b1054b083c38c80a10b1e378c6548fb900521fb431f82a5085d084639a87ae83d302041238c0a83c304140568b7a820b0414056801d090106ce00e8ac282b7074419187f50ff21ff43d08ee10f91041604082470ada04140ad81e900f601e407b81b3005214a42b8902524f6481c17d92151eca189434a81e10e82129c6bf41e183a214b4294820f08fa078419082110382403c4074211868207420f4c2110c0606ce81291f082b7020406a8079020a03dc00f8f1d00f615c4012815b240e477c90a415b8d061f8c68341058102091c8128081020a0094903921502b610b48ef415b8ae215b417d88111bc6160c1394105810215841238571048a428423180d5020a07a40ad8603072615b41b38081048e15b42b882452142118c2b080d5020a07a40ad86030366020430180d5020a07fc1bfc2731e22097c1a04367a04a3a0a0d9c393003a169c0b1d025107d056e41090d10b26056c3d086071815056e0e88323029e008a056d2091eb602041238571015a083c0ad85851781056e20180f501f202041018d49041e056c30182631781056e6a390f91e3a37ac50d871c815b020403c920901ea100c7ad8245207203e413985930ae2007434e8f0504de197c2d38b7d00f640ec7ae924110e202b40ad832307d603c4786415b87d6080c00e81e102b61adc78e857d1bd62812056c081241203e4139869d0ae200742018f0504de197c2d38b7d0b02445c39a92411eba091481c8f5b01ea091c101807900f619dc1b38903172e16cc0b18f2f036602b20b1c4f5037e3f3c3be816311d10d9e26d8bdb16b10d562d285750a9e3cd219ec53f1d050c762a88e6c86232ae445483f7155d0b0e2d1806484fb40f461a4197931a088c4bf40c79cba1efc70940ad89b615f4532404795560d5200bc0470f3a005c023801d018e02b40e88197003a01942ad826f0b0a12d42d3419781e603ec53a81a31a8e2e2412640ad803a005c02380c7054602b2063cf6f00c902b617a8269205a410c12683110159011e00b823304fa090c2b8861f06da011c0818ec9018e030401f85710ada090c7ef808515823f7413883f506fd031e0819209003a03840dd8d5d0c56021456091ef1b7610ec13385f1018e0b0c46c4047802e011c13b80c114e9011e00b82a3008e07fc0df8f2d14a5))) (q (q (ReplayFast.packedGroup 6 0x283a110c9ff049608840698023050a02b43c385bf070a13b482b8290870b02b40698631070a0d02318c0ad010a00745dc8cf31a2e33b22dfc0ad01a6492430587cd102e3b1c2a24385a0ae394a142c9ff0496034c011840f0ae2090c3e68525050a1aa41c28341204a394a1c2c0d30efe16fa142c0d30ae21f343058243043e1f0c79a80a5010a00741c2831f056e292c31888e8849727fc142801704950a1605682848497034c7dd824b051918c64ac8a4d142e314c3188a3a8f7f1a2479147a98c3200ec01f80fe80430cac01047a581a6476404c8fbb200e096465e9142828b05146ca838c8f4722345168a1d1fae28da3d0ca2f11c22ca23cecefb083e2e8a3cac06b11f91e4e632826481d707e42d580cb01d618ca32dc65b15851e46837808080df0584037430d81a60c321b8c37100ed1e0e37683f48aaf0cfc8c7438180220e02125c01d0b82155c81880ad04950c7e06987f7063d1dd606987f71db208744af825b1f76180c8184771a20a09ba3acc57118d50e0600f83808393072440947559c06026c6b2474985ba18921a9c5b706a647023a0c5c115851cee3078efa8a4f1b9c293472595f60fd238ec1890e3a247446088e68e3b04b40978a3a8e3716d479f46e7803a16842ce869b013601fc80f46c581aa437a355c01d15991a1e60286390c6a0aca32cc23301022fe2302c1e307ae2e422f7c5b51e1235e22e3c53b07561b9c378454b810209043134531815a040a26ecd8b115111be89283d509ba0fd218fc25905220a3410f86811d3e315418f444983120bb40968e790f71086e2a4821a886b381413b44198d0e104a1f6c5c720e221d21f0cf5b04910e9680b8628871b1a4467c4373809a206c6e982391a110d4e04d9182869f220c1f889c28577474c4404297869e152a141c68f02da10620a2c5ad050504de0b689df078e432a088c7e708b20dbc00880130719043e509844880cf019c62b83af18bd019e62b83ab189a315c1d28c5b18ae0ecc5b780670cb22cd2033cc5707662dbc020806708be06f4509814480cf315c5e283b316de1b1428985310a2e019c6288e7308b231742f6810f1ce6116462e802f00820f8415d8c430382416c0888297200a03ec7b54111a3be3eba033c6c50a620dc40338c5d08b204442f78435185d04461b88435021f114483f8c2f0c0a043c3c1406788a200bc08885ed026e420c15c8c3900ce0fb4237837306a61aac39d8f8d0e4a08cc51e848117fd1b161d98d5116dd04de088802f02c211bc36281368b7316e477743dd83ea0f7214ac0df0529108e00984228d6f1a6435b442f8d3e10ba23bc68308ed1c5617a8080832b228c27c81948ab716842ad44ed803a13b22dec22f0a3e083428985bd04511c2e2c387908dc3338412746d783fe200a227c1d1192101be227853b22b201ba367c81514391b3610184db23511ade31c910c8d6705dc81646a9803a09dc276826e8bd307545d745e78bd2026c2f346878b6a0fd2049c03f0376024a32dc01d1e05171e0f581ed03de21da282c0ad0a09169e00b82f689db13b42d380ad0f3a189a2d3c4ed04d6040a276c58509da1c0c2d3855b0c4d13b627686830b4a161410785c70b9b455c7f645c78d2a1fb480f8625015a005a276c5a50b0a083c34a83991d061fb480b855124d218e47828fb90e3112fe3c38ede867b15b412742c381a620120a7c14f05860cf20a7c14f1836168c0328a2b22e216941b6856102fa005c4e08c4105ed0cf654084ed12fe07bc2d18ab90d22164c1a4870f0ed612fc2e385cd0b560cf455745c7905e16942cf8561191a32143098a80867b0fac2d18ab9105e167c2d485ad0b8e27f432d8e0b067a09a465044bf83de459472b86750b5216ac4fe8793155e29dc705825106050b0e2d182c300ca13b45c642c3897e2e320a7c6a915020b0c4bf81ef0ac2168c55c85930d0e053c4fe46a985862e32343ca81058625fc0f785610b462ae4417859f0b262e3489b85a90b560cf455785531dbd0bee3ee82fa8cef3f7c3eb41cf83ea0cc436681ce8cd73fa40324667887636aa32fc277234a09ca32dcedf0aba3c2232cc0f900a9159e1e9856680e314dc03846559afa203201ec03d1d1d193e3d4905e847708ec0b28dd480e301c400387488c8302b4041463f8c7e136426689888c7f3fd4570432991ee0ca2315c09b174d01568828f6d00a6015409a405f9ed6016c02f81348c2728ac176890a8c0f2e2c3278c7487530f041d445f781020dda2edc8f11751086e11c86e10435175e67882db017e410a059c0350165015e88280570a0910d6309843485170a2c1394511987628fa223cb2b187230cc6c68bf68873045c47d440f802e093a1f0c161088d0f7e08c87a51dcd0f361e6908d12750f3609690b0877317dc64c437d8d2a2092192c97306fa25ac192895486fb0c9c1988a1481b747fc230409b8ae6026c04080da813716741ef85dd0bae14fc00e807f079a026c1be83e108723dc204dc3b90b3a0f7c1e685a30bba007404d8f03081e22a455d8a81155e2adc4e0868b01964334485409b8bba175c29f801d00fe0f9c1f081df03ca026c21cc56b0c79103e5b48511081d0f362ce83df0c5a168c1dc85dd0bb6175c2c991ed1c7a142c25981df07ce14441e6832304da2da489c43cd810216742d185dd0bb6175c00e807f0872) (ReplayFast.packedGroup 6 0x2fc05c8a750d6a302c00b83cf0dbe2a4400d849f12210d66341867d0e9101de0569043026a07942a6801d204a005c8aa83f507aa0f6403b8a1b0ed10abe04281ff0f5104d6056801d02690796056801d026a080c201867d003a079406082af23b20cfc58787a50a0d0cfe0568313802e092216fc01d0d664552157d02503ca03cc20180c1040602b400e80170ca21b7c587819f04f20abc6a38d62855f080c13f81070afa30d213fc43b17b637aa0f2c203080619f434180ad003a40dc58780170c49067e03b8153a086055c0cf4135a2ee005c81240c787aa0fd2049ca1b0e16386a01cc093003a0fd401c809580aa3cb47b640398dce00e46b4809307ea48dc2b9801d012a093420d90c8812b00e43738f3e812700e4373871a80731a6c01c86e7210d00e601c86e70d36007403f856b0ade38142ec8095018e36a430e88310c7a2e1c09a83f513ae1bb41f48e8b03be07941388077012626d403182df1f3904d63738e05018e2d0400e807f0ad615bc2ec8da90c7a20c4849861d012a10ec01c83eb09f23cbc2008f9d222226d45ea846b08da01dc25990b90fca054c51582af0269054e24491d6826b255c4a4895b211e253a063c0950bb215bc373869b003a01fc63580c7065a020c7b583771c8209fc19f825d1062442a063c01d00fe15bc2b5869b18d614942ec803902a617da04ac5d90ade15ac00e807f026a020c06383771b52187484988310c7a0bdc373869b062602540a3431386b209c20a3ce8b0626051a063c01d026a020c2ec8e0500721a6c20d8e41238e404c06383d68837017c7968f6a87af17642b5801d00fe15bc34d861123ca3b94312863d08620b246f587a086b30d0416f8e12826b17642b7856b00721a6c00e807f07ea275c1ac81350b76182c0a986a486b300e42ec83f50c82275c2b7856b0d36007403f83770c3a16ec1f481e5163d054e09a8ac70b160f5c6f18611052231da09ac3e91a1634ca031c461239a0aca02ec61118ed00e600e80392222017400e80390ad601fc0d781a30f9226841ed8d470185017634d801d0072188403f860d0aaa1f247b540398dce148c02e801d00723cbc200910280731b9c291805d0d36007403f841907ea0d6479f83db0ade381401c8063212636a423584670c7a46cc3e940638d360ddc7f380630cfe09fa02ec05d00361b9c09a917d1e7d04d63738523003a3e7400d869b22fa15541c185e31fce054c17b85b3082209c202ece730dce1a6c00e807f00ba04d42b9856b0ade17647e1841b0aaa1a142178bd50f7618f493284ef03261e8209ac69b00ba45f4030c6e70bc5017600e869b0dce018402e805900c63dac09a800f06ee384c34d801d08323cfc17b85f9188e1fd201cc0392329155633f860f0aa91fde90d91e48feb184400e807f0a4215ac2b98c5918da0e0c00d8bd48823007403f856b0ade1a6c8f2863d0c221eec2b9858d06261fa48e68d5518da38dc20840f1883e11d407884f28fdf0fd48a6405380a60fa2238c0cb08e11cce90183408b771a1431e8df8855f27c451c8a2d0e6628ca14fd203055d007e00f829f04c9111e5928446805b303c018802c804709e401185ba8fcf183c3dd47e5a1ae303a1dac7e519760ed465f47e58fca329c1dd8caa8fcb0edc5d547e397962f341d58bd289cb1a5427247df8efa0b243ae45758aea479219fc57504fd014619f823700a23ef23eec8e1164d1f564ca8ae11312135c56547d3826a13ca2d9c1a90b651f26030801b007e068c0d78c8e8c533d9431447b5a38a25fa3d6c5331a7114de29b83648eaf00d429d8fa4845738a4207822a8e3b24641788a8e8e2713843c146d7815a40dc82e46b3815a00747f48065049209b4060855303a214fc812883f0f691aae52e8c308c6341ac3ef87c287cb1a0425083e488830ecc1e2844119dd0f365108a3b149a291c4488c5317b10b7e7c2827283fb1a7c2f141c390b23f0a083c10713fd067e0a987c2820f067c0e18081079a2a140fe81071c1618c456580d30102437c16f82f109da35dc25982e10c723012318c5c11c160fac6a18b711f7218e47cd41fd833e070c04083cd150a07f41f58d830cb507f606990df010a07f41fa82df179e058459f42df925e23a44618819123907f6069876f014a437c355890f0d22260c51782ff034312cc30d419f81a6070c04090df079a2a1400e81fd1b06041c61e83eb014a067c498899b1606292c0d08aec833f0ec40cf8933123a165c16f419f8d220ec417883dd0e221b544c1819f0c622bd426c8ae48c6316ac7d38e4e833f07d4348819f05fe1c745268393148907f654281fd0799152e497921f133107f600e8acd03fa243c565869307ba1c443a9854b159d16fe2d59270879b070c542801d1352278c46780d30d22020486f89410c62278461e89d3014a0f344f284d905fe26b21e6c0811b06034c86f8c3d021e02942df8941003a278c34888cf079a26b45dc82ed21960cec0b689b68c63274c069808121be16fc4a088cf03ea00744f1869107f2133c88487570e260d1c17689ac8b7f250419889ac83fb07f40fa892e8a97214c55843858dae409a16fc8c30f5a24a2142c28511ea0b7c4744221a1f200a20e1c9ff0046088419181c304970c8c18f89dc8387034c0ff835701821acc0e1422193fe092c1108357061a152a142c2ed05ce)) (q (ReplayFast.packedGroup 6 0x45a460a42c792e200744c58691117e24f41ee87110ea6020489f82d5187a0fac4c483bd22121cec49b897e8523131c3ea426984e209644ee406d81a625c416e801d131644fc87a870d0df21f44036826904ce02fc05c8099052240e43418213043a258c1638f1f130909a613482430482103a134c97100da034c16e801d131644fc87a87090dfe3b7c146825104b209a44b48e4b130e005c03d83411f7619f435b86fb12fe33ac1fa836b173d01b6036831f12d200744c5913f21ea1c2437f86a90cd625fc13882511c96261c173898d07c3165c62242e7931644fc87a87110ea6182431c898915ee4424259838a80db22fc16e82e700da258a1edc4ef08c50f5e2598f2c873b351c3e5860301fd0dbe4de89c0865f05b4774431382c22f4a186c0b507cd014e02c805285e7194c5a3429f8876466c6f081928417072c583897e826b173c3618cd6824b0dcc6374123810a24045db410b85ca242a078c0131a6a2fa40788c330a7a2edc0858b49121e41e460f8de681e3006c8e38571026a154c00d823101e210ec8e38573176e004c044856106de456c0928123183e082c0ef87cc8417079c06f87a2826b03c421d801b238e15cc5db80130a2e182c1b7915b024a307c799841311260cba078c01b238e154c1188be90876004c18680f1187a040c35483eb064646c421d8bb722b6114c09284b3183e240483a889481e30c3421d8573176e004c078820301f646c48ad8453065e04942788c1f0936350c6cf40f181a63c7470287bc8113352c605402380460a4201bc037165d01b66a68774800302242f085d90ae601b400085410e5a004c008800f1e8e0db47028147086a3904139827b24b2479414f8dd7183e3712044c0f101121a742a0806d0e5a00547a38e0518d6149409a820b05e6080c8168d0f0dad0bce2a0872d002a01b4044869d0ada31ac29281350416003c206927b0c4a13148f285551bc6342c11841358a821cb400a813513d1082e03683e081e301b42a080890e5a00546cb8bc0811301b42a0872d002a004420983f500ee02245b68d9714da1c643f680f1073907de34a86fa81e30da47a38f19198d022620983f501aa01dc03680010a820da43968015001e3d1c702856d21be410c8168273011219542728fb9109a17c421082ef0a5d022620982730d523d1c82183f501aa437c1b4872d002a003c22c920b24f60e0c38c8de30b1e182c2fe8e830e6501b603680010a820da421d872d005600447a3836d1c0a09dc13980891b5204d420c8f2f06821ccc17c8b271766082c60440898d0249640a384ff10c901b62a0872d002a003c036855122fa1f9c2f8406d80021504396801500220da404486951b5201b437d863707390226000854106d204d4820841880db424c4268cff1bda39bc2064001800218ec7e340018a821cb400a856b0a9e00042a0836d176e01b42ee872d002a15ac3ec80131e8e48ac4268f330c220aac5da8b4905622392036c54106d217741b680010e5a00542b587d9001e3d1c70285510be23f0c1ed852f0c1e15fc3dd869d0826410c35483851df611f4078899d178500062a0872d002a15ac3ec83690bba10ec015800f1e8e0db470281f71efe3f1c9158f3b1f2208cc5a480890be23f0c1ed860f1c163ccc20980e120860c4c35483851df611f411880f1133a0af46058b3305720bcc37e86c70d5e00040364089909a13e47978f330c22004c1558b49087600ac3db88e5091a22fc5de8b6307ae2ec439f812b011118ee2a0872d002a15ac3ec85dd0022381434a861d1b523b6c3dd92690c7618e42a88f050dda3e4a2a7cf350a9e205a0fbc5410e5a00542b587d906d217740088e05102e154c2a788651db61aa47c981f7082515ae2a085dd0e5a005428f85250c161cd474181350832227479944c588261034799869d1c16184485e43098d0a0c244a84223a4a627b426989e0832f088c0cb84c509862aea111cab504462b72293c1ff10a112ae79b8f83179212aa277d0d902a30544506441184da40b2196c53f049d031602080c51fd23c42147ce370491069e31c8fb8828f16dc00e807f0d36149c04d856f238200e40a38c6b0fee0a3a0a3c527003a01fc2db861d0a42424c04d91c10072318429385b71b52051c04d91c1003a3cbc0d3858d1c160cb20d3c5270ad615bc00e807f0b6e36a431e90b90136470434d86170e49051e29386db0ae60bdc36d85270ad615bc00e807f0b6e36a431e861d0a42424c85c809b238215cc34d84ef04b610440a38b73050e10c43858085034e384c3c1470b8ae600746fb8deb0e1513be293809b09de4702385c0810fb91b6e14786a58c223f9a147c5270ade15ac2b985b7051e49ec12e8f7c8bef007403f8dc68bc723b42cb88ee8b7b235c79088d482af11f423c81571f8516ee06480ed1c1e3a6a2d9cb5b17c20f145f7458b88b23b1a1c0c381248915369178d410ad10f5e59582b916350dce1b983d7117d10d604d843489df00e4139448985ba1a6c2b992811bad11b676086da885f2aec55a883512fd106e656876119490f662768e2887af04bc09988e486e704bc0988952847308e41b943598b7a196203bc01d06b219442a6915503ca0fd41ec80771e0204d434180bf01723c7c3b4915d181d0d6619f81e507ea170403b801d06b2412c07980fb026a153434180ad0182) (ReplayFast.packedGroup 6 0x2b420942458ae617ba075c3ef01d508ee30683a4840f081c14b41cb823e072a118c69107b90096012842283af07d40eb41cf85da073a115c5a5107d087601f8244841720a4168830883c30ac415c8bb4839711d47cf91b2835b165c26981a79cee45920d2c16f175d066e3459126832b13642cb8e771c9d058e560802b0ced053e8ed89aa822f183c0a041158ae2151204fc4131829026e31380011eb634d47b78df7001e026c8fe91bb1e261a749048e4d08b2136c4bf81df241e189481285f107ce027c17988ff124e21ec490891f08e2246a04fc00100b238c4188409b8c4e38147b78f5b0002026c34d809f05e6101c473409f8a622d9a04dc7c50ed1016602c80010c4e026c2a1869d0e5a005402c800122e21b9c2fc901f02fa02d428e8585081e08ac32c89c08137016400087691aa601641fa809b0ed20de42a1872d001e45f43bb81150826035400a836d06d23544000917107d6189c16e809f07b22aac08b8411204e196439587da822f016408a84130a861cb4007809b22fa000433d83d922e20db4313809f15560b7434a86790ed21ddc1b48d5107d6045c8e4847d035a407208bc1cb0f3a082c3ed899d17f9026e02c811508260fd404d867d0e32053c915409b80b2000404d411580b200042ef809b9aa61da2049c5550c4101f60c881cb12fd016626e80e100b218ac0be4059927e362c60a854316ce0c441b491bb222e48ac42e40438b2e1efa01dc26d0ee100b66fc8780805700ac021802d0dce0192016c03b007e00b4080803f04ee010c00a8011001e071c0df886714d62ac201dc02b001e016430f803f04ee09cc0089259202e0f3c06e82651b52187404d801300fa00b401d8043002a0214593811508b617f43f4881105ee175c04991c2822b0b74021803f10ce118420a8115157625fc55b84d1183104568fe85d915fe0f542ea842f1501016602c809b805600fc13b82dd00860054008800f038e06940df811480b3004401f802b04ee09cc92c802d06460bbc1a0830b002a010c2a287ed187e00ec04280590136116c20f881e813711e46aa86e105ed0166042803b008600fc008812900b212cc22d809b13220ef45d48e7f0e221b540cd891315b21214568409b887612c41638f6907360f2c3b48c0f16c20f1428c4059808600fc260402d807e09cc0088043007600ac016825d0d2a00545e3809b1436016204dc0111992069c6d44059802a010c34a803f04e6004401d802b04ee00b412e8bc70ac2051c19d805104a20b7402c85a90b820a2c55c897f15021dbc1888a0a80b336a43168ab912fe2a041818a76805b09dc19d864904e6197c7c18577143600b4593402b813600ec6148249007e00ac009801124060a9c829821d00b1026e01d8c290492026c10e8a5d1815026e01d8c29049e09242a98561236a00fc01582770646003c11892350c22410c06d8f33032a224c50e8a37020a27c2015c02b022e026c8aa860d1e66045c01d802b013634b429f8a6d04f627348ab8561002a004400789cb03c2058c49e81c71f9107861ff8b5282c7164c2e787730ea639ec42b89cf099e053a08bc02b007609242a9853f002a058c01d91b50056092449685530a7e00fc00787030e6a3cec13781170462349492380db098a3a7460a4117807614fc8da91171eba3cec39a8043007e003c3088f33022e040c8218a53109a0fd491a81df036217c41e58375055e3b5c89582f9133a3a342224117807614fc8da8249125a3cec00784c519cd00ae01d8c0b13ce093c01d803f138200ac60a8103069e220c69083fd236e2732015c043007e399c0218535007600ac0089267164e304411d8c1a822b09cc128886706720c8c1b392591f061494257829f152629f448e8ae903ea1c041a140dd8b1216346d440db9602302a045c2930596079a03ed05300b314949184035922e121c56f40338d3a1d6200cc44d08a22f9a002cc1d16c2304c60787290ef1000e00187c1000600cc0158005027a201c03e4005800a09da001c0030519001600287c10056001400180db1d1e01fc06c807f0c4e1774209853f0d3a40946f88c6a800b036c8b88003006600ac00e850501aa03f4040840300f2092c276820d18fa351c02887f3038e1dec1378735072206fc19c82ad16c200d46258c2318660ac4160400381b600cc0158003027a2b0408b8115228a3bba001c033097e000c00281e904de0074415400583021e1c10784ed0b0a3bbc00c8059010209940f485a10d3616d4437855e8007036c01981810e2a001401590d104e609dc21c80dd0312201c0d881bf067201f47c180e101aa451412581e1087602d438c847504d22d840018c131832022c60b426996c2101460e40dd810204f47ef8ac10f82035407e839c81b700ac06e80ad01aa036c02c830c81b700ac019826901ba035490480ad003a0c347b28fed2042428483e909108fa0f8c1c1851301b63d7422f82c79c361da206dc3830a26424406d428d815a189a06ec0dd1d1e0a341864269806609a43e0887c851b06048128e8f07cd037606e807c84d300cc01580d5049702140ff861883673c74301852706fd00ce5b080331765034e90381b280db034c125806c81a7034c191801d0d5219ac13440d3981a0bdc49e80d3058e19641468fbb04ce01dc16a42c792a6007416587df010a0b1c13382a31c16)))) (q (q (ReplayFast.packedGroup 6 0x77c07a80fd010213b4107807b015a00747c1830d1e3a180c6328263062215141cc43118e5a3b1c2c585131bda3fbc8d9884c861b077c7c180f501fa014404080f909da31f403d80ad04421cb476385151bda1e4c1fa84771fd908862338deb14362ac20efc20f010201e403d80f501fa1f840ef825f04410bee1078029073a3c746f542f3803a2b3408385ad1442314c1a242d786820b5614d86aa80fb1e0403e42cd970e2d72163c02b1e950b167af91df054d0a666198c3707862d92144c015049d092e226845117c108de05d8d62844b42ec097813112b908360d08b0a8327064c55841bd805617aa01bc0371775061e00a827081cf07cc073408ba3de17c202fc03f0112090c72084810a8208dc560817c807f061c04582250112090c02f83230a8214fc28a8e0b04e615bc0de83f5007e36a460284b31a4e1d0467b9114837b14fc044808b0486017c0c38273044a12042a0803f1b523014820904502f900fe34086570946404c01f41878112022c166827900be0a245af80890486150429f82370c8206f41258186837b0214015813d23de1a1a0c3c2430619022e044824305ed0226605924b0ae2375a02fc57101120b1429f82770cd209c411b8d610a2a0a647c3828704f23c443318553041a352c02f822f037a0b1c7ce808b0a023794209408b8cc6022c0c3863905410b1e29f82770a8203ec3e18f1d0afa08766f58106837b087488840898a7e09c428a829904ee3e1c143866310d63c441638237011214547c380050a8214fc0de8e5d110a0bcc60a8d75112618247dc41bd8a7e19a425986630a8214546c182a10c720f944ee865b037a445202fcefd0b4e017a044c515053214fc13b82711f0e0b1c2b28541046e0bcc0448b7110be375c368408985ae0bac04442c78532408c162c53f0aca3cd214cc53f051f0cec5c7427d8bba176400e807f0d2e15cc2ba8147212619043b68376837b0ee46bf81bc84df37a479940e381c6066204acdb9012909ae0fd831a84d3021476e8bb681cf0324073402782da0bb40f7833102960a6416283470cda19bc013826883d319b433a85d282fb303c3be8d84827700543134099803a01fc25640158132167400a85730bed02660be801503d2005a032c5491da10056373817d0ab60074032872d002a09bc335809905aa00741fa8001016a1c64466922a813309ac2ad801d00ca1cb400a800f1c7e09bc27682dd01322db45558a971fda0b1c1f5813b0cb231a2135c55b003a01943968015001e09bc33580812392318c05a83d9119a3e447ae822d04d60e0c821920a84d7489438c826b1bfd09be10191a9003a318c21f426b8cb61fba125c46b2336041a0f0cd21003a45ca0efc33b1bb5071e27d81b6812b0fdc6b3405583c63a4a029d215051d00ee0e3843c800b092c00280ad0129001601d824b015a01fc7ad80830302014c139827707960b44019858f1b6e0012029c273081a0bec60a403b863e091c812824b063e091c29f80ad00fe00ec2cf869918d500ee02a824b063e091c01d853f1eb602b47c88f5d1e663d9402981df07d210345b483111829014e7998f6519121a748d48e4d081a014c1f4807f0f823bbc13e84f52012181202ac24b063e091c01d853f1eb602b471382010e06445c39a8f3b1eba1f042c0826f1c761a748d48f2f1912479419181bf0556199c0f083cc807700ec12580ad040201548d4403b84d602b47b5803a863f3d6c032831e849702b45b3824b18290c7e6cb83550e05071e1d4841a807f29ac84a807f061a1f7401f8dbb038e04f2186d19b08d61f72185c69b17250c0e0ff81e3060504ee0ff80c11dd6020481690df038a04ec3e74303819e03440e381c4837706ec73f42fb99ca0c42122c57315560912179c32518190b9e00e807f0c3a1482168c7c11dde201c54a42c7803a1cd47c8854324561cb417d907685630074483897b025a289a156c53f0ca90a4e26c8854835f0cdc0d741e183c2307a136ca4712b22924526862f0d161262111c16d08d9010e0f680a9008507c645d89fe837b2e142058ce3074233720d0c1a100a206840de83d7044506f60de89cf099a272a0decf2f034324f40d084d9139d068625982ad127a13540d0894313c226fc14988d3137e06f444380a903e20ac44f588891cb638bc0ea87110daa09b2158c5a303ed0a4e19889ae84db123c0cc41bd8c721fac0fb85a50b3e0e2c3f6826d010240b4852882c8343068449e84d5138a24f425984c3139201fc31c81f707160a4c0de84250c1a205a156c4cf127906f62e68eda83771d1471a400d9ba2003414041af8d1617a477f41a387ea41f427b414384660d6209cc4d920ca0cd475b40d98f623ee2061cb13056102ee06080bb007206f47968412817706ec0e881bd034606bc01f900d02863a8c05d80c101860bdc5d382ad058e079a061c1bb035e06f40a18ea303a2068c06c8da7018503660a18139017702ec2b98c15201a132a05dcc15007e06ec0d781bd02863a8c80681d103460bdc05d87ab03ce036432d413982720932163c0bb0f55050e01f8f4b0286477c806891085831b9c01c85e4857311345a542b1962a2d345a842ad80fe3d5214fc271037609ca14bc3b706c50a4e27391bb08c2119400091eb0a110a2e0188b2683af0bc40eb426986560cba069c3eb01a509763218e428497) (q (ReplayFast.packedGroup 6 0x415a00fd04304e60b0c85a801f20a501b6096897e808f02e41bf403383fe437c06081e303890046008801505ba003c1fa80010006005c05a918905ee0a8430880470cb2307416586c500da1da45d4899100660ef2036cd5522560a4460c403f801e1da401f8990808f0044001801705ee003c1fa80d51bfe056457c8799070a003c0088003002e007416e8996807f003c5d483eb10da007446283bd0066136419a81a715bd00ce00783eb003a165c4198ade80230004313400f808e00fc019840300060fac00e800f121627f45578a81157203340fa8011138201b468f82310ac2158c38687110e123f9404d86cb0e6e364c5598e391c121b2410a814d0426086c0478f77168a08d40b3818b016100461f58033008e00fc00789fd08062abc2d7890b150207d400e8ab900060384119809b0c261e7c6438b7700e22cda007c047001e0224799400f81a200446a2800f23d638fc0008047007e080c001801d1bda3e44127822d164a32da008c011008e00cc5cb401181a2011c01984031f7e3ae40088d450532136c24d8ba1013903460238c0b0066100c001876f01a2410c34e803f008e434c50d80010c46093c24540898c222972023c0470006005a023c03f0406100c04480ff03ca36a417b8c591dca011c18a81c281ff47dc044c203235200fc0018089087e07946d4861d093a1e9c6d0801b023e390416d85a6813b080c00e8acd013a041a044c43f01121b3400a803f0066100c1f5801d0ac2365c0008397143601b2044c20305ba100c00e8089020e2ac4566809d921e2af454281f518e20e4c3888acf0e6e34ac8728ac88113080c01980030112033c07f4089802a00fc019840307d6007421f85611b2e00041cd806d1736110467d406d803a242c4e089fd15022ae42d6927080cf2fc4558403f8066080c00190368067019c019801d00da194405c80bf007e42647f8403f80060074019806d0ca2100c1018067002a079430f8da90c3a02e405f8089033e000406085070dbe365c252803f04e20a8c5af8dc102f900fe18b809d0c8e3eec01f877e811319446cb81c32446476454e81570c2e2194187808880db00740368ab9018202940878cff0746295426d8c18821f007403689170182262c087812f159901b6033818901821964109801505ba100c036890b11fa243445f913f071a0e4c38489191b2633fc7048e73021e243c46e819106e61f8a036c1890cb2084c0338403028a26044b882310e12364c704806d1299051653a8067028a33fc0018015032a2a04547859706262d0a0cac14519fe07ac20183eb032e2abc5628335032906ce2cb81a6832f1a44033814519fe07ac16e80a507d600742d590350d9a065c17f8bea828b062432c821300ce0b74201810f025e041c55e8a85019a05120c4c06705ba00cc20183eb003a2734465818906de014467f893d021e2714097c12f176506264dc88cb138607d473040678066100c1f580670b2603040c484b5003a27344dc893d138616ac175916a8313019c0198203003a318c8d4406780660bac01980c100ce158453a8bb7096a4182033c033036606246498cc100ce347a0c4c1b3080600040e581890066079434e8d0f1bad0626201800307d600740708c951916321c29d83ab0312242c5578a810b7e2ae20e5cc89244506ce34e8033080600747808097169e0e6c8f28d971bae324a0c8c4031e022c120c4cb37190e40fc64a40338006005c0194089813a09c2019c003049e06cc35985530806079400191a72152030407982030066022413881cb0a2a06440c482d4839702fc05c8f8704f2072410f857d05f6041a044c5530182080c1a082671a56186c32b8d990b220224741403381e6080c0d986b30aa6100c0f28003017e02e472a86b5030a366412e90a9006506ce001824883231a7422741898ab218c20bbc02b0fad03f613c86e081f30fc475940f5856e064430389608167235c19988c8815f16dc0fe4003815a03e4001807b0c4d024e4bc812d144901ee00a8272800713b4107808100f203e407a80fd015a038431382f50d522f7419180b302ee0fd41e5800300f60e740508c1316c202bc60e407b81663b1c040809309da083c03c807b01f203d407e8189036611920c4c0f9010202b431386a901ea03f417a8bdd064602cc0bb807b0e5a144c27683eb0966072c2b3877d0a2206245b041cb8166162c07c8081015a189c35480f501fa0bd45ee832302ee48943be8a3082ef3b1c07e840323521b3427491e90efa024c00e8788816703e404080ad0c4e1aa419180f501fa0bd45ee82dd012613b410783eb0a8a02cc0bb8c3f0d3a47dc29282ef1ade1df413f82f281670204276820f00f203e407a80fd073a028450d80b282ef0fd404080ad0c4e0bd43c380b52312024c107807900f603e407a80fd03be05dc30a907d0a4e32a438c81cb0afa119c23a89928397072c7d941df8d5213b4107837f068200a478e857d044248647dc4189983a0ecc60940b3810201ec07a80fd016610ec30c8db6816713b40568c4f0126083c04080f901ea03f4558857d0c06021c12f86a90682062460780b316c1024e07a80fd00a2020463e820f00f201ec0ef827904b600a478e809308ce0872049c0fd01ea083c040807b00f2077c12d80291e3a014407c8c7d015a3b1c6f684650d521c4c32e809283bf) (ReplayFast.packedGroup 6 0x2efa00fc02d0052000c00f83570201007e00f80238006005c30885a70c4d007e00b867f0cf6003c00186110c1e187400f8c77198d007e00b8611039a187401490d1000640b42f9802d10223e8404d82d6802f000c011809d001e005c00f84b3004600b4014801107d633145aa8455243a3884367401f802e00ac0c181631fbe007c25085fd001e00b4279802900464344001904307ea0e3c01282dd0eb6204431340258056021409e8025005a00fa00fc02b002e021421d8183004600b40148011001e038450d8839082e325c6518b791fa6326a00bc023005a00a4008800f01c2005c3c0801f006600ac042813d087624ac4ce8cb5195632fc7e98b8080670044014878112fe00b441c890b001e0fac01985d500d9007e01490d1000640b400881ff21be071418182c70325005e01d80290046000c00b90df06ae033c86a4017802e007c0018023208600b401480110d5209cc08080470a8a496439980771b521d6c605401f8052004408a401780e2000c00f80170679007e038802900464344016800f003e15740688c191322192c60e401f8052000c038807d0142024c2d3851f0076008c868801e8127024c6eb8c0a812700ec0018023208600b401482d305b2058c1138265060a03d203ec023005209ca038c03b0052008c868852f000640b4016801100e235f47dc827506823c9c84b816308d101c6011802d0052004404286a90e66466c4338bbe806700b40148011000600cc1a0807c80db26744ea85108077008c0168029001e000c63982ee804702c4066852501f603cc0498e95005a0304007803b0682099c28a80230a52190c08e87c3021e01b44ce81bd005200441f59273023e01c412e411f870e11ac8cd826c816302c4049c02d0182003c01d834104ce03cc07d80cd0a4a145401185290c8604743e1810f00da26740de80b9017e0af43d58ff1060e2e740498d011905043e0168341001e000c27988d9030a124c74a885921b1033601d8267005a03041a080f301f606f4008800f0006043c27984f711b206143f88ff1019a0e2474a410f8076099c01680c1068201b46bf80928163000c2d34093818203cc07d81bd002211ac087406d800606143f886451fe20334239403b823e03cc06080fb037a000c036803b1772024c5dc802d0052000c00e82b71672328c642815f0bc5024e4858b3902be321201dc06d018200b40148011001e00ec060802d0536000c0c28ea1242e3fc4752824904f63eb201dc03b107101b60e880c1017202fc01680290022003c00185a70f563fc403688390536061401dc4f31afe00ea036c0bf03a202e400185a70f563fc416e80f3018203ec0de802d0022003c1f58bb9016201b42598843133a11a40c2878d063101b607980c101f606f45dc80bf03a202e400185a70f563fc40b482dd001e2314052802d005200441f5801d00da0ac404984eb09fa1d3c6c78f6112fe25f42cb91e119d1024e049890480db03cc06080fb037a2ee400788c5014a00b401483eb003a41d403690b721ea1c4436a819d07c22692058c7d50161047e060802d005209c4130844a821f00a4008919b00762ac2058c0b120ea240207fc02900222e92068c47f0006054a016c02d05ba492c01682dd0d2a1f14063c00f0bb500b60148011001e000c1f5802d01a20144042812306460cec08f85a70c221a540638c050c720b8483a810f12022fcc5f2852d078a0b32063c33b0646021400783eb09662d7c83a810f018e240407f412380a20344014800f06f90346014855700520a3c091802d07d600740978971150229c454689dd102a133c068412f943a048e016812300520c8c33484b307d635da091c02d00220fac83a84b308d636ec015813c823f048c83a84b31d0d043e00783eb003a242c4bf8d770a222a641418a7281a31a3c77a402d805a003c55b406d921601b451f40cd82aa0542016c02d00a2003c90e402d819a003c02888c50052004400e802d176e29d43e384b309c228d456f8a8b13122b6489e8331164100b606680510052004400780030b4e184434a81f7051e25b4068802d180a479489280ff054a286a07fc02900221f8a016c1f70d2a195c23582a31fbe00b2068c029002219a45918bb9054a3f7c2508ae6819b00a4028800f0d2a209419d80b1010a004400e80cd17a62a7c5248acd14fe26643488136819b01443a380b109e2281c3f140b1844a152a044c2ed107501165508487121100c601883648053034400a80032152033429f8077016213b4008800f003a1acc19f86a90ada40b404d822b06823d747b18321011241e40b1820b008a0e2433d802920020aaa068c0cd00ee0f6400e853f14da45546968651000600542c983eb07b6172c4d840cd802a003c00183eb019a030412784b5097a000c00a824f05d5033606682eb09da000c07f85fb01a103fe058843b002a004400180e1088d03460668015001e026c06888cb139641845db848500562b047ee89c71abe08a2068c0150969033600182888163005431380b10ada033400a800321520cb4008800f003a0b7c1159043205a3d741fa81a301aa0abc8cd8e8d1561033600a8070816300542768593001e000c1f5801d07ea035470582af21be23141758bb704d2048c4cf81f08147170472a409d83fe003c529409b83fe003c0018a52811334ec051407180ee))) (q (q (ReplayFast.packedGroup 6 0x3bba038c09b00ed017634d86e71b5a370c6fe805c806715cc7e580708043026c00b8c15004200cc04184010dce26e444d88fd15022a0c04e806b019603b435e86b90dc6364c03e809f014200045a18b3b078a0eac58685bb167a27ec6cc8d27072a4912050c017004200cc60a809b08022a0c4dc889b11fa01ac065809d01da1af437186b91b2601f432c809f85ba026c4dc86e70426382411f89fb0ac202ba03ec0170042226c04d89b911fa01ac0418bd68067008447e80210066005c44d809d1516026c4dc806b00a22a3c3458485150e01f407686bf0ea213f424385b11dae2a1203ec017113603240a389fa8067005c01089711136026c4dc88fd00d600cc66b8a808067008447e897115161aec35f8d8f0ea239ec5478611143a02e41ad8ba9090e2a240a08a848043026c00b80a10d4a0b7404f83ed0042272c4588915131201ac05b86bf0e1e0d0c1988a348043005c04f83ed0d4a0b7404d8c150802008403e80bf00661afc3878455068500ce00b80330576359c4c040338066335a03ec021182a100400b809f07da1a9416e809b00fa02e41a187110d8202c401991c28163335c05840b98dce0c8c5c789dc80fb005c1f6809b0dce0aec4c089531ace1afc387834306462e3c5784021982a100434f8017013e0fb435288811156008416e827d111a0cc41a187091b2602e2010c401115622a443c88810d3e22d473f84d90e221c2403e86d51b2622bc308888d004222646b685d9017102f60548982813f026c050809f1396005c458891500d61a9416e805115c2211406481471401027e35282dd013e02f205fc01723862abc6168aba813f3cbc713809f12322394300890e813f3cbc0fc8e27182a100404d809f0ce21a344e78ac514722b3c03580cb0262359c35e86b90d961cc40b3848307a205241b88ad6813f3054200809b017e027c00b814f1c5628b205fc01711c238ac55e409f802e389c300809e817b389c00b88b51e5e223430088ac8173026c44186e71bfa196409f888a816f262466b8ab68163359c55740338066243403589c2815b0bc46fd40a1815a028460a40ad8c2202b416e84891b5902b600b8693013e35dc43684b9156a005c349809f1aee132443684f915623b5c3b4409f813e22d2050c6e704fa3c5204fc1f90136273c38e834b0e221b0448c801d0142305434d86e71576027c056898d0152039c6b28a02815b1a6c71e40a18136273c0fc801d07d62aec48c871d00d60d2c7158711158a1b042008cd7014226447fd898d15ba183c20f8f1909c60f4c57740a195762b847bd809f916a2aec1fd8ae0813b07cc47e409b8b8a0ad47fc407b8dce3ce203bc917006a1a7403c8077159a120c3e28ad480f301e401ac077006a2b3203cca8d122e0b7403d898b002a01dc5668a37057e2b6c03c86b715c501ee03b8acd1c4e2b8c3008a3680ef01ec6888a8d0022000c3c2891700ee026c4c5807b22f62b7c0db8a368137005c008807b03fe030455440938006104a03dc07715b63cbc4c5807b0966139c55c8ae3151a01f60f7878f03760cd41d98e7480f73cbc48b8a8d00f601e4571407b8d3a385c4598a8d23fa0fac797898b00ee2b6c55c84c3015201ec16e801507e60c8c6c387110f7101ee3138f350f8a000430582b280ef0ad403b84db00f62b8c31c8699180a46a48dd801503b6189c782823b055901ee03b8f2f122e01e4546407780ee2b7c7ff80e1013d01de4598003151a01dc571842b00f501de4598917002e01dc0bd800323ea07fc48b801700220ad456f865b155241f405e80b70c9d01ee48b8adf090a045c56a4079931601dc0fa868d0c923d0c1a48711002e22cc1498ab880ef07d434686491e860d2438886d5131601dc03d8acd00f22b7c0e38a3680f7135c844407980ee19241d183eb09b647f203bc0a507d6262c55c80a9116600440814023850a243c53082e31441003e007801180ee000c14680150022386c03e83a680230a3400a8081004601dc868807b04821aa403c8003214200446a4858f01420e047dc80d521ee36f4918865f01262c6439d8768812702843a380d901de2efa011c003002e02b403e80231e8e14547638077051a0054868808100f6000c73590a1040648846d98c6523d21164918812680fb020403b828d002a434403d80a10c0609043548003214232a41c08fb91d8e3524901842709562bf49134077815a189c18e80f7002e02b400180771ce63d1c05a85130a3639343e1802d01a501de0568015183a020412082330172005c03b8c0f0fca0edc417879080ef306c5fa8c1d181e172414b40718cb60fd460a406d8dce0c2a023c01d00fe03743f4403f80960434350403b88b22c22019c0a901f100b600d91ef070500a68bb80b4804b05b40ec40118006004400b801f0047274432d401f8006482200bc003182900460018530801f040c001c02d0022003c1f5801d0006008c2b08017014a030453a88c508ce37ac56681070762041454f8975121e2a8417e8a20802f00a400b80230c3a183c008800f003e2eb43b4401f802e184430780c68007005c33d8003003e1874253401f802e1a0c00f80bf01e603ec78e80250392183c2f98bdb018206f400880030c1e184424f8b6a804b005c2f9801f01f603cc3078bdb08761a0c33d89030c22073406081bd00220bdc6eb8bd101fe) (ReplayFast.packedGroup 6 0xe4004807b00421a7c310402180da002602e802100121b9c0308001074d0186373800900ba008450d405d8136039c593402180ba01d404d814700c209143b683eb0041018601c806106ed017603080750072026c8db805d164a1e6c6ff405d80c20172047c1e1041a2702030c0750b6a023c34d8060811f01d42da80090dce0b9c0a3911e80eb352400486e704e5017604d805c8013002401cc09b0101002601c8008808f30743268c0c801301d40038047001201d2023c69f0a16076c03a82c101361b9c1a981870bce3c4402390e3195e1bda03ac03906ee1a6c04d875500ba4a043b6406f889a05846438be3166d016e243805a80c703240b6816b001900fe26780a9007e2eba007c0dd05ee003c000806280bf1a546f5866704963e3c218817f20d2024a007c05306761a54007805f2139016e0fb8ab080a7001459186350c6e026402983f30005014e0028b23231201440428df71b6e15e4517404b83f2027201bc0bb01dd007e07580a68037165c48340058076006c00a80db0276005464486e71e6618348aa8053000a092429f80d30b06182c3d786110d3a409493d8c21217a016c1f4810d003e305200dc04b00360aac2fa80151e6600ea00dc06f0242006c02586e7011e01d401b822f04523cac7c8408f823200540098d45039a03c483c80879bd6008a03ac0f3051101be00a80f31816012c00a82491bad012e01d801524fd01265b08c1b181e3344608403f83aa09aa01dc6e7000500de15382a900363f02019c919139e01ac05c4031a3362ac2017c1b9006d002600a82c10ade00e429191870065001e004800703823cb40014009800e02ec00480150382466c2358ab100720ed2004ce0500120b040014009800e06d40d481c11e5e464a003c0cd01de002404180071c0a354412685171f5238140188bb2800f01240048083005e093406680d10076001c01f404981de05f2017c009048603bc04182331766303c593802f17e900c660d8b271be63022003c27904ce382c004824d009214d407787e504660c8c0528015181e300c60d8b270b8e304c06b8645000e086401840078af62ecc1e08c190936110c003404981de1f9413380cd00763ea42928d27181e300c2e38c12807f346c4fa403b802a3072003c0070a6d00c63f28c1d181e28243b340098062020407780d1164e2ecc0048e05181e00ec5fa8af3157e302201dcc0f164e00be02686ad08ad00260408b2701de2ecc01780311836058411c8df31ef22fd46048d9b1821001e39086b10e2e34f40b08009103601d40038049009607b41118256806303bc5d98081164e099c06680d10062196401d810b181e2afc0558c088077306c32c809102860af41648d3f181100c600a8c1d010203bc5d9826718060364068810300de021c04b8c1300763814018403b86a22c9c5fa804d176600bc2bd8209014a00ec6078db7075600fa037c081164e034406c8267180603bc5d9810317ea01340178015183a15ec10480a50216303c6db834d0062042460983ab011e00fe2cc874b12fe1c5c391803f0d423e04095806f03da05c42e383f70db104267b384a10b0e36a2018cc0f069a36dc5fa8015183a14e42bd8209182e17b401886eb0dba085c3788c130702119c4ff4031981e2c9c38f80308207158400a8c1d0af612cc16e82131c822bcc8e3823d04f2302415e86e519021c1c37a86f30e7a1ba4378825504a6304c72480871d52107424d8c1681b3020407782670646043c06c810b010e005460e8c19164e300c5d98c13180e08240178351075e25fc0c7818d0a72192c42d859b09221d9469e8723007e056c12a8f8107963ddc2d786ef0e0a040c0848300821f00548cd87e5183230745938c03181e2ecc1e0857b02c225fc3b384d106c1000e0018d10821b000c8d1410b800648a2083c003104d041600182d08207000c45b40c58006031207fc0030b7103ee00188e081f3000c22440578006015a07bc003081103d6001866481e7000c3e040ef80064442007c00f0c2d039e00191c281c3000c3dc40dd801e204206cc0032401035600787f281a7003c3f640d180063daa067c003220903360018f9c8197000c10240c78006225a060c003115902fe001889a8173000c45a40b78006220a058c00310f102be001888a8147000c44f40a18006229203fc003110d01e6001888e806b000c43f401f8006103200ec003114d005e00188a08023000c45c400f80fe000e007801d00f2007c00b865b0006004408180d50022000c8198017003a452c01a8ab70d1e029400b890b09f602dc4bf4035801e005c8a482dd05ca31c43848d930e221b5434883f9006a028c50085ad003a005c57b82e503ea029405040a3803a005c01a8af7014a003c00a80a31c1629e47408267064e0eec65140a1814229e4193816d015d028600e801715ee0b9405280b106760282058c01d002e2bdc052801705ca07d4007801505ba09c4128828103aa04e45c78ae0815f48740cc403580221b12007c01f002e007401a800f014a03040858af722961a4405780b1156e13ec05bc2ff145502c600e801f006a1a4400b80c115ee042c05283f9146a487486582ff176e05bc0b684b31ac62b6453c811b1e6d02be00b801d2296042c01a82ed1486184a050c63f05fe28d204fc7b51561020e0088f6c807b004401e407d8022)) (q (ReplayFast.packedGroup 6 0x5c30e861f002a150400e82f50032354490140198a82006200ec5410052340c184401b800e3dbc3be40199a060a9a00bcf6f001d004e2cb800c8023307470080110019002e005801300622a04009800b002e0064022400b80162ea400d8013003a005c4dc802311fa0f2c009801d03f6005c25b8091012613f43a8876b0d7e1d343a18a81137201ac69880ed03aa009c20a80251511009e00e801303f6024c00b84b7012213f43a886bf137201ac07680c9001611ec01b867313f500966e68497092a031402a4023812607ec25b809109fa1d4435f81fb0f2a359c541401b802e004c0498a81003a07ec04889b9004600940cd84cd004e018400d88231b0219d446d8daf202a0ca2013c0131502007401284cd1372005c005803b0046138c0488d31014a0282012c017151d008e00380931502024450c8025035e02a4011402583f6024469484fd00ea25f42cb8d811046252c33a8daf06463a8414d401d803a005e009800b0076014c0288025006a0cec00380c702da009c00b809300f61a3c0298323180204b4058402780f61a3c029832303ee024c01980a2804b0144009800b00760094013806d03ee00c604e848700c1009e01d802712ee07dc4ba84871179009e1ff868f00a60c8c01f8a80804b0144009800b1372024c46280530646009403a816f09762a0405486d300d60182012c05306461a3c4b881a51501008e6988908803b2a0400e807b0033002c01d805e80272a2c005c00b13721e5405f400b80ee000454080130032158405f800d00961a242cb80951506002c79789710152335c757804309b2008a005c07700322a04000800d0b2e02fc344804b012a2a0c2b08013150a134c00589710152335c757804300471aec4fd8a710e5e09641e4838723ee0a52005ca81000201dc00c800d150a134c2cb80bf0d12012c04a8a830ac2004c005835d0d3a080404080230ee61ecc2e889fb0b52037c8fb8bed0571008e05f804b000200341ae86c10e0e03a401180ec803301dc540801300160d7400080bf001a012c2cb80190b9e25c43b98f2f0d821c1c0408a8501d203b42698023814a0eb40ea8e331512137c00280c28033004c2cb8134801700640058a808033020459d401387fa02fa008c001006d003e3ae800680130ccc003c0070002026401c400781a228d2000c011002614041088011001200046db8011002600140048019001e2ac4011800100a618740038b5f08de0ba2011c019001e2edc93f80228033003c71381248013014c19180130a5647dc05a80190966003c7138009121e28bc02c8a8501f2260a004c0130022003c1f5800b001100660078ab1121647dc3cb401380a600141378e27001e0214003802506d20dac35b8517002610dc00c4025801e0284018401984de003c00380a100cd003e00284e70d32198431a86371fde37a437d80110a0e0774799800f0a1100468dd8e27010a47ec9088025003225fc5408ab1004e242c008804100a5004603c801105da0afa020cc15064612cc58e80e502ca422475a80e08033002c34c91bb1c4e0214908800500c600640668053000e322431284330c22021c6054019810a010400c824b089a11441df8b5680c746ec7138085131d016605e80c080830274042812500820302012c0051c4e020c08391bb1d8e00944c74033826610a2013c4e7013d00960058e1a803f002c02c400d9232029c00f800d14f5007e019802505ea29a40a580b900ee2a3c319870903e6007c50180c90d4e28e40688ae10d3a009c0b9898d22462b72006c0d115c20be4069807701722a3c00f8a031b6a00cc01282f514d2052c319870903e60324353808d0b5a28e46c986911096211c0e7816b00d200342bd878b1575007e019802505ea29a40a58a39151e034457080b900ee02ac4c6801f004e2b1476a8a7a806700cc4e78a8f01a22b8405c80771472018c1f580cf03ad018e51c80d115c21a7405c8077151e18cc38886d51c7a47f44c684550966073c0e98ef2804b02e403b8a8f0c661c3c3b587091b261a440f9884b108e01bc59b806902c20574012807d131a007c5628ed5140616b40648db50d4e0234031857b1e8a2aea03ec0d101562b82012c0b900ee2a3c319871101a22b8453d84a9004a034a037ca3901a22b8403784a900fa033e09680d280fb2edc0828c3080df03cc51c80d115c201bc5db8a9500fa08040bc8da680df0344570812900de04b4567898d09d208040bc8e5f1b4e033a069c0ab1319009636a816d01c60092068c4f90041031633a81e90f5a1742055c05112323cbc567848315ae183c055842d1b6d02ae01582c718fd029e54782ed14710286005886680bf165c60e40098012017a03bc00900ed00a60048028813b0024566409b8012273204cc00917d5025e00485bc8127002407a4091801213aa03dc009014101d6004897a80db002455340618012241a02ac009155901061fe85b2806f0024049400b807201040018b61077e30541d9803700aa01840058c130eee3042030c1111825015660d8041800230541df8e0516c100de01b8001182a0efc1dd8e05170100de0018b61078e3062001c62700120104001836b0e5a00dc00385150a2e031427481ab24de08046b7846501ee079c0ba867d01aa0dec02a405d83021d7201cc0051839008600480028037002400d89088013) (ReplayFast.packedGroup 5 0x2001460e8007002e303c001844d00260204145801b1c02011c0df853906be1c5c39c8b270056060c07d8fdd027a2b040458112800f000c00491e9000d00260028c1d0a12380400640078002002432c8077000a306c6c88c15000602045938c1d0a7200ac0098c0f002211341af81830e2e305c5cc86a3245e3042001c007000a004c5d98003002e017460787e51b6e2c9c0b080d106c1000e00380010efa003c00582f68003000c0028013183a000400b8c0f089a0054123828b0036380402380192089006e3b3850f0a190066000801504862fd400380050026005c6078cfd000611341af8717005630742b680770b2a38042ff8047037e081c09e802d182100560038d1901b6000c0158005020a0f7c0b182490c2240040d8801c800700040038005183a005c607853b04661d7402e8243003100061198c1b0036007c60e8533000e189c17a8001182215a43af87630d461abc0018b27009e153440d8c1708ba2eca001c24117ea28f460b81cd08ba1df2000c62705ea001c00d801f007a093407e8e370a060054162800300021df200dcc1b0466303c00280130036304402485471f463b4459380ff0fc9006e00d82f500ee306c00380051b2230540098c1d181e08cc01085c3049a1574281802304ce15e2010cb61199e1d5c032871717ea1c8c8ec872707960a74609401b800a004c119824f0036015c024401b80360082011c0bb046e00b4042401b8d3a18a200cc02f17662c9c00d8bf50e4201340b08072800300ac13b824d0002006200ac2590031000600a8273050e0e7c7838d4702020004065401d859e05dc632829e80170b24005401380ee008460e80010025006e3f28c0f1b6e0d92005c6590013006c00581f5016e0074014800b0012007601180ab016e006c00581f5003a026c0138e2d0e2200c44a3802513b500c6005801b03ea02dc01380299382026c0d083fd0365009e00e8fac804b026c0d083fd10a9008e003801b00160bb4047401d8036000401d81e1000e002c02882ed003a276402d87da803b002c176809b0d22068400e82ff011202a403f401d801635dc4a2401b803a0c8c029801a803b002c04d80b1003a234c1ff8e210342242a00ec0010037002c05980b103f2235c04d8097121606841fe81a6803327ec06889fd015e008400c801b1ce20ff40fc894d1e5e27fc00481ac803700340008a008033006403889a6803308cc0108001015e002c03b801913fa280c738894c803301dc010800b015e269c0558081003230742cb89fc8033005405688dc802f3dbc00385790036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25757 : (runProg 6 (evenMask 217) (s25757,get4 s25757 0) p25757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  intro h18 h24 h36 h44 h76 h82 h86 h88 h90 h96 h100 h102 h108 h122 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6177 u18 18) u24 24) u82 82) u88 88)
  have u95 := (R (R (R (R Z6178 u18 18) u24 24) u82 82) u88 88)
  have u47 := (R (R (R (R Z6179 u18 18) u24 24) u82 82) u88 88)
  have u111 := (R (R (R (R Z6180 u18 18) u24 24) u82 82) u88 88)
  have u58 := (R (R (R (R (R Z7214 u18 18) u24 24) u82 82) u88 88) u122 122)
  have good : Claims4 f s25757 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4418 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),(R (R Z5469 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2064,(R (R Z7186 u18 18) u82 82),Z2064,Z2064⟩,(R u58 Z2984 58)⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4758 u36 36) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u44 Z2243 44),(R (R Z7494 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3254 127)⟩,⟨⟨Z401,(R (R Z5005 u76 76) u96 96),Z401,Z401⟩,⟨(R Z1470 u31 31),Z5849,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2495,Z7799,Z2495,Z2495⟩,Z3591⟩,⟨⟨(R u79 Z658 79),(R (R Z5149 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1814 u100 100),(R (R Z6955 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2731 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,(R (R Z5535 u90 90) u96 96),Z950,Z950⟩,⟨Z2112,(R (R Z7216 u18 18) u82 82),Z2112,Z2112⟩,(R u124 (R (R Z3118 u108 108) u122 122) 124)⟩,⟨⟨(R u65 Z239 65),(R Z4854 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,(R Z5737 u96 96),Z1274,Z1274⟩,⟨Z2329,(R (R Z7519 u24 24) u88 88),Z2329,Z2329⟩,Z3317⟩,⟨⟨(R u65 Z449 65),(R (R Z5024 u76 76) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1499 u95 95),Z6741,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2532 113),Z3641⟩,⟨⟨Z697,Z5186,Z697,Z697⟩,⟨Z1925,Z7001,Z1925,Z1925⟩,(R u86 Z2792 86),(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4576 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R (R Z5556 u90 90) u102 102),Z1004,Z1004⟩,⟨(R u58 (R u44 Z2139 44) 58),(R (R Z7244 u18 18) u82 82),(R u58 (R u44 Z2139 44) 58),(R u58 (R u44 Z2139 44) 58)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u86 Z287 86),(R (R Z4912 u76 76) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1356,(R (R Z5764 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2356,(R (R Z7564 u24 24) u88 88),Z2356,Z2356⟩,Z3397⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5066,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6802 u24 24) u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u113 Z2570 113),Z3726⟩,⟨⟨Z717,(R (R (R Z5268 u36 36) u100 100) u102 102),Z717,Z717⟩,⟨Z1941,(R (R Z7046 u18 18) u82 82),Z1941,Z1941⟩,(R u127 Z2852 127),(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4654,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u86 Z1058 86),(R Z5601 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7290 u18 18) u82 82),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R Z3224 u122 122)⟩,⟨⟨Z353,(R (R Z4967 u76 76) u90 90),Z353,Z353⟩,⟨Z1396,(R (R Z5785 u36 36) u100 100),Z1396,Z1396⟩,⟨Z2380,Z7708,Z2380,Z2380⟩,Z3498⟩,⟨⟨(R u44 Z580 44),(R Z5114 u90 90),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1734 u36 36),(R (R (R (R Z6903 u18 18) u24 24) u82 82) u88 88),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2647,Z3794⟩,⟨⟨(R u79 Z747 79),Z5294,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2024 u111 111),Z7130,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z2902,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4434 u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5477 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R (R (R Z7202 u18 18) u24 24) u82 82) u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u1 Z200 1),Z4781,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R (R (R Z5712 u36 36) u96 96) u100 100),Z1168,Z1168⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R Z7503 u24 24) u88 88),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z405 u88 88),(R (R Z5011 u76 76) u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1480,(R (R Z6714 u18 18) u82 82),Z1480,Z1480⟩,(R Z2504 u111 111),Z3614⟩,⟨⟨Z671,(R (R Z5153 u36 36) u100 100),Z671,Z671⟩,⟨Z1873,Z6979,Z1873,Z1873⟩,(R u113 Z2739 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4538 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z964,(R (R Z5541 u90 90) u96 96),Z964,Z964⟩,⟨Z2119,(R (R Z7220 u18 18) u82 82),Z2119,Z2119⟩,(R u124 (R Z3122 u108 108) 124)⟩,⟨⟨Z262,(R (R (R Z4859 u36 36) u100 100) u102 102),Z262,Z262⟩,⟨(R Z1283 u90 90),(R Z5746 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2340,(R (R Z7525 u24 24) u88 88),Z2340,Z2340⟩,Z3326⟩,⟨⟨Z459,(R Z5029 u76 76),Z459,Z459⟩,⟨Z1504,(R (R Z6751 u18 18) u82 82),Z1504,Z1504⟩,(R u113 Z2536 113),Z3661⟩,⟨⟨Z705,Z5215,Z705,Z705⟩,⟨Z1929,Z7014,Z1929,Z1929⟩,Z2806,Z4030⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4586 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5568 u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u44 Z2147 44),(R (R Z7250 u18 18) u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3177⟩,⟨⟨(R u15 Z308 15),(R (R Z4923 u76 76) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R (R Z5769 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2360,Z7646,Z2360,Z2360⟩,Z3420⟩,⟨⟨Z512,(R Z5088 u90 90),Z512,Z512⟩,⟨(R (R Z1630 u24 24) u31 31),Z6835,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R u49 Z2598 49),Z3739⟩,⟨⟨Z721,(R (R Z5272 u36 36) u100 100),Z721,Z721⟩,⟨Z1948,(R (R Z7084 u24 24) u88 88),Z1948,Z1948⟩,Z2871,(R Z4134 u90 90)⟩⟩,⟨⟨⟨Z152,Z4690,Z152,Z152⟩,⟨(R u86 Z1111 86),(R (R Z5616 u36 36) u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2187 u122 122),(R (R Z7316 u24 24) u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z3228 u122 122)⟩,⟨⟨(R Z376 u24 24),(R (R Z4972 u76 76) u90 90),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1402,(R Z5797 u102 102),Z1402,Z1402⟩,⟨Z2387,Z7728,Z2387,Z2387⟩,Z3521⟩,⟨⟨Z618,(R (R Z5128 u36 36) u100 100),Z618,Z618⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z6907 u18 18) u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R Z2671 u36 36) u60 60),Z3814⟩,⟨⟨Z758,Z5303,Z758,Z758⟩,⟨(R Z2029 u111 111),Z7146,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z2910 u88 88),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4458,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5517 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2081 u100 100),(R (R (R (R Z7206 u18 18) u24 24) u82 82) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 (R u124 Z3051 124) 127)⟩,⟨⟨(R u65 Z221 65),(R Z4819 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5717 u96 96) u102 102),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2303,(R (R Z7508 u24 24) u88 88),Z2303,Z2303⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1490,Z6720,Z1490,Z1490⟩,(R u49 Z2524 49),Z3618⟩,⟨⟨Z688,(R Z5160 u102 102),Z688,Z688⟩,⟨Z1912,Z6985,Z1912,Z1912⟩,Z2750,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R (R (R Z5545 u36 36) u90 90) u100 100),Z969,Z969⟩,⟨Z2130,(R (R Z7227 u18 18) u82 82),Z2130,Z2130⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z271 u22 22),(R (R Z4864 u36 36) u100 100),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u58 Z1292 58),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R Z2347 u111 111),(R (R Z7537 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3359⟩,⟨⟨Z475,(R Z5039 u76 76),Z475,Z475⟩,⟨Z1512,(R (R Z6757 u18 18) u82 82),Z1512,Z1512⟩,Z2541,Z3680⟩,⟨⟨Z709,(R (R Z5237 u36 36) u100 100),Z709,Z709⟩,⟨Z1933,(R (R Z7038 u18 18) u82 82),Z1933,Z1933⟩,(R u127 Z2834 127),(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4602 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z5574 u90 90),Z1023,Z1023⟩,⟨(R u58 (R u44 Z2152 44) 58),(R (R Z7262 u18 18) u82 82),(R u58 (R u44 Z2152 44) 58),(R u58 (R u44 Z2152 44) 58)⟩,Z3201⟩,⟨⟨(R u79 Z331 79),(R Z4931 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1382,(R (R Z5774 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2364,Z7665,Z2364,Z2364⟩,Z3452⟩,⟨⟨(R u79 Z550 79),(R (R Z5104 u90 90) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6879,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2623 113),Z3761⟩,⟨⟨(R u15 Z728 15),(R Z5277 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2002 u47 47),(R (R Z7091 u24 24) u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R Z2883 u24 24),(R (R Z4150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4718,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R (R Z5653 u36 36) u96 96) u100 100),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 Z2193 44),Z7346,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u63 Z3234 63)⟩,⟨⟨Z380,(R (R (R Z4981 u36 36) u76 76) u100 100),Z380,Z380⟩,⟨Z1411,(R Z5807 u102 102),Z1411,Z1411⟩,⟨(R Z2396 u102 102),Z7744,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3553⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1765,(R (R Z6915 u18 18) u82 82),Z1765,Z1765⟩,(R u124 Z2688 124),Z3830⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2034,Z7159,Z2034,Z2034⟩,(R u49 Z2932 49),(R (R Z4332 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4482,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z937,(R Z5528 u90 90),Z937,Z937⟩,⟨Z2105,(R (R (R (R Z7211 u18 18) u24 24) u82 82) u88 88),Z2105,Z2105⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z4839 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R (R Z5722 u96 96) u102 102),Z1236,Z1236⟩,⟨(R Z2319 u47 47),(R (R Z7513 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1494 u95 95),Z6729,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u113 Z2528 113),Z3633⟩,⟨⟨Z692,Z5174,Z692,Z692⟩,⟨(R Z1919 u102 102),Z6994,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2776 u22 22),Z4002⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4568 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R (R (R Z5550 u36 36) u90 90) u100 100),Z980,Z980⟩,⟨Z2135,(R (R Z7235 u18 18) u82 82),Z2135,Z2135⟩,(R u127 Z3153 127)⟩,⟨⟨(R u86 Z276 86),(R Z4871 u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u58 Z1304 58),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2351,(R (R Z7548 u24 24) u88 88),Z2351,Z2351⟩,Z3392⟩,⟨⟨Z492,(R Z5055 u76 76),Z492,Z492⟩,⟨(R u86 Z1534 86),(R (R Z6795 u24 24) u88 88),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u58 (R u49 Z2546 49) 58),Z3697⟩,⟨⟨Z713,(R (R (R Z5258 u36 36) u96 96) u100 100),Z713,Z713⟩,⟨Z1937,(R (R Z7042 u18 18) u82 82),Z1937,Z1937⟩,(R u127 Z2846 127),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4634,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1051 86),(R Z5583 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2167,(R (R Z7270 u18 18) u82 82),Z2167,Z2167⟩,Z3217⟩,⟨⟨(R u79 Z341 79),(R (R Z4952 u76 76) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1392 u95 95),(R (R Z5779 u36 36) u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2368,Z7690,Z2368,Z2368⟩,Z3460⟩,⟨⟨(R u79 Z557 79),(R Z5108 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6893,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2634 113),Z3765⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5281 u102 102),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z2009,Z7112,Z2009,Z2009⟩,Z2891,Z4168⟩⟩,⟨⟨⟨Z173,(R (R (R Z4741 u36 36) u76 76) u100 100),Z173,Z173⟩,⟨Z1129,(R (R Z5668 u36 36) u100 100),Z1129,Z1129⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7404 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨Z392,(R Z4999 u76 76),Z392,Z392⟩,⟨Z1447,Z5839,Z1447,Z1447⟩,⟨Z2454,Z7755,Z2454,Z2454⟩,Z3575⟩,⟨⟨(R u79 Z647 79),(R Z5144 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,(R (R Z6948 u24 24) u88 88),Z1808,Z1808⟩,(R u49 Z2706 49),Z3847⟩,⟨⟨(R u15 Z766 15),(R Z5434 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2044,(R (R Z7177 u18 18) u82 82),Z2044,Z2044⟩,(R u113 Z2956 113),(R (R Z4386 u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4422,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),(R (R Z5472 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2065,(R (R (R (R Z7188 u18 18) u24 24) u82 82) u88 88),Z2065,Z2065⟩,(R (R u58 Z2986 58) u60 60)⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4774 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z5709 u36 36) u96 96) u100 100),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u44 Z2246 44),(R (R Z7497 u24 24) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5006 u76 76) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1471 u31 31),Z5851,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2501 u108 108) u111 111),Z7801,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3593⟩,⟨⟨(R u79 Z659 79),(R (R Z5150 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u100 100),(R (R Z6957 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2732 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4518 u96 96) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z951,(R (R Z5537 u90 90) u96 96),Z951,Z951⟩,⟨Z2113,(R (R Z7217 u18 18) u82 82),Z2113,Z2113⟩,(R u124 (R Z3119 u122 122) 124)⟩,⟨⟨Z244,(R Z4855 u96 96),Z244,Z244⟩,⟨Z1277,(R Z5739 u96 96),Z1277,Z1277⟩,⟨Z2330,(R (R Z7520 u24 24) u88 88),Z2330,Z2330⟩,Z3318⟩,⟨⟨(R u65 Z450 65),(R (R Z5025 u76 76) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,Z6744,Z1500,Z1500⟩,(R u113 Z2533 113),Z3642⟩,⟨⟨Z702,Z5187,Z702,Z702⟩,⟨Z1926,Z7009,Z1926,Z1926⟩,(R u86 Z2794 86),Z4018⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4578 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R (R Z5558 u90 90) u102 102),Z1005,Z1005⟩,⟨(R u44 Z2140 44),(R (R Z7245 u18 18) u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u86 Z290 86),(R Z4914 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1362 u31 31),(R (R Z5765 u36 36) u100 100),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2357,Z7581,Z2357,Z2357⟩,Z3399⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5068,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1627 u24 24) u31 31),(R (R Z6804 u24 24) u88 88),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,(R u113 Z2573 113),Z3733⟩,⟨⟨Z718,(R (R Z5269 u36 36) u100 100),Z718,Z718⟩,⟨Z1942,(R (R Z7049 u18 18) u82 82),Z1942,Z1942⟩,Z2855,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4658,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1059 86),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2184 u108 108),(R (R Z7309 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3225 u122 122)⟩,⟨⟨Z354,(R (R (R Z4968 u76 76) u90 90) u96 96),Z354,Z354⟩,⟨Z1397,(R (R Z5787 u36 36) u100 100),Z1397,Z1397⟩,⟨Z2381,Z7710,Z2381,Z2381⟩,Z3510⟩,⟨⟨(R u44 Z581 44),(R (R Z5117 u36 36) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1735 u36 36),(R (R Z6904 u18 18) u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2660,Z3799⟩,⟨⟨(R u79 Z748 79),Z5295,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2025 u111 111),Z7131,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z2907 u88 88),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4438,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R (R Z7203 u18 18) u24 24) u82 82) u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u127 (R u124 Z3045 124) 127)⟩,⟨⟨(R u1 Z201 1),(R (R Z4803 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,(R (R (R Z5713 u36 36) u96 96) u100 100),Z1171,Z1171⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z7504 u24 24) u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,(R u63 Z3267 63)⟩,⟨⟨Z406,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z406,Z406⟩,⟨Z1481,Z6715,Z1481,Z1481⟩,(R (R Z2505 u108 108) u111 111),Z3615⟩,⟨⟨Z676,(R (R Z5154 u36 36) u100 100),Z676,Z676⟩,⟨Z1894,Z6980,Z1894,Z1894⟩,(R u113 Z2743 113),Z3879⟩⟩,⟨⟨⟨Z35,(R Z4542 u96 96),Z35,Z35⟩,⟨Z965,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z965,Z965⟩,⟨Z2122,(R (R Z7221 u18 18) u82 82),Z2122,Z2122⟩,(R u124 (R (R Z3123 u108 108) u122 122) 124)⟩,⟨⟨(R Z268 u22 22),(R (R Z4860 u36 36) u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1285 u90 90),(R Z5747 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2343 u111 111),(R (R Z7527 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3351⟩,⟨⟨Z465,(R Z5032 u76 76),Z465,Z465⟩,⟨Z1506,(R (R Z6752 u18 18) u82 82),Z1506,Z1506⟩,(R u113 Z2537 113),Z3663⟩,⟨⟨Z706,(R (R (R Z5225 u36 36) u90 90) u100 100),Z706,Z706⟩,⟨Z1930,Z7018,Z1930,Z1930⟩,(R u63 Z2814 63),Z4034⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4587 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5569 u90 90),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u58 (R u44 Z2148 44) 58),(R (R Z7253 u18 18) u82 82),(R u58 (R u44 Z2148 44) 58),(R u58 (R u44 Z2148 44) 58)⟩,(R u58 Z3194 58)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1375,(R (R Z5770 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2361,Z7648,Z2361,Z2361⟩,Z3434⟩,⟨⟨(R u15 Z518 15),(R Z5091 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1631 u24 24) u31 31),Z6842,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R u49 Z2610 49),Z3756⟩,⟨⟨Z722,(R (R Z5273 u36 36) u100 100),Z722,Z722⟩,⟨Z1977,(R (R Z7085 u24 24) u88 88),Z1977,Z1977⟩,Z2880,Z4138⟩⟩,⟨⟨⟨Z158,Z4694,Z158,Z158⟩,⟨(R u86 Z1112 86),(R Z5618 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2188 u108 108) u122 122),Z7332,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R Z3229 u122 122)⟩,⟨⟨(R Z377 u24 24),(R (R Z4975 u76 76) u90 90),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1405,(R Z5798 u102 102),Z1405,Z1405⟩,⟨Z2390,Z7733,Z2390,Z2390⟩,Z3524⟩,⟨⟨(R u15 Z619 15),(R Z5129 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6909 u18 18) u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u124 Z2678 124),Z3823⟩,⟨⟨(R u15 Z759 15),Z5307,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2030,Z7148,Z2030,Z2030⟩,(R Z2911 u88 88),Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4466,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R (R Z5522 u36 36) u90 90) u100 100),Z917,Z917⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R (R (R Z7207 u18 18) u24 24) u82 82) u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z225 65),(R Z4822 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5718 u96 96) u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2304,(R (R Z7509 u24 24) u88 88),Z2304,Z2304⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,Z6721,Z1491,Z1491⟩,(R u113 Z2525 113),Z3619⟩,⟨⟨Z689,(R Z5161 u102 102),Z689,Z689⟩,⟨Z1913,Z6988,Z1913,Z1913⟩,Z2753,Z3978⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4560 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,(R (R (R Z5546 u36 36) u90 90) u100 100),Z970,Z970⟩,⟨Z2131,(R (R Z7228 u18 18) u82 82),Z2131,Z2131⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z272 u22 22),(R (R Z4865 u36 36) u100 100),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u58 Z1295 58),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2348,(R (R Z7539 u24 24) u88 88),Z2348,Z2348⟩,Z3372⟩,⟨⟨Z478,(R Z5041 u76 76),Z478,Z478⟩,⟨Z1513,(R (R Z6760 u18 18) u82 82),Z1513,Z1513⟩,(R u49 Z2542 49),Z3682⟩,⟨⟨Z710,(R Z5238 u102 102),Z710,Z710⟩,⟨Z1934,(R (R (R (R Z7039 u18 18) u24 24) u82 82) u88 88),Z1934,Z1934⟩,(R u127 Z2837 127),(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4606 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1045 u22 22),(R Z5577 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u58 Z2153 58),(R (R Z7265 u18 18) u82 82),(R u58 Z2153 58),(R u58 Z2153 58)⟩,Z3211⟩,⟨⟨(R u79 Z334 79),(R Z4933 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1388 u95 95),(R (R Z5775 u36 36) u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2365,Z7671,Z2365,Z2365⟩,Z3455⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6884 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2624 113),Z3762⟩,⟨⟨(R u15 Z731 15),(R Z5278 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2004,(R (R Z7093 u24 24) u88 88),Z2004,Z2004⟩,(R Z2884 u24 24),(R (R Z4152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4726,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5654 u96 96) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2229,Z7349,Z2229,Z2229⟩,(R u63 Z3237 63)⟩,⟨⟨Z383,(R (R Z4982 u76 76) u102 102),Z383,Z383⟩,⟨(R Z1418 u60 60),(R Z5810 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2398 u102 102),Z7746,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3557⟩,⟨⟨(R u15 Z634 15),(R (R Z5139 u96 96) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),Z6920,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u124 Z2691 124),Z3831⟩,⟨⟨(R u15 Z763 15),(R (R Z5422 u90 90) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2038,Z7168,Z2038,Z2038⟩,(R u113 Z2952 113),(R Z4374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R Z5531 u90 90),Z941,Z941⟩,⟨Z2107,(R (R (R (R Z7212 u18 18) u24 24) u82 82) u88 88),Z2107,Z2107⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1259,(R (R Z5724 u96 96) u102 102),Z1259,Z1259⟩,⟨Z2326,(R (R Z7514 u24 24) u88 88),Z2326,Z2326⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z5021 u76 76) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1495 u95 95),(R (R Z6731 u18 18) u82 82),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u113 Z2529 113),Z3635⟩,⟨⟨Z694,Z5175,Z694,Z694⟩,⟨(R Z1920 u102 102),Z6995,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2778 u22 22),(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4570 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z990,(R (R Z5552 u90 90) u102 102),Z990,Z990⟩,⟨Z2136,(R (R Z7238 u18 18) u82 82),Z2136,Z2136⟩,(R u127 Z3154 127)⟩,⟨⟨(R u86 Z281 86),(R Z4906 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u58 Z1307 58),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2352,(R (R Z7550 u24 24) u88 88),Z2352,Z2352⟩,Z3393⟩,⟨⟨Z503,(R Z5059 u90 90),Z503,Z503⟩,⟨(R u86 Z1535 86),(R (R Z6796 u24 24) u88 88),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u49 Z2547 49),Z3699⟩,⟨⟨Z714,(R (R Z5259 u96 96) u102 102),Z714,Z714⟩,⟨Z1938,(R (R Z7043 u18 18) u82 82),Z1938,Z1938⟩,(R u127 Z2847 127),(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4638,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1052 86),(R Z5585 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2169,(R (R Z7275 u18 18) u82 82),Z2169,Z2169⟩,Z3218⟩,⟨⟨(R u79 Z343 79),(R (R Z4955 u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1393 u95 95),(R (R Z5780 u36 36) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2375,Z7693,Z2375,Z2375⟩,Z3462⟩,⟨⟨(R Z562 u76 76),(R Z5110 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6894,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2635 113),Z3767⟩,⟨⟨(R u79 Z742 79),(R Z5284 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2010,Z7114,Z2010,Z2010⟩,Z2896,Z4170⟩⟩,⟨⟨⟨Z179,(R (R Z4742 u76 76) u102 102),Z179,Z179⟩,⟨Z1141,(R (R Z5671 u36 36) u100 100),Z1141,Z1141⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7407 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨Z394,(R Z5001 u76 76),Z394,Z394⟩,⟨Z1452,Z5840,Z1452,Z1452⟩,⟨(R u44 Z2465 44),Z7757,(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3578⟩,⟨⟨(R u79 Z648 79),(R Z5145 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,(R (R Z6949 u24 24) u88 88),Z1809,Z1809⟩,(R u49 Z2707 49),Z3848⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5454 u36 36) u96 96) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2045,(R (R Z7181 u18 18) u82 82),Z2045,Z2045⟩,(R u113 Z2958 113),(R Z4402 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4426 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5474 u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2066,(R (R Z7189 u18 18) u82 82),Z2066,Z2066⟩,(R (R u58 Z2989 58) u60 60)⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4777,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1155 u31 31),(R (R (R Z5710 u36 36) u96 96) u100 100),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u44 Z2249 44),(R (R Z7501 u24 24) u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z5008 u76 76) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1478,Z5857,Z1478,Z1478⟩,⟨(R (R Z2502 u108 108) u111 111),Z7806,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3595⟩,⟨⟨(R u79 Z660 79),(R (R Z5151 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,Z6972,Z1817,Z1817⟩,(R u113 Z2733 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4522 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R (R Z5538 u90 90) u96 96),Z960,Z960⟩,⟨Z2115,(R (R Z7218 u18 18) u82 82),Z2115,Z2115⟩,(R u124 (R (R Z3120 u108 108) u122 122) 124)⟩,⟨⟨Z247,(R Z4856 u96 96),Z247,Z247⟩,⟨Z1280,(R Z5740 u96 96),Z1280,Z1280⟩,⟨Z2331,(R (R Z7523 u24 24) u88 88),Z2331,Z2331⟩,Z3320⟩,⟨⟨(R u65 Z452 65),(R (R Z5026 u76 76) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1501,(R (R Z6748 u18 18) u82 82),Z1501,Z1501⟩,(R u113 Z2534 113),Z3644⟩,⟨⟨Z703,Z5189,Z703,Z703⟩,⟨Z1927,Z7010,Z1927,Z1927⟩,(R u86 Z2797 86),Z4022⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4580 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1006,(R Z5559 u90 90),Z1006,Z1006⟩,⟨(R u58 Z2144 58),(R (R Z7246 u18 18) u82 82),(R u58 Z2144 58),(R u58 Z2144 58)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z295 u102 102),(R Z4917 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1364 u31 31),(R (R Z5767 u36 36) u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2358,Z7644,Z2358,Z2358⟩,Z3412⟩,⟨⟨(R Z510 u90 90),Z5069,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1628 u24 24) u31 31),Z6819,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,(R (R Z2593 u82 82) u122 122),Z3735⟩,⟨⟨Z719,(R (R Z5270 u36 36) u100 100),Z719,Z719⟩,⟨Z1943,(R (R Z7050 u18 18) u82 82),Z1943,Z1943⟩,Z2859,(R Z4118 u76 76)⟩⟩,⟨⟨⟨Z139,Z4680,Z139,Z139⟩,⟨Z1075,(R (R Z5610 u36 36) u100 100),Z1075,Z1075⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z7311 u24 24) u88 88),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,(R Z3226 u122 122)⟩,⟨⟨Z366,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z366,Z366⟩,⟨Z1399,(R Z5789 u102 102),Z1399,Z1399⟩,⟨Z2384,Z7714,Z2384,Z2384⟩,Z3514⟩,⟨⟨(R u44 Z585 44),Z5124,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1736 u36 36),(R (R Z6905 u18 18) u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R Z2668 u36 36) u60 60),Z3810⟩,⟨⟨(R u79 Z751 79),Z5297,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2027 u111 111),Z7133,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z2908 u88 88),(R Z4210 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4450,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5512 u90 90) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R (R Z7204 u18 18) u24 24) u82 82) u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u127 (R u124 Z3049 124) 127)⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z5714 u36 36) u96 96) u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R Z7505 u24 24) u88 88),(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1482,(R (R Z6717 u24 24) u88 88),Z1482,Z1482⟩,(R u49 Z2515 49),Z3616⟩,⟨⟨Z678,(R (R Z5156 u36 36) u100 100),Z678,Z678⟩,⟨Z1896,Z6982,Z1896,Z1896⟩,(R u113 Z2744 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4550 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z966,(R (R (R Z5543 u36 36) u90 90) u100 100),Z966,Z966⟩,⟨Z2125,(R (R Z7223 u18 18) u82 82),Z2125,Z2125⟩,Z3124⟩,⟨⟨Z269,(R (R Z4861 u36 36) u100 100),Z269,Z269⟩,⟨(R Z1286 u90 90),(R Z5751 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2344 u111 111),(R (R Z7529 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3352⟩,⟨⟨Z471,(R Z5033 u76 76),Z471,Z471⟩,⟨Z1507,(R (R Z6753 u18 18) u82 82),Z1507,Z1507⟩,(R u113 Z2538 113),Z3668⟩,⟨⟨Z707,(R Z5228 u90 90),Z707,Z707⟩,⟨Z1931,Z7020,Z1931,Z1931⟩,(R u63 Z2815 63),Z4038⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4588 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5571 u90 90),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u58 (R u44 Z2150 44) 58),(R (R Z7254 u18 18) u82 82),(R u58 (R u44 Z2150 44) 58),(R u58 (R u44 Z2150 44) 58)⟩,(R u58 Z3195 58)⟩,⟨⟨(R u15 Z320 15),(R (R Z4928 u76 76) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1376,(R (R Z5771 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2362,Z7650,Z2362,Z2362⟩,Z3437⟩,⟨⟨(R u15 Z519 15),(R (R Z5092 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6844,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2621 113),Z3758⟩,⟨⟨Z723,(R (R Z5274 u36 36) u100 100),Z723,Z723⟩,⟨Z1978,(R (R Z7087 u24 24) u88 88),Z1978,Z1978⟩,(R Z2881 u24 24),Z4142⟩⟩,⟨⟨⟨Z162,Z4698,Z162,Z162⟩,⟨(R u86 Z1122 86),(R Z5621 u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2189,Z7333,Z2189,Z2189⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z378 u24 24),(R (R Z4976 u76 76) u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1406,(R Z5799 u102 102),Z1406,Z1406⟩,⟨Z2393,Z7741,Z2393,Z2393⟩,Z3536⟩,⟨⟨(R u15 Z621 15),Z5134,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6910 u18 18) u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u124 Z2682 124),Z3826⟩,⟨⟨(R u15 Z760 15),Z5309,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2032,Z7150,Z2032,Z2032⟩,(R u58 (R u49 Z2920 49) 58),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4470 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R (R Z5523 u90 90) u102 102),Z922,Z922⟩,⟨Z2083,(R (R (R (R Z7208 u18 18) u24 24) u82 82) u88 88),Z2083,Z2083⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z226 65),(R Z4823 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1181 u95 95),(R (R Z5720 u96 96) u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2317 u47 47),(R (R Z7510 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,Z6727,Z1492,Z1492⟩,(R u113 Z2526 113),Z3620⟩,⟨⟨Z690,(R Z5164 u102 102),Z690,Z690⟩,⟨Z1917,Z6990,Z1917,Z1917⟩,Z2755,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4562 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z978,(R (R (R Z5547 u36 36) u90 90) u100 100),Z978,Z978⟩,⟨Z2133,(R (R Z7231 u18 18) u82 82),Z2133,Z2133⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z273 u22 22),(R (R Z4867 u36 36) u100 100),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u58 Z1298 58),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2349,(R (R Z7542 u24 24) u88 88),Z2349,Z2349⟩,Z3378⟩,⟨⟨Z481,(R Z5044 u76 76),Z481,Z481⟩,⟨Z1516,(R (R Z6761 u18 18) u82 82),Z1516,Z1516⟩,(R u58 (R u49 Z2543 49) 58),Z3684⟩,⟨⟨Z711,Z5240,Z711,Z711⟩,⟨Z1935,(R (R Z7040 u18 18) u82 82),Z1935,Z1935⟩,(R u127 Z2840 127),(R (R (R Z4082 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4610 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1046 u22 22),(R Z5580 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u58 Z2155 58),(R (R Z7268 u18 18) u82 82),(R u58 Z2155 58),(R u58 Z2155 58)⟩,Z3212⟩,⟨⟨(R u79 Z335 79),(R Z4934 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1389 u95 95),(R (R Z5776 u36 36) u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2366,Z7683,Z2366,Z2366⟩,Z3456⟩,⟨⟨(R u79 Z555 79),(R (R Z5106 u90 90) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6887 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2632 113),Z3763⟩,⟨⟨(R u15 Z732 15),(R Z5279 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2006,Z7108,Z2006,Z2006⟩,(R Z2885 u24 24),Z4158⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4733 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5659 u96 96),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2230,Z7351,Z2230,Z2230⟩,(R u63 Z3238 63)⟩,⟨⟨Z386,(R Z4984 u76 76),Z386,Z386⟩,⟨(R u124 Z1429 124),Z5822,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2399 u102 102),Z7750,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3560⟩,⟨⟨(R u79 Z645 79),(R Z5141 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u36 36),Z6929,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2696 u100 100),Z3832⟩,⟨⟨(R u15 Z764 15),(R Z5424 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2039,(R (R (R (R Z7174 u18 18) u24 24) u82 82) u88 88),Z2039,Z2039⟩,(R u113 Z2953 113),(R (R Z4378 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4502,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),Z948,Z948⟩,⟨Z2108,(R (R (R (R Z7213 u18 18) u24 24) u82 82) u88 88),Z2108,Z2108⟩,(R u124 Z3106 124)⟩,⟨⟨(R u65 Z237 65),(R (R Z4850 u96 96) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1260,(R Z5732 u96 96),Z1260,Z1260⟩,⟨Z2327,(R (R Z7515 u24 24) u88 88),Z2327,Z2327⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5022 u76 76) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1496 u95 95),(R (R Z6734 u24 24) u88 88),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2530 113),Z3637⟩,⟨⟨Z695,Z5177,Z695,Z695⟩,⟨(R Z1922 u102 102),Z6997,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u86 Z2783 86),(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4572 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5554 u90 90) u102 102),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u44 Z2137 44),(R (R Z7240 u18 18) u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3162 127)⟩,⟨⟨Z284,(R (R Z4910 u76 76) u96 96),Z284,Z284⟩,⟨Z1341,(R (R Z5761 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2353,(R (R Z7561 u24 24) u88 88),Z2353,Z2353⟩,Z3394⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5063 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1536,(R (R Z6798 u24 24) u88 88),Z1536,Z1536⟩,(R u58 (R u49 Z2549 49) 58),Z3704⟩,⟨⟨Z715,(R Z5261 u96 96),Z715,Z715⟩,⟨Z1939,(R (R Z7044 u18 18) u82 82),Z1939,Z1939⟩,(R u127 Z2849 127),(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4646,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1053 86),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2171,(R (R Z7280 u18 18) u82 82),Z2171,Z2171⟩,Z3219⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,(R (R Z5782 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2377,Z7695,Z2377,Z2377⟩,Z3464⟩,⟨⟨(R u44 Z574 44),(R Z5111 u90 90),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1712,Z6897,Z1712,Z1712⟩,(R u113 Z2636 113),Z3773⟩,⟨⟨(R u79 Z743 79),Z5288,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2013,Z7118,Z2013,Z2013⟩,Z2897,Z4174⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4747 u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1142,(R Z5673 u102 102),Z1142,Z1142⟩,⟨(R (R Z2238 u108 108) u111 111),Z7437,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨Z397,(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),Z397,Z397⟩,⟨Z1464,Z5843,Z1464,Z1464⟩,⟨(R Z2478 u47 47),Z7764,(R Z2478 u47 47),(R Z2478 u47 47)⟩,Z3586⟩,⟨⟨(R u79 Z656 79),(R Z5147 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1812 u100 100),(R (R Z6951 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u49 Z2719 49),Z3854⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2046,(R (R Z7184 u18 18) u82 82),Z2046,Z2046⟩,(R Z2961 u122 122),(R Z4406 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4430 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5475 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2076,(R (R Z7194 u18 18) u82 82),Z2076,Z2076⟩,Z3018⟩,⟨⟨Z194,Z4780,Z194,Z194⟩,⟨Z1167,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1167,Z1167⟩,⟨(R u44 Z2255 44),(R (R Z7502 u24 24) u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3264⟩,⟨⟨(R Z404 u88 88),(R (R Z5009 u76 76) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1479,Z6713,Z1479,Z1479⟩,⟨(R (R Z2503 u108 108) u111 111),Z7813,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3613⟩,⟨⟨Z669,(R (R Z5152 u36 36) u100 100),Z669,Z669⟩,⟨Z1871,Z6978,Z1871,Z1871⟩,(R u113 Z2738 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4534 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R (R Z5539 u90 90) u96 96),Z961,Z961⟩,⟨Z2116,(R (R Z7219 u18 18) u82 82),Z2116,Z2116⟩,(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩,⟨⟨Z249,(R Z4858 u96 96),Z249,Z249⟩,⟨(R Z1282 u90 90),(R Z5744 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,(R (R Z7524 u24 24) u88 88),Z2339,Z2339⟩,Z3325⟩,⟨⟨Z455,(R (R Z5028 u76 76) u102 102),Z455,Z455⟩,⟨Z1503,(R (R (R (R Z6750 u18 18) u24 24) u82 82) u88 88),Z1503,Z1503⟩,(R u113 Z2535 113),Z3647⟩,⟨⟨Z704,(R (R Z5212 u36 36) u100 100),Z704,Z704⟩,⟨Z1928,Z7012,Z1928,Z1928⟩,(R Z2800 u102 102),Z4026⟩⟩,⟨⟨⟨Z88,(R (R Z4585 u36 36) u100 100),Z88,Z88⟩,⟨Z1016,(R Z5567 u90 90),Z1016,Z1016⟩,⟨(R u58 Z2146 58),(R (R Z7249 u18 18) u82 82),(R u58 Z2146 58),(R u58 Z2146 58)⟩,Z3175⟩,⟨⟨Z300,(R Z4918 u76 76),Z300,Z300⟩,⟨(R Z1366 u31 31),(R (R Z5768 u36 36) u100 100),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2359,Z7645,Z2359,Z2359⟩,Z3418⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5072,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1629 u31 31),Z6822,(R Z1629 u31 31),(R Z1629 u31 31)⟩,(R u49 Z2597 49),Z3738⟩,⟨⟨Z720,(R (R Z5271 u36 36) u100 100),Z720,Z720⟩,⟨Z1944,(R (R Z7083 u24 24) u88 88),Z1944,Z1944⟩,Z2865,Z4122⟩⟩,⟨⟨⟨Z141,Z4682,Z141,Z141⟩,⟨(R u86 Z1110 86),(R (R Z5613 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7313 u24 24) u88 88),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3227⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4970 u76 76) u90 90) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1400,(R Z5793 u102 102),Z1400,Z1400⟩,⟨Z2386,Z7716,Z2386,Z2386⟩,Z3517⟩,⟨⟨Z586,(R Z5127 u96 96),Z586,Z586⟩,⟨Z1737,(R (R Z6906 u18 18) u82 82),Z1737,Z1737⟩,(R Z2670 u36 36),Z3813⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5299,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z2028 u111 111),Z7135,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z2909 u88 88),(R (R Z4214 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4454,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5514 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2080 u102 102),(R (R (R (R Z7205 u18 18) u24 24) u82 82) u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u127 (R u124 Z3050 124) 127)⟩,⟨⟨(R u1 Z213 1),(R (R Z4817 u90 90) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z5716 u36 36) u96 96) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2300,(R (R Z7506 u24 24) u88 88),Z2300,Z2300⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1483,Z6719,Z1483,Z1483⟩,(R u49 Z2518 49),Z3617⟩,⟨⟨Z684,(R Z5158 u102 102),Z684,Z684⟩,⟨Z1911,Z6984,Z1911,Z1911⟩,(R u113 Z2745 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4554 u36 36) u100 100) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z967,(R (R (R Z5544 u36 36) u90 90) u100 100),Z967,Z967⟩,⟨Z2128,(R (R Z7224 u18 18) u82 82),Z2128,Z2128⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z270 u22 22),(R (R Z4863 u36 36) u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1287,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1287,Z1287⟩,⟨(R Z2345 u111 111),(R (R Z7535 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3357⟩,⟨⟨Z472,(R Z5038 u76 76),Z472,Z472⟩,⟨Z1510,(R (R Z6754 u18 18) u82 82),Z1510,Z1510⟩,(R u113 Z2540 113),Z3672⟩,⟨⟨Z708,(R Z5231 u90 90),Z708,Z708⟩,⟨Z1932,Z7032,Z1932,Z1932⟩,(R u63 Z2826 63),Z4046⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4598 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5573 u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u44 Z2151 44),(R (R Z7255 u18 18) u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u58 Z3196 58)⟩,⟨⟨(R u79 Z328 79),(R Z4930 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,(R (R Z5773 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2363,Z7660,Z2363,Z2363⟩,Z3451⟩,⟨⟨(R u15 Z531 15),(R Z5103 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6846,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2622 113),Z3759⟩,⟨⟨(R u15 Z726 15),(R (R Z5276 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2001 u47 47),(R (R Z7088 u24 24) u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z2882 u24 24),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4710,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5622 u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2191 44),Z7345,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z379 u24 24),(R (R Z4978 u76 76) u90 90),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1408,(R Z5801 u102 102),Z1408,Z1408⟩,⟨(R Z2395 u102 102),Z7742,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3542⟩,⟨⟨(R u15 Z622 15),Z5137,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1763 u102 102),(R (R Z6914 u18 18) u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u124 Z2684 124),Z3829⟩,⟨⟨(R u15 Z761 15),(R (R Z5420 u90 90) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2033,Z7156,Z2033,Z2033⟩,(R u58 (R u49 Z2921 49) 58),(R (R Z4330 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4478 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R Z5525 u90 90),Z924,Z924⟩,⟨Z2084,(R (R (R (R Z7209 u18 18) u24 24) u82 82) u88 88),Z2084,Z2084⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z227 65),(R Z4838 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z5721 u96 96) u102 102),Z1235,Z1235⟩,⟨(R Z2318 u47 47),(R (R Z7512 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1493,Z6728,Z1493,Z1493⟩,(R u113 Z2527 113),Z3632⟩,⟨⟨Z691,Z5173,Z691,Z691⟩,⟨(R Z1918 u102 102),Z6993,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2767,Z3998⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4564 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R (R (R Z5548 u36 36) u90 90) u100 100),Z979,Z979⟩,⟨Z2134,(R (R Z7234 u18 18) u82 82),Z2134,Z2134⟩,(R u127 Z3152 127)⟩,⟨⟨Z275,(R Z4868 u102 102),Z275,Z275⟩,⟨(R u58 Z1301 58),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2350,(R (R Z7544 u24 24) u88 88),Z2350,Z2350⟩,Z3380⟩,⟨⟨Z483,(R Z5051 u76 76),Z483,Z483⟩,⟨Z1519,(R (R Z6794 u24 24) u88 88),Z1519,Z1519⟩,(R u49 Z2544 49),Z3686⟩,⟨⟨Z712,Z5251,Z712,Z712⟩,⟨Z1936,(R (R Z7041 u18 18) u82 82),Z1936,Z1936⟩,(R u127 Z2841 127),(R (R (R Z4083 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4630,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1048 u22 22),(R Z5581 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u58 Z2156 58),(R (R Z7269 u18 18) u82 82),(R u58 Z2156 58),(R u58 Z2156 58)⟩,Z3213⟩,⟨⟨(R u79 Z340 79),(R Z4936 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1390 u95 95),(R (R Z5778 u36 36) u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2367,Z7689,Z2367,Z2367⟩,Z3458⟩,⟨⟨(R u79 Z556 79),(R Z5107 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6891,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2633 113),Z3764⟩,⟨⟨(R u15 Z735 15),(R Z5280 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2007,Z7111,Z2007,Z2007⟩,Z2886,Z4162⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4740 u76 76) u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R (R Z5663 u36 36) u100 100) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2235,(R (R Z7400 u24 24) u88 88),Z2235,Z2235⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z390,(R (R Z4991 u76 76) u96 96),Z390,Z390⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5825,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2400 u102 102),Z7752,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3572⟩,⟨⟨(R u79 Z646 79),(R Z5143 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1789 u36 36),(R (R Z6947 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2700,Z3842⟩,⟨⟨(R u15 Z765 15),(R Z5427 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2040,(R (R Z7176 u18 18) u82 82),Z2040,Z2040⟩,(R u113 Z2955 113),(R (R (R Z4382 u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4510,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,(R (R (R Z5533 u90 90) u96 96) u102 102),Z949,Z949⟩,⟨Z2110,(R (R Z7215 u18 18) u82 82),Z2110,Z2110⟩,(R u124 Z3115 124)⟩,⟨⟨(R u65 Z238 65),(R Z4852 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,(R Z5734 u96 96),Z1273,Z1273⟩,⟨Z2328,(R (R Z7518 u24 24) u88 88),Z2328,Z2328⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5023 u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1497 u95 95),Z6737,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2531 113),Z3639⟩,⟨⟨Z696,Z5183,Z696,Z696⟩,⟨Z1923,Z6999,Z1923,Z1923⟩,(R u86 Z2788 86),(R (R Z4012 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4574 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z995 u24 24),(R (R Z5555 u90 90) u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u44 Z2138 44),(R (R Z7241 u18 18) u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1355,(R (R Z5762 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2355,(R (R Z7562 u24 24) u88 88),Z2355,Z2355⟩,Z3395⟩,⟨⟨(R Z507 u76 76),(R Z5064 u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u86 Z1546 86),(R (R Z6799 u24 24) u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R u113 Z2568 113),Z3725⟩,⟨⟨Z716,(R Z5264 u96 96),Z716,Z716⟩,⟨Z1940,(R (R Z7045 u18 18) u82 82),Z1940,Z1940⟩,(R u127 Z2850 127),(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4652,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),(R (R Z5599 u96 96) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2180,(R (R Z7287 u18 18) u82 82),Z2180,Z2180⟩,Z3223⟩,⟨⟨(R u79 Z346 79),(R (R Z4957 u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1395,(R (R Z5783 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2378,Z7705,Z2378,Z2378⟩,Z3465⟩,⟨⟨Z579,(R Z5112 u90 90),Z579,Z579⟩,⟨(R Z1733 u36 36),Z6899,(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2645,Z3793⟩,⟨⟨(R u79 Z744 79),Z5292,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,Z7129,Z2015,Z2015⟩,Z2899,Z4178⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4757 u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5689,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7490 u24 24) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5003 u76 76) u96 96) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1465,Z5847,Z1465,Z1465⟩,⟨Z2494,Z7774,Z2494,Z2494⟩,Z3589⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1813 u100 100),(R (R Z6952 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2727 113),Z3861⟩,⟨⟨(R u79 Z786 79),(R (R Z5466 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2050,(R (R Z7185 u18 18) u82 82),Z2050,Z2050⟩,(R u58 Z2972 58),(R Z4410 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25757 ok25757)
