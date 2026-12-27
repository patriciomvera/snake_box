import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s33320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 7748461254658811691028) (lf 57349)) (node (lf 12282355879) (lf 900825489059872796) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478159274122) (lf 1135043460572610680) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 1004418179181199434) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476885643) (lf 1080953530431176720) (lf 7748515306650433257508) (lf 11476885643)) (node (lf 32439284424723) (lf 136352864600108) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215151174) (lf 122608700391436) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255135803) (lf 765702099425329160) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 1116998271643877440) (lf 8117396152626348228658) (lf 1237015)) (node (lf 16711688377) (lf 113255335444532) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 909817291058266148) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018081) (lf 115455700910088) (lf 17249018081) (lf 17249018081))) (node (node (lf 990895282853224602) (lf 1008906381753237520) (lf 8117540285406610391122) (lf 990895282853224602)) (node (lf 11806492703664705568800) (lf 9298239982621621616704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 1004423675128807474) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 101162049536012) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335431) (lf 3178861) (lf 8707754996888236507156) (lf 1335431)) (node (lf 58827026554891) (lf 981870486714220572) (lf 58827026554891) (lf 58827026554891)) (node (lf 131405532717255) (lf 105014769303560) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389599317) (lf 115461539561554) (lf 8389599317) (lf 8389599317))) (node (node (lf 3154239495) (lf 100060054863916) (lf 8707854084876131860516) (lf 3154239495)) (node (lf 4094074931) (lf 1135043453861691436) (lf 4094074931) (lf 4094074931)) (node (lf 189124053770326) (lf 6980100108) (lf 189124053770326) (lf 189124053770326)) (node (lf 139105067180253) (lf 1062940778772611080) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14564139159) (lf 119857706909780) (lf 8117414170323392626744) (lf 14564139159)) (node (lf 9224227824150620029098) (lf 136354475212852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909216) (lf 860280998456541222) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3350935) (lf 81370839941132) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 927820693713305616) (lf 1269911) (lf 1269911)) (node (lf 1459221260487139394) (lf 1135026966287581274) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15906726091) (lf 1062972119954849848) (lf 15906726091) (lf 15906726091)) (node (lf 3473729) (lf 1062958370958917644) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 8707610890496253411364) (lf 4630814725)) (node (lf 33538124849165) (lf 123156979630124) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834460741651) (lf 118760074313736) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130803) (lf 122610311299164) (lf 16712130803) (lf 16712130803))) (node (node (lf 2214731785) (lf 123156980588590) (lf 8707709970787567370278) (lf 2214731785)) (node (lf 31339772796967) (lf 963865983540953134) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 1004411578487455764) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007727) (lf 972875381952888840) (lf 1007727) (lf 1007727))) (node (node (lf 6107389979) (lf 136354475565176) (lf 1062950674377801784) (lf 6107389979)) (node (lf 35738221977629) (lf 1135007169977679926) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 990896932522786854) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 801731996492808204) (lf 3326229) (lf 3326229))) (node (node (lf 15100813469) (lf 9150566924451595370512) (lf 15100813469) (lf 15100813469)) (node (lf 113812943986823) (lf 9298122896727891165262) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104396091627) (lf 891820491177246788) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162443) (lf 6936714443421567451156) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 10939293740) (lf 8117369123332002562084) (lf 13355901063)) (node (lf 96218744414351) (lf 1116992771199516716) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369429) (lf 90166329114636) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121032793) (lf 120952453169160) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 8707709972986590625834) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 102260219002932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1004393987374891044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 945859281344233480) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569877) (lf 864770297587662864) (lf 8117540273311982485564) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 123158725656640) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 827429) (lf 972882534281707562) (lf 827429) (lf 827429)) (node (lf 3162407) (lf 972870983906312204) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 783712102706954268) (lf 1351717) (lf 1351717)) (node (lf 14497161414) (lf 136354475212884) (lf 14497161414) (lf 14497161414)) (node (lf 16175194343) (lf 1062957277017636932) (lf 16175194343) (lf 16175194343)) (node (lf 3277139) (lf 6789167512429386874900) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 8707691946493453205524) (lf 548869)) (node (lf 15503646887) (lf 9150449837458353291292) (lf 15503646887) (lf 15503646887)) (node (lf 15906611397) (lf 122608834625599) (lf 15906611397) (lf 15906611397)) (node (lf 8255332435) (lf 990902975072010314) (lf 8255332435) (lf 8255332435))) (node (node (lf 24740957888523) (lf 89620667072540) (lf 8707745998485074772004) (lf 24740957888523)) (node (lf 92487031319405306755432466) (lf 131948912214060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 122608834625548) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980598971) (lf 882795691481792520) (lf 16980598971) (lf 16980598971))) (node (node (lf 10256777044238822162438) (lf 15034024131) (lf 7969840214434912895026) (lf 10256777044238822162438)) (node (lf 94902964506261946789871642) (lf 119852807913524) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 972882533879054372) (lf 778331) (lf 778331)) (node (lf 17248821441) (lf 129749620686856) (lf 17248821441) (lf 17248821441))) (node (node (lf 270351) (lf 900825488254566416) (lf 270351) (lf 270351)) (node (lf 17248559293) (lf 1117005970708299854) (lf 17248559293) (lf 17248559293)) (node (lf 1621357445551800420) (lf 1062972119552196658) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178809) (lf 909830483788398604) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3309933) (lf 8117540251321749930004) (lf 1335443)) (node (lf 129205167022219) (lf 1134992876326518812) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998051014) (lf 105015977410568) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8120868917) (lf 1062972121699680338) (lf 8120868917) (lf 8120868917))) (node (node (lf 11745239183) (lf 113260637044780) (lf 765703203097755686) (lf 11745239183)) (node (lf 33538930286629) (lf 123156979679278) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272279) (lf 129757338238988) (lf 15101272279) (lf 15101272279)) (node (lf 141304224653501) (lf 891806189405683720) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14564139169) (lf 131952334995540) (lf 7969876246530466807864) (lf 14564139169)) (node (lf 1548349) (lf 1135043453861691444) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 860290894061338662) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 801730896981164044) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 8855364976076177129488) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 1117024662405972080) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 891816086688284732) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 115455700910092) (lf 3178821) (lf 3178821)))) (node (node (node (lf 107763146588293) (lf 3219847) (lf 7231889378995314442276) (lf 107763146588293)) (node (lf 11068316684945203691532) (lf 105557411659820) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 102158438002440724053245970) (lf 120952655151112) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880279) (lf 129749620686943) (lf 16577880279) (lf 16577880279))) (node (node (lf 1543675923) (lf 105564055535668) (lf 6789203553321033809962) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 1135002771931168814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 1004418175557320724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 846777889042399240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698127515) (lf 1135039058432458864) (lf 882808888037507132) (lf 14698127515)) (node (lf 68723839311901) (lf 9298276005921082507318) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 1062954526560845862) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 891803990382395404) (lf 3490077) (lf 3490077))) (node (node (lf 12953329809) (lf 1135030261064368144) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 1080987069696573518) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 909834883244310596) (lf 16175177957) (lf 16175177957)) (node (lf 3293515) (lf 7969732111551181389844) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188959098322862084) (lf 89619861700624) (lf 7231952429390097743908) (lf 1188959098322862084)) (node (lf 1581231) (lf 1135009369000722476) (lf 1581231) (lf 1581231)) (node (lf 5704933445) (lf 122606686879756) (lf 5704933445) (lf 5704933445)) (node (lf 113643749955258445145505848) (lf 747678904554258440) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7748434236364146507923) (lf 864793393975787578) (lf 8117459198623085019178) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 109964048203828) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 860285396368900132) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 1062952873400696840) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280076) (lf 1134986279256424464) (lf 8707854098070271393852) (lf 85837127663781805736280076)) (node (lf 516155) (lf 927847081992372288) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 105014769811498) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 828760191729549324) (lf 3162411) (lf 3162411))) (node (node (lf 10773348927599370608674) (lf 864776894657495068) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 50033081278475) (lf 1135043453861691476) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 1004413780866187334) (lf 16040943791) (lf 16040943791)) (node (lf 3490135) (lf 765693307493105684) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3309923) (lf 7969840197942238478356) (lf 155659)) (node (lf 12416508069) (lf 981894680399265820) (lf 12416508069) (lf 12416508069)) (node (lf 15839494346) (lf 105013292728328) (lf 15839494346) (lf 15839494346)) (node (lf 16846315731) (lf 122609103339594) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652990688889487364) (lf 89620667334684) (lf 8707773020082839044132) (lf 9887652990688889487364)) (node (lf 1089973376620322978) (lf 1117010363385823276) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571270) (lf 115455096930316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250171) (lf 972867685371379720) (lf 16846250171) (lf 16846250171))) (node (node (lf 1761431) (lf 113260637093966) (lf 8707746006181656166450) (lf 1761431)) (node (lf 94905178124557991190806554) (lf 138546787287092) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827035) (lf 990882084351082532) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 801722100888010764) (lf 3195139) (lf 3195139))) (node (node (lf 188431) (lf 9150449830861283524624) (lf 188431) (lf 188431)) (node (lf 581699) (lf 15034024020) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1004410481391730744) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 103361072824332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1062930883168501780) (lf 1409359877)) (node (lf 1053944578863022218) (lf 1117015863360159772) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583948817) (lf 108864469516296) (lf 7583948817) (lf 7583948817)) (node (lf 13724936103172049240116) (lf 118760074444888) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 11745222791) (lf 15033720876) (lf 7231925408891845099558) (lf 11745222791)) (node (lf 3825639461) (lf 7084369475098456277038) (lf 3825639461) (lf 3825639461)) (node (lf 136904298930377) (lf 1004393986301149204) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153060609606910140) (lf 93465468026888) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 118759605141654) (lf 138549404860500) (lf 8707755016679445807160) (lf 118759605141654)) (node (lf 68723839311931) (lf 1008911881861595190) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 1004410480183771174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 891802890870751244) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 1080943082922999824) (lf 1826959) (lf 1826959)) (node (lf 1026930679425286276) (lf 981897974504915022) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 972882535489667132) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 1062968266563715084) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 8117333094534983532580) (lf 4764803079)) (node (lf 1433647) (lf 15032811564) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 14966128648) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 93461307031560) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570224147) (lf 15033720884) (lf 7969822195638356869162) (lf 5570224147)) (node (lf 101717107957911) (lf 837769590141796404) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 990873288258060308) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105567) (lf 945857082320945160) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 702640710196887568) (lf 8707755018878469062716) (lf 14698111115)) (node (lf 68723570745373) (lf 123158725607482) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 1004406082405629994) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 91266444738572) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 837755296490553372) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 123159664312404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 1004418178778546244) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 6272640663966070390804) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 864780748316999696) (lf 8707691955289546227748) (lf 1138699)) (node (lf 1581201) (lf 1116998268757737516) (lf 1581201) (lf 1581201)) (node (lf 6241853525) (lf 105015306240012) (lf 6241853525) (lf 6241853525)) (node (lf 1153058410315055288) (lf 846758097832804360) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10182836931262867980292) (lf 1116994973108994106) (lf 8707836073776157229098) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 1135012667535654964) (lf 12953526455) (lf 12953526455)) (node (lf 1567320846287716380) (lf 1004406082002976804) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658034801) (lf 909835981346619400) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230805) (lf 864770297587728400) (lf 945863680867319876) (lf 121506572230805)) (node (lf 1564859) (lf 1080969471202066496) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 860288695843356722) (lf 7986815079) (lf 7986815079)) (node (lf 3457325) (lf 990889780730806284) (lf 3457325) (lf 3457325))) (node (node (lf 125355399856260) (lf 123155771719708) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328519691862294538) (lf 1080987070233444438) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 990900776048754758) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227993) (lf 7231925398996240449556) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 7748515297854340235284) (lf 1204357)) (node (lf 1400875) (lf 1135017067730141212) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 90166329114632) (lf 5302214727) (lf 5302214727)) (node (lf 8389599347) (lf 972892974609006674) (lf 8389599347) (lf 8389599347))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 8707809048879858073636) (lf 1171471)) (node (lf 31339638579237) (lf 136354475212844) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 122610042732556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389501021) (lf 828753594659684360) (lf 8389501021) (lf 8389501021))) (node (node (lf 14429642887) (lf 123159128334414) (lf 1062947375842918450) (lf 14429642887)) (node (lf 103916399583387) (lf 123159932780596) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564942040) (lf 122606553202724) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3285391) (lf 891794094777597964) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 123158725263376) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 981902379933450326) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 945857083193573432) (lf 8255266891) (lf 8255266891)) (node (lf 3350935) (lf 990899676335603724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3195253) (lf 7231871364596804927524) (lf 2483134469)) (node (lf 59926403964965) (lf 95661001654316) (lf 59926403964965) (lf 59926403964965)) (node (lf 184725470298128) (lf 111057050353672) (lf 184725470298128) (lf 184725470298128)) (node (lf 8121147495) (lf 1062968266563772504) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 136352529055788) (lf 8707691956389057855526) (lf 1187857)) (node (lf 4094074901) (lf 123158725509166) (lf 4094074901) (lf 4094074901)) (node (lf 1117015867454570696) (lf 1004403881905946644) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153060608667254972) (lf 882803388063301640) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 3959660571) (lf 1135026963804553306) (lf 8117540271112959230008) (lf 3959660571)) (node (lf 33539064438813) (lf 1117002670965456950) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876163) (lf 945860936248999974) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 990882084149297164) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 8855401004873196158992) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 1135020364117213262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429734148749317144620) (lf 105015977771068) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227975) (lf 6125057704176870785044) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 6936777502612443775012) (lf 4765048839)) (node (lf 11745452175) (lf 837769590141796396) (lf 11745452175) (lf 11745452175)) (node (lf 1089988771729391762) (lf 105013292728332) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147449) (lf 107756703023112) (lf 8121147449) (lf 8121147449))) (node (node (lf 10403094675) (lf 138549404860468) (lf 7453331375972059414570) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 123157516566580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 122605479460884) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 1062950674377408520) (lf 2056415) (lf 2056415))) (node (node (lf 15944730714125) (lf 8043483056850111528976) (lf 7969939299124273365052) (lf 15944730714125)) (node (lf 139101174472861) (lf 1135030263882940474) (lf 139101174472861) (lf 139101174472861)) (node (lf 893029) (lf 891817740988891178) (lf 893029) (lf 893029)) (node (lf 3227941) (lf 846770192460890124) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 123155771654172) (lf 1351843) (lf 1351843)) (node (lf 118760746303684) (lf 1080983764853276756) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584210991) (lf 1004423676336767044) (lf 7584210991) (lf 7584210991)) (node (lf 3342673) (lf 7231871355800711905300) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2885902347) (lf 981874338628845584) (lf 7969840206738331500580) (lf 2885902347)) (node (lf 1466419) (lf 117661166649388) (lf 1466419) (lf 1466419)) (node (lf 6241820693) (lf 105015977410572) (lf 6241820693) (lf 6241820693)) (node (lf 8389615675) (lf 945837291111350280) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981059645553156100) (lf 105564055699520) (lf 6936804531906789441586) (lf 10182981059645553156100)) (node (lf 16711622839) (lf 15034023988) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 891817740586237988) (lf 14832853149) (lf 14832853149)) (node (lf 17249050865) (lf 945866977925742600) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719730837) (lf 1116971880478572560) (lf 1062957271447568452) (lf 121508719730837)) (node (lf 11806208975238779568160) (lf 1008926176184057920) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 1004411580500721714) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 882806686598234124) (lf 3440943) (lf 3440943))) (node (node (lf 56628003266567) (lf 7084387479601361141788) (lf 56628003266567) (lf 56628003266567)) (node (lf 13893197963) (lf 1117015867520909402) (lf 13893197963) (lf 13893197963)) (node (lf 7584194665) (lf 1062958376529264710) (lf 7584194665) (lf 7584194665)) (node (lf 3391835) (lf 8707664924895688933396) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3277149) (lf 7969822183543728963604) (lf 90117)) (node (lf 11745419399) (lf 864776895999770652) (lf 11745419399) (lf 11745419399)) (node (lf 14832722117) (lf 9298276037806919712880) (lf 14832722117) (lf 14832722117)) (node (lf 1990771) (lf 972888583004946506) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 1116982327450206224) (lf 7969876235535350530084) (lf 13624369291)) (node (lf 63225878470707) (lf 138551887888428) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215151126) (lf 108856349286412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 801730896981164040) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 1135012670153392192) (lf 828760194950823986) (lf 5838659603)) (node (lf 2039993) (lf 123159127375924) (lf 2039993) (lf 2039993)) (node (lf 16980353181) (lf 1004413778584485924) (lf 16980353181) (lf 16980353181)) (node (lf 17249018049) (lf 118754235842568) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282651873428) (lf 9150404794865009737744) (lf 8707836095766389784658) (lf 990895282651873428)) (node (lf 12953559225) (lf 9298276011418640646208) (lf 12953559225) (lf 12953559225)) (node (lf 1108016365720617126) (lf 105015306682418) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424565) (lf 1062950674377408524) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204363) (lf 3195245) (lf 7969939277134040809492) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 123155771981852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 122606955347976) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599285) (lf 115455701016658) (lf 8389599285) (lf 8389599285))) (node (node (lf 5301985295) (lf 102265520603180) (lf 1062939679261524004) (lf 5301985295)) (node (lf 29140480991253) (lf 864786790262145070) (lf 29140480991253) (lf 29140480991253)) (node (lf 189124053770324) (lf 14966128652) (lf 189124053770324) (lf 189124053770324)) (node (lf 139105067180221) (lf 801734195516096520) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12416458901) (lf 15033720916) (lf 846777891995222072) (lf 12416458901)) (node (lf 9224227824150620029082) (lf 138553498501172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 860285396503117862) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 1062930883167813644) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 7896134284241535614992) (lf 1269903) (lf 1269903)) (node (lf 1459212463387459588) (lf 131956429357168) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906726059) (lf 882810542942093372) (lf 15906726059) (lf 15906726059)) (node (lf 3506497) (lf 111057654333452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 6567806592340562624548) (lf 11074183301)) (node (lf 59927477723173) (lf 1116988373152940076) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618214931) (lf 118753631862792) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 1062970465587028060) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 1135002774548742190) (lf 7748515307749944885286) (lf 10035172900632860393480)) (node (lf 31339772796951) (lf 123156979941422) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626072694859) (lf 909808494965243924) (lf 67626072694859) (lf 67626072694859)) (node (lf 974959) (lf 990889780730806280) (lf 974959) (lf 974959))) (node (node (lf 10537361555) (lf 136354475827320) (lf 7748515319844572790844) (lf 10537361555)) (node (lf 68723839311925) (lf 1008923976489680950) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 1004423674323501094) (lf 1990891) (lf 1990891)) (node (lf 3227927) (lf 828753594659684364) (lf 3227927) (lf 3227927))) (node (node (lf 1319057) (lf 9298140877041540218896) (lf 1319057) (lf 1319057)) (node (lf 127008023060679) (lf 1008926177123582030) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177963) (lf 891820484734795844) (lf 16175177963) (lf 16175177963)) (node (lf 3195211) (lf 7231862348601457147924) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 119857706909763) (lf 801730900605157412) (lf 13356032135)) (node (lf 131403384971431) (lf 864793387331960876) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 122606552645644) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121032761) (lf 6979420168) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013756563) (lf 123157517459510) (lf 7748515309948968140842) (lf 12013756563)) (node (lf 1515577) (lf 123157785034804) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 860280998322323492) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 972880879511109640) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569869) (lf 109960826814480) (lf 972880880585080892) (lf 51131384569869)) (node (lf 138551150198940) (lf 1080973874617516096) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 972870984376451114) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 990885382684229644) (lf 3211559) (lf 3211559))) (node (node (lf 29140078338053) (lf 1008901984511967260) (lf 29140078338053) (lf 29140078338053)) (node (lf 14497161412) (lf 138553498501204) (lf 14497161412) (lf 14497161412)) (node (lf 16175194319) (lf 1062957271447494724) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 6936741465019331723284) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 90119) (lf 3514795) (lf 7231970434992514236436) (lf 90119)) (node (lf 127005875298439) (lf 9298023790048298139676) (lf 127005875298439) (lf 127005875298439)) (node (lf 129757137682628) (lf 12817891336) (lf 129757137682628) (lf 129757137682628)) (node (lf 7718199347) (lf 1004423676739420234) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559941) (lf 837759151358033948) (lf 891802893152731172) (lf 15944059559941)) (node (lf 102816619585683) (lf 136347495596076) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 111063492804620) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315739) (lf 891802890870751240) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237139) (lf 131954818441328) (lf 8117414167024857743410) (lf 1237139)) (node (lf 94905178124558541550665770) (lf 15033073716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 972867685841567780) (lf 778327) (lf 778327)) (node (lf 9482761497348356702400) (lf 738671705165299724) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 778273) (lf 864770298930003984) (lf 778273) (lf 778273)) (node (lf 17248559289) (lf 1135020369217814606) (lf 17248559289) (lf 17248559289)) (node (lf 1621361843598311524) (lf 1004406083345154104) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309881) (lf 945859281344233484) (lf 3309881) (lf 3309881)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 8707836061681529323540) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 1008923974744850460) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 999912930287337614) (lf 107764957872136) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389435445) (lf 990910678095855704) (lf 8389435445) (lf 8389435445))) (node (node (lf 13892722831) (lf 10939433004) (lf 8707628905994274553894) (lf 13892722831)) (node (lf 33538930286613) (lf 1116988373152989230) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043081) (lf 738671709124853780) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224522429) (lf 909820588183601160) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 101165808402580) (lf 136347495596067) (lf 8117450199120411656248) (lf 101165808402580)) (node (lf 35738222026805) (lf 9150422830154240180278) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 1004406082137194534) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 828752495148040204) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 963849490866536464) (lf 1564823) (lf 1564823)) (node (lf 15369576645) (lf 1135039060915486832) (lf 15369576645) (lf 15369576645)) (node (lf 16846250155) (lf 1004411581171810364) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 1062964968028782604) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1006706695) (lf 3375485) (lf 7305676355290286866468) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 13422198828) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 102158438020455122562727954) (lf 122610311200776) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 129757338239080) (lf 16577880247) (lf 16577880247))) (node (node (lf 1812111379) (lf 13422198819) (lf 6936777505910978658346) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 9150548926545760272430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 972882532805312532) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 882806686598234120) (lf 2105595) (lf 2105595))) (node (node (lf 12550627475) (lf 1135043456478969976) (lf 8707746011679214305340) (lf 12550627475)) (node (lf 33538661785629) (lf 900825491073138746) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990819) (lf 1062972118746890278) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 945847186716147724) (lf 3522845) (lf 3522845))) (node (node (lf 15100813457) (lf 9150666003643397701648) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151111) (lf 1117015866715603022) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 1004413780731969604) (lf 16980517101) (lf 16980517101)) (node (lf 3342667) (lf 8117306064141126238228) (lf 3342667) (lf 3342667)))) (node (node (node (lf 145136138895364) (lf 89619861766160) (lf 7969822192339821985828) (lf 145136138895364)) (node (lf 1433745) (lf 109964048203820) (lf 1433745) (lf 1433745)) (node (lf 46734814781461) (lf 105014769303564) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477912) (lf 765693303332175880) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1220629) (lf 102265520816186) (lf 8707755008982864412714) (lf 1220629)) (node (lf 66524816023605) (lf 105558753935412) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 1004400584444756004) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 945863679390810120) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663780156267462668) (lf 900815592649768976) (lf 1062952873401057340) (lf 85837127663780156267462668)) (node (lf 516151) (lf 1008919579114192960) (lf 516151) (lf 516151)) (node (lf 129757741613220) (lf 122606955855914) (lf 129757741613220) (lf 129757741613220)) (node (lf 3309867) (lf 846774590507466764) (lf 3309867) (lf 3309867))) (node (node (lf 10773348923200854310916) (lf 109961632186396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519692063694914) (lf 1008926177660452950) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 1004418178912763974) (lf 16040911055) (lf 16040911055)) (node (lf 3539287) (lf 8707628896098669903892) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 8117414150532183326740) (lf 77978150488493595035746308)) (node (lf 1515687) (lf 123158725361692) (lf 1515687) (lf 1515687)) (node (lf 129757137682628) (lf 81370235961352) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846315699) (lf 1062960569982378058) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997286160605194) (lf 981874339434151964) (lf 7969939285930133831716) (lf 9887652997286160605194)) (node (lf 1089971177395601554) (lf 123159932780588) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191327264458147414166) (lf 122609640030220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846119099) (lf 990882084149297160) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 123159127375907) (lf 8707773027779420438578) (lf 12282159251)) (node (lf 103916399648939) (lf 123159664312372) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 1004423674189283364) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 828743699054886924) (lf 3219847) (lf 3219847))) (node (node (lf 516111) (lf 9298023783451228373008) (lf 516111) (lf 516111)) (node (lf 614467) (lf 131954818023508) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 891813887665029176) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 1062952873400696844) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 6272640672762163413028) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 1135030261869674524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 22549495886) (lf 108858027065352) (lf 22549495886) (lf 22549495886)) (node (lf 13724918085474065219636) (lf 118754235899992) (lf 13724918085474065219636) (lf 13724918085474065219636))) (node (node (lf 13892706439) (lf 15033983020) (lf 8707664934791293583398) (lf 13892706439)) (node (lf 3825639445) (lf 9297978763947629002798) (lf 3825639445) (lf 3825639445)) (node (lf 15101272265) (lf 765693306889125908) (lf 15101272265) (lf 15101272265)) (node (lf 1153060609606779068) (lf 1062942977795899400) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 118759605141652) (lf 138551552344148) (lf 7969903268128231079992) (lf 118759605141652)) (node (lf 33539064504365) (lf 9298023804341949300790) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892581) (lf 891817740720455718) (lf 1892581) (lf 1892581)) (node (lf 3260685) (lf 909817289648668684) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140627507527822) (lf 1116971880478834704) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 123159127425102) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 972880879981101116) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 120953259130892) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 765702103586127908) (lf 4764852231)) (node (lf 11142328850567594852366) (lf 131948911951916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361344659) (lf 129755190755336) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 97859890413576) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422773267) (lf 131952334995508) (lf 828755796904312874) (lf 3422773267)) (node (lf 135802102669491) (lf 864791188308672564) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 1004423673115541524) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 972878680487821320) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 7084252365015470014480) (lf 8117477222917199183932) (lf 14698373275)) (node (lf 106115557187741) (lf 1117002671233892410) (lf 106115557187741) (lf 106115557187741)) (node (lf 860261) (lf 882810541734133802) (lf 860261) (lf 860261)) (node (lf 3490079) (lf 1062940778772611084) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 864776894657429532) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 1117010363385823316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211051) (lf 972885278027612228) (lf 7584211051) (lf 7584211051)) (node (lf 3244369) (lf 6567788569145960087572) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2885787659) (lf 927831143100301328) (lf 7231970443788607258660) (lf 2885787659)) (node (lf 1974465) (lf 1135012667535654956) (lf 1974465) (lf 1974465)) (node (lf 5973385285) (lf 97862910623756) (lf 5973385285) (lf 5973385285)) (node (lf 140754200232120) (lf 882786895388639240) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10182981046450943836164) (lf 1135009371618508858) (lf 990885383489945642) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 113263120072756) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 882810541331480612) (lf 15101305051) (lf 15101305051)) (node (lf 8658034753) (lf 945864778902454280) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914654638229) (lf 109960826880016) (lf 8707809066472044118084) (lf 103914654638229)) (node (lf 1564855) (lf 1116998268757901376) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1004403883919212594) (lf 7047274567) (lf 7047274567)) (node (lf 3506477) (lf 97863514603532) (lf 3506477) (lf 3506477))) (node (node (lf 1368103) (lf 1116978477548339228) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1117015867252473942) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1004423676470984774) (lf 1974385) (lf 1974385)) (node (lf 3277145) (lf 7305712375291212873748) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3260777) (lf 7969876226739257507860) (lf 1335429)) (node (lf 32438747504683) (lf 927827290783072284) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 122606552645640) (lf 7449731147) (lf 7449731147)) (node (lf 8121114709) (lf 1004421478253002834) (lf 8121114709) (lf 8121114709))) (node (node (lf 3154255887) (lf 10939170860) (lf 8117540260117842952228) (lf 3154255887)) (node (lf 3825639475) (lf 138553498501164) (lf 3825639475) (lf 3825639475)) (node (lf 1777753) (lf 120952655151116) (lf 1777753) (lf 1777753)) (node (lf 8389500989) (lf 846767993437601800) (lf 8389500989) (lf 8389500989))) (node (node (lf 14429905047) (lf 1080977167783411747) (lf 7231970454783723536440) (lf 14429905047)) (node (lf 138001394393259) (lf 1117012562409111604) (lf 138001394393259) (lf 138001394393259)) (node (lf 1013431976714764448) (lf 1062954526426628132) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293443) (lf 945837291111350284) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 1080973871396290576) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 123159665246294) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1004418177973239864) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 107759119400972) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 7748380198661611896868) (lf 4630618117)) (node (lf 33538124898317) (lf 819750793317302316) (lf 33538124898317) (lf 33538124898317)) (node (lf 22549495824) (lf 122609103093768) (lf 22549495824) (lf 22549495824)) (node (lf 8121147479) (lf 1062972122102333528) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 138549404860460) (lf 7231970444888118886438) (lf 1140973581)) (node (lf 3557072917) (lf 1117002670428586030) (lf 3557072917) (lf 3557072917)) (node (lf 1794139) (lf 882810540257738772) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 891810587452260360) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 131956428636195) (lf 972878681561825336) (lf 6107144219)) (node (lf 68723570860077) (lf 9298086854736732602422) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876131) (lf 1004418176765280294) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 90166933094412) (lf 3178773) (lf 3178773))) (node (node (lf 1319069) (lf 9150548910053085855760) (lf 1319069) (lf 1319069)) (node (lf 12027736550504384708614) (lf 8043744299713359953998) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788193594314407980) (lf 122608163815484) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260743) (lf 6272631656766815633428) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 7231925407792333471780) (lf 11208351879)) (node (lf 16040452267) (lf 864791188308672556) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 81370235961356) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440295481) (lf 108856348868616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013707411) (lf 138546787147828) (lf 7969840210036866383914) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1135007169977434164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 1062930883168428052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 882808885621522440) (lf 2056383) (lf 2056383))) (node (node (lf 18143888187405) (lf 1008892088101863440) (lf 8117513251714218213436) (lf 18143888187405)) (node (lf 105565801365660) (lf 927851487286640704) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315693637) (lf 1004411579963850794) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 882798990016725004) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 1116978477548273692) (lf 1368227) (lf 1368227)) (node (lf 118760746303684) (lf 1117012562409111636) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960495) (lf 107764958167108) (lf 7449960495) (lf 7449960495)) (node (lf 3162451) (lf 7748380189865518874644) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033517067) (lf 123154966274064) (lf 8117414159328276348964) (lf 5033517067)) (node (lf 32439284441139) (lf 119860189937708) (lf 32439284441139) (lf 32439284441139)) (node (lf 5704818709) (lf 122608163454988) (lf 5704818709) (lf 5704818709)) (node (lf 8255332411) (lf 990873288056143880) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537312403) (lf 981890282822516800) (lf 7231952437086679138354) (lf 10537312403)) (node (lf 16711622839) (lf 131954818023476) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 891802892548751396) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050849) (lf 990902974870536200) (lf 17249050849) (lf 17249050849))) (node (node (lf 846764701413228692) (lf 1134986279256490000) (lf 8707773038774536716358) (lf 846764701413228692)) (node (lf 11806492703664705601592) (lf 1080987068757049408) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 1004413779524010034) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 891813885987192844) (lf 3457327) (lf 3457327))) (node (node (lf 56628540137479) (lf 900822190524940316) (lf 56628540137479) (lf 56628540137479)) (node (lf 14698504331) (lf 1135030266030424154) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 1062958370959122502) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440987) (lf 6936804515414115024916) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 8117396136133673811988) (lf 155653)) (node (lf 15503581351) (lf 1008911880116764700) (lf 15503581351) (lf 15503581351)) (node (lf 15906463941) (lf 122605479125012) (lf 15906463941) (lf 15906463941)) (node (lf 942163) (lf 972888576562495562) (lf 942163) (lf 942163))) (node (node (lf 13624500363) (lf 1134996725959720976) (lf 8117450188125295378468) (lf 13624500363)) (node (lf 63225878437907) (lf 123159127375916) (lf 63225878437907) (lf 63225878437907)) (node (lf 103367511432038939215052822) (lf 108864469516300) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 828752495148040200) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659591) (lf 13423108180) (lf 8707691962986127622194) (lf 5838659591)) (node (lf 1531963) (lf 1117005965339246644) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 945846088077295652) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248952545) (lf 1062968266563715080) (lf 17248952545) (lf 17248952545))) (node (node (lf 990895282853224596) (lf 900822189719633936) (lf 1062964968028962898) (lf 990895282853224596)) (node (lf 141300197728441) (lf 113263120121934) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642343) (lf 122607492726834) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424567) (lf 882808885621522444) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3244397) (lf 8117513229723985657876) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 1080949679992766492) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717199) (lf 105015306240008) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121000021) (lf 122609640210514) (lf 8121000021) (lf 8121000021))) (node (node (lf 9731956875) (lf 102259078152236) (lf 6789167522324991524902) (lf 9731956875)) (node (lf 3557187621) (lf 109962840145966) (lf 3557187621) (lf 3557187621)) (node (lf 123709622509769) (lf 129755190755340) (lf 123709622509769) (lf 123709622509769)) (node (lf 139105067049149) (lf 828755793682972680) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14563942549) (lf 15033983060) (lf 8707709980683172020280) (lf 14563942549)) (node (lf 9224227824150619963546) (lf 1117024657037197364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1004400584578973734) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 747687700647411724) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 8043708236831480463376) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 136354475868280) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943819) (lf 882808887433527356) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 972892974139195404) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 6789167521225479897124) (lf 13221666949)) (node (lf 59926403915789) (lf 100059182432300) (lf 59926403915789) (lf 59926403915789)) (node (lf 63228026183699) (lf 120952453586952) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130775) (lf 1062972122370768988) (lf 16712130775) (lf 16712130775))) (node (node (lf 10738606222) (lf 100066497314868) (lf 8707836071577133973542) (lf 10738606222)) (node (lf 30239992635415) (lf 1080959575597416494) (lf 30239992635415) (lf 30239992635415)) (node (lf 104575551798932480008470554) (lf 1004413777510744084) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 974943) (lf 97863514603528) (lf 974943) (lf 974943))) (node (node (lf 10537361547) (lf 138553498820732) (lf 7969876248729490063420) (lf 10537361547)) (node (lf 35738221912093) (lf 1117015865104990262) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925315) (lf 105014501376038) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 846767993437601804) (lf 3375389) (lf 3375389))) (node (node (lf 1581217) (lf 1080987065535823888) (lf 1581217) (lf 1581217)) (node (lf 118210990497927) (lf 9150566958536455831630) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484331) (lf 1004411581708681284) (lf 16980484331) (lf 16980484331)) (node (lf 3244363) (lf 7305649324896429572116) (lf 3244363) (lf 3244363)))) (node (node (node (lf 891803995751956615) (lf 15033720899) (lf 8707664933691781955620) (lf 891803995751956615)) (node (lf 131403384971407) (lf 109963645501484) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241820755) (lf 105014500835340) (lf 6241820755) (lf 6241820755)) (node (lf 8120901689) (lf 129749619933192) (lf 8120901689) (lf 8120901689))) (node (node (lf 14161240211) (lf 1116992774085738550) (lf 882798992432857130) (lf 14161240211)) (node (lf 35737953558581) (lf 1116994970222805044) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 765702102982148132) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 990895278289027080) (lf 1958079) (lf 1958079))) (node (node (lf 85835946946058649289785356) (lf 123154966347792) (lf 8707836083671761879100) (lf 85835946946058649289785356)) (node (lf 138551351550108) (lf 1117002671636545600) (lf 138551351550108) (lf 138551351550108)) (node (lf 15906676933) (lf 1004421475568648234) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 93465468026892) (lf 3309863) (lf 3309863))) (node (node (lf 55528894341157) (lf 819740897712701468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1117024657037197396) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1062972120760156228) (lf 16175194287) (lf 16175194287)) (node (lf 3408215) (lf 7231889370199221420052) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155655) (lf 3162467) (lf 7305757411287486660628) (lf 155655)) (node (lf 8486322024707295297670) (lf 927851484870721564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14765605060) (lf 6375440392) (lf 14765605060) (lf 14765605060)) (node (lf 16577880275) (lf 111063493050442) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957921293) (lf 864780749122306076) (lf 8707755005684329529380) (lf 24740957921293)) (node (lf 133603213631667) (lf 138546787287084) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 111057050353676) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 909817289648668680) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237127) (lf 138551888207996) (lf 846774593460338738) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 131948912214068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1004421475165995044) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 747678904554258444) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 1008911879311458320) (lf 221207) (lf 221207)) (node (lf 9445602264933595545760) (lf 117661166649428) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361844068098150) (lf 882810542673657912) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326265) (lf 972880879511109644) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1089541) (lf 3285391) (lf 990873288862040084) (lf 1089541)) (node (lf 1053944579064422562) (lf 1008926173768138780) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998050958) (lf 107758515421192) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389304373) (lf 990910671653404760) (lf 8389304373) (lf 8389304373))) (node (node (lf 11745222795) (lf 117658683621420) (lf 6789203551122010554406) (lf 11745222795)) (node (lf 4094107701) (lf 1135002771930906670) (lf 4094107701) (lf 4094107701)) (node (lf 14564384969) (lf 1004392886789505044) (lf 14564384969) (lf 14564384969)) (node (lf 139104127525053) (lf 945849385739436040) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 118757994446996) (lf 136350381572180) (lf 8707746009480191049784) (lf 118757994446996)) (node (lf 35738222026797) (lf 900825490804703286) (lf 35738222026797) (lf 35738222026797)) (node (lf 876611) (lf 882810541465698342) (lf 876611) (lf 876611)) (node (lf 3178765) (lf 846766893925957644) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 981863889644453904) (lf 1826967) (lf 1826967)) (node (lf 13490495621) (lf 1135043458961997944) (lf 13490495621) (lf 13490495621)) (node (lf 15772246187) (lf 945859282216828988) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 990910671452045324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 7748398213060121411620) (lf 1543577607)) (node (lf 11068532865973856059404) (lf 5637570604) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133605361377491) (lf 12818645000) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 81365202731016) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 13086916660) (lf 6936804527508742930474) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 1117015864568119342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 972858889748545556) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 891813885987192840) (lf 2105591) (lf 2105591))) (node (node (lf 14698111123) (lf 1135043458626453624) (lf 8117459208518689669180) (lf 14698111123)) (node (lf 68723570810925) (lf 9298023806540972556346) (lf 68723570810925) (lf 68723570810925)) (node (lf 8929278100447367282850) (lf 1004403883382341674) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 972868784883023884) (lf 3359007) (lf 3359007))) (node (node (lf 15101075617) (lf 9298275985030361579536) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489772093634) (lf 1135030265225117774) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484325) (lf 945863686705791044) (lf 16980484325) (lf 16980484325)) (node (lf 3490127) (lf 738671709728833556) (lf 3490127) (lf 3490127)))) (node (node (node (lf 145136608681990) (lf 819744752043212816) (lf 8117396144929766834212) (lf 145136608681990)) (node (lf 1974447) (lf 105558753935404) (lf 1974447) (lf 1974447)) (node (lf 5704933397) (lf 93464864047116) (lf 5704933397) (lf 5704933397)) (node (lf 140754200477880) (lf 801722100888010760) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 46731190509573) (lf 981886984287633466) (lf 909820590197129258) (lf 46731190509573)) (node (lf 1405189058262908980) (lf 123158187737140) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1567320846287716436) (lf 1004403882979688484) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 8658067569) (lf 990899676335603720) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736230924) (lf 783705505637187600) (lf 7969939303522319876164) (lf 85837127663781805736230924)) (node (lf 516143) (lf 981890277923520576) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1062954526829281322) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 882803388063301644) (lf 3375405) (lf 3375405))) (node (node (lf 10773348927598900822020) (lf 927827290380206108) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175256455500754599946) (lf 9150566962934502342742) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 972886377539240006) (lf 16040911023) (lf 16040911023)) (node (lf 3178841) (lf 6789203541226405904404) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 846758100785922068) (lf 1106053)) (node (lf 1515685) (lf 1080973872201596956) (lf 1515685) (lf 1515685)) (node (lf 15839494340) (lf 122605478772744) (lf 15839494340) (lf 15839494340)) (node (lf 16309182643) (lf 1062972121162809418) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997285959254020) (lf 123156242333724) (lf 8117513238520078680100) (lf 9887652997285959254020)) (node (lf 1089973376418857106) (lf 1117012562409111596) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002144061571222) (lf 118760074313740) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298289549712696230074) (lf 90166933094408) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 123159128072270) (lf 8117540267814424346674) (lf 14429642899)) (node (lf 103916399648923) (lf 1117010363385823284) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 105014367158308) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 846758097832804364) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614215221262) (lf 109960827142160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 136352864600148) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 1004411580903374904) (lf 7315742763) (lf 7315742763)) (node (lf 3473723) (lf 945863679390810124) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 6567788577942053109796) (lf 4630585349)) (node (lf 33538124898341) (lf 9150666010240467468316) (lf 33538124898341) (lf 33538124898341)) (node (lf 22549217296) (lf 122608834625544) (lf 22549217296) (lf 22549217296)) (node (lf 13724936099872574701620) (lf 122610042863704) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 13892968591) (lf 131952334995500) (lf 6936804525309719674918) (lf 13892968591)) (node (lf 33538661720085) (lf 864786791604420654) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950553) (lf 1004396185324437524) (lf 16711950553) (lf 16711950553)) (node (lf 9445872513899808129212) (lf 828760191729549320) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1269787) (lf 123159664943190) (lf 7969939296925250109496) (lf 1269787)) (node (lf 33539064504349) (lf 109963377279030) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 1004411579695415334) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 945846087204503564) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 1134986279256752144) (lf 2214830097) (lf 2214830097)) (node (lf 56630687883271) (lf 1080977167783460942) (lf 56630687883271) (lf 56630687883271)) (node (lf 68726792429613) (lf 1004421476776607804) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162439) (lf 1062970465587003404) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 8707628904894762926116) (lf 2617434119)) (node (lf 11142328850567594819598) (lf 136347495333932) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 129749620613128) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 101158827950088) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 136352529055796) (lf 8707691958588081111082) (lf 5570453523)) (node (lf 135801968418983) (lf 109963377033268) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 105013293416468) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 990893079265738760) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 900805697044971536) (lf 909830485801779260) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 123157785247802) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 882798991828877354) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 801734195516096524) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 109961632120860) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 1135024762163740756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211047) (lf 1004421477313478724) (lf 7584211047) (lf 7584211047)) (node (lf 3260753) (lf 6789149498030877360148) (lf 3260753) (lf 3260753)))) (node (node (node (lf 5033271307) (lf 89619862028304) (lf 7305757420083579682852) (lf 5033271307)) (node (lf 1974417) (lf 113263120072748) (lf 1974417) (lf 1974417)) (node (lf 5973385237) (lf 122607492284428) (lf 5973385237) (lf 5973385237)) (node (lf 2056315) (lf 891794094777597960) (lf 2056315) (lf 2056315))) (node (node (lf 10182981059645083369476) (lf 109964049014848) (lf 8707854088174666743850) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 13422460980) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218715) (lf 882795693293994020) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969217) (lf 990900775847247880) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682645) (lf 79170474770448) (lf 8117540277710028996676) (lf 121506840682645)) (node (lf 1564847) (lf 1135012667535818816) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 882810542271004722) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 1062947375842476044) (lf 3359023) (lf 3359023))) (node (node (lf 30239724199943) (lf 1134992876326256668) (lf 30239724199943) (lf 30239724199943)) (node (lf 14698537163) (lf 1135030265761988694) (lf 14698537163) (lf 14698537163)) (node (lf 7584211053) (lf 108864469794886) (lf 7584211053) (lf 7584211053)) (node (lf 3342681) (lf 7969795161945964691476) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 8117450179329202356244) (lf 1138823)) (node (lf 58826892337163) (lf 1008919576698273820) (lf 58826892337163) (lf 58826892337163)) (node (lf 5302214671) (lf 105014500835336) (lf 5302214671) (lf 5302214671)) (node (lf 8389550133) (lf 990907373118521426) (lf 8389550133) (lf 8389550133))) (node (node (lf 5301739535) (lf 4496719916) (lf 972867686445547556) (lf 5301739535)) (node (lf 33538661834789) (lf 1117024657037197356) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882133) (lf 122610311200780) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389369917) (lf 945847186716147720) (lf 8389369917) (lf 8389369917))) (node (node (lf 12416376981) (lf 1117005968225271886) (lf 7453331383668640809016) (lf 12416376981)) (node (lf 102816351084699) (lf 1135026961187029044) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005191840) (lf 1062939679261450276) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3318163) (lf 972858889278226444) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 1117002668415320080) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 123159933681754) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 972878680957845560) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 1062957271447273484) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3342709) (lf 7969741127546529169444) (lf 2483200005)) (node (lf 59927477723179) (lf 837765192095219756) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 115461539381256) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 120959097700444) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 95668450787374) (lf 8117414160427787976742) (lf 1140957193)) (node (lf 93089501971846011145191444) (lf 1135017068938100782) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 909824986230177800) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 131956429054064) (lf 8707836081472738623544) (lf 3959644179)) (node (lf 68723570860061) (lf 123157516812342) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925351) (lf 972882534013272102) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 1062939679260966924) (lf 3277077) (lf 3277077))) (node (node (lf 10805813393) (lf 1008926172962832400) (lf 10805813393) (lf 10805813393)) (node (lf 118211393167559) (lf 1008923978100293710) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788191944845590572) (lf 1062954528037240892) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293511) (lf 6567779561946705330196) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 7305712384087305895972) (lf 13355835527)) (node (lf 11745419407) (lf 109963377033260) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 122605478772748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8658034793) (lf 111055640559624) (lf 8658034793) (lf 8658034793))) (node (node (lf 14161191059) (lf 138551552344116) (lf 8117414162626811232298) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 864793387331960884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 1062972117538930708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 891816085010481160) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 9297861653864642740240) (lf 945859282820808764) (lf 33537050976269)) (node (lf 138551351550138) (lf 109964048367680) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315693605) (lf 909832139498405930) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 891806189405683724) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 1134992876326191132) (lf 1400995) (lf 1400995)) (node (lf 13490503876) (lf 1135026961187029076) (lf 13490503876) (lf 13490503876)) (node (lf 7449731119) (lf 107759119622212) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 8707610881700160389140) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11476787339) (lf 123156242235408) (lf 846766896878944292) (lf 11476787339)) (node (lf 30240126951443) (lf 15034023980) (lf 30240126951443) (lf 30240126951443)) (node (lf 1761367) (lf 107764957872140) (lf 1761367) (lf 1761367)) (node (lf 8255266907) (lf 81370839941128) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537312389) (lf 123158188548160) (lf 7305739413381651562546) (lf 10537312389)) (node (lf 1581241) (lf 136352864600116) (lf 1581241) (lf 1581241)) (node (lf 16980386013) (lf 1004411579561197604) (lf 16980386013) (lf 16980386013)) (node (lf 17249050817) (lf 111057654333448) (lf 17249050817) (lf 17249050817))) (node (node (lf 990879889489084564) (lf 7084369458605781860368) (lf 1062958370959196230) (lf 990879889489084564)) (node (lf 96718788228421268288241696) (lf 1117015865776078912) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 1004418177570586674) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 909828284765110284) (lf 3506479) (lf 3506479))) (node (node (lf 10847144907794593103878) (lf 1008908581581832220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 1117024664016584816) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194349) (lf 1062972120894373958) (lf 16175194349) (lf 16175194349)) (node (lf 3473755) (lf 7231952420594004721684) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 828743702276407316) (lf 286725)) (node (lf 12282290311) (lf 8855301932278463594524) (lf 12282290311) (lf 12282290311)) (node (lf 15906611403) (lf 122606687084582) (lf 15906611403) (lf 15906611403)) (node (lf 942131) (lf 1004421477716131914) (lf 942131) (lf 942131))) (node (node (lf 909820593553129611) (lf 89620667007004) (lf 882795693897973796) (lf 909820593553129611)) (node (lf 92487031301390908245950482) (lf 15033073708) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 108858027065356) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 846766893925957640) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 15034024099) (lf 7231970451485188653106) (lf 5838921751)) (node (lf 33539064487979) (lf 1135020364117164084) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 1004418176631062564) (lf 1826911) (lf 1826911)) (node (lf 17248952513) (lf 120953259130888) (lf 17248952513) (lf 17248952513))) (node (node (lf 270363) (lf 9150422809263519252496) (lf 1062968266563846232) (lf 270363)) (node (lf 12953559201) (lf 123159128375374) (lf 12953559201) (lf 12953559201)) (node (lf 13282196226605860044900) (lf 1062947375842844722) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506487) (lf 891816085010481164) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3260781) (lf 945837292588253204) (lf 1597579)) (node (lf 102816082649227) (lf 1116978477548601372) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532684431) (lf 105015708942344) (lf 131405532684431) (lf 131405532684431)) (node (lf 8120999989) (lf 1062964968028889170) (lf 8120999989) (lf 8120999989))) (node (node (lf 9731956871) (lf 105564055535660) (lf 6936741474914936373286) (lf 9731956871)) (node (lf 3557187605) (lf 95663149187118) (lf 3557187605) (lf 3557187605)) (node (lf 136904298930391) (lf 129749620613132) (lf 136904298930391) (lf 136904298930391)) (node (lf 141304224653533) (lf 846770192460890120) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14564139157) (lf 131948912214051) (lf 7748515317645549535288) (lf 14564139157)) (node (lf 9224227823600260169882) (lf 1135039055815114804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 1004403883113906214) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 765702099425329164) (lf 3227913) (lf 3227913))) (node (node (lf 1826971) (lf 1008919575892967440) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 138553499123836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 1004410481660166204) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 990907372917112844) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 6936741473815424745508) (lf 13221798021)) (node (lf 59927477723149) (lf 102258474123308) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 120959097602056) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130743) (lf 129755190755432) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 102265520603188) (lf 1062940778773151782) (lf 1204243)) (node (lf 65424633159703) (lf 1116988373153251374) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 945860935041040404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 909407) (lf 1062947375842476040) (lf 909407) (lf 909407))) (node (node (lf 12550643867) (lf 1117024659922944112) (lf 8117450201319434911804) (lf 12550643867)) (node (lf 68723839311917) (lf 1135030263614505014) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925283) (lf 122606687420454) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 882796790993436684) (lf 3391773) (lf 3391773))) (node (node (lf 1843361) (lf 1117015862554853392) (lf 1843361) (lf 1843361)) (node (lf 127007083520135) (lf 9298140911126400680014) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091621) (lf 909834889686761540) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260747) (lf 7748371182666264117268) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188959098322862084) (lf 734172510832263184) (lf 6936804524210208047140) (lf 1188959098322862084)) (node (lf 8781505959233624260750) (lf 123157785034796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 91265840758796) (lf 51132995624981) (lf 51132995624981)) (node (lf 66527500640313) (lf 738671705165299720) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161436819) (lf 1135007172595253302) (lf 8707746001783609655338) (lf 14161436819)) (node (lf 66524279136309) (lf 1135009369000722484) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294557) (lf 1004396186398179364) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445859000902036996286) (lf 103361072824328) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280084) (lf 1116971880478507024) (lf 990895279094595644) (lf 85837127663781805736280084)) (node (lf 532543) (lf 1135017070146060352) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 1004423674591936554) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 1062942977795899404) (lf 3326247) (lf 3326247))) (node (node (lf 10773132750418740527108) (lf 837755296490618908) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979639883) (lf 1135039055815114836) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 909835982755938374) (lf 16040943823) (lf 16040943823)) (node (lf 3424599) (lf 7969759133148945661972) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3195235) (lf 7453331363877431509012) (lf 548871)) (node (lf 1368229) (lf 109961632448540) (lf 1368229) (lf 1368229)) (node (lf 15839346884) (lf 14965374984) (lf 15839346884) (lf 15839346884)) (node (lf 16577880243) (lf 111057654505546) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 927831143905607708) (lf 909817291662245924) (lf 9887580933094851559428)) (node (lf 837769598262853778) (lf 123159664312364) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116066455) (lf 122609103093772) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 945846087204503560) (lf 16846250203) (lf 16846250203))) (node (node (lf 1499287) (lf 113255335444515) (lf 8707709977384637136946) (lf 1499287)) (node (lf 94905178124558541550600218) (lf 136347495596084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 990896932388569124) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 765693303332175884) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 8855301925681393827856) (lf 221199) (lf 221199)) (node (lf 565315) (lf 119860189937748) (lf 565315) (lf 565315)) (node (lf 1621361844068098148) (lf 882806688410271800) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359035) (lf 990895278289027084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3375473) (lf 8707854076080038838292) (lf 872488965)) (node (lf 1053937981793255562) (lf 1080987066341130268) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998018190) (lf 122608700391432) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172049240148) (lf 1004423677678944344) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 13892706443) (lf 119857706909740) (lf 6936777503711955402790) (lf 13892706443)) (node (lf 31339638464533) (lf 6863008546213539004462) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885015) (lf 860278798225293332) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606910172) (lf 990885382684229640) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 118759605059732) (lf 136352529055828) (lf 7969885253729721565240) (lf 118759605059732)) (node (lf 35738222026781) (lf 864791189650931766) (lf 35738222026781) (lf 35738222026781)) (node (lf 876579) (lf 882796792805621798) (lf 876579) (lf 876579)) (node (lf 3195149) (lf 882795691481792524) (lf 3195149) (lf 3195149))) (node (node (lf 1564815) (lf 123154966675472) (lf 1564815) (lf 1564815)) (node (lf 15369543813) (lf 963883575726997582) (lf 15369543813) (lf 15369543813)) (node (lf 9224444023324234301610) (lf 1004418178241675324) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 118754235842572) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 7969759141945038684196) (lf 2617319431)) (node (lf 11068532865973856010252) (lf 117653515960364) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 120410953375891) (lf 6980100104) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 90162369495048) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 119857706909748) (lf 7231952432688632627242) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 1135030263077634094) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 1004421474092253204) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 909828284765110280) (lf 2105583) (lf 2105583))) (node (node (lf 12550627467) (lf 702640709660016656) (lf 891816087292264508) (lf 12550627467)) (node (lf 68723570810909) (lf 109963645714490) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 860290894329774122) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 990883183660941324) (lf 3408159) (lf 3408159))) (node (node (lf 1335331) (lf 85765396987932) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 981902372551442516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416036) (lf 945863680263340100) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178833) (lf 8707601874500905631764) (lf 3178833) (lf 3178833)))) (node (node (node (lf 145136608681988) (lf 837759150552727568) (lf 828752498369429540) (lf 145136608681988)) (node (lf 16174817455) (lf 123158187737132) (lf 16174817455) (lf 16174817455)) (node (lf 51133264076869) (lf 122606955347980) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905708208312) (lf 828743699054886920) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 46732801187861) (lf 123157785894970) (lf 8117540263416377835562) (lf 46732801187861)) (node (lf 1405189058732695606) (lf 1116998268757737524) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1567303803656110108) (lf 860290893927120932) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8658067521) (lf 1062957271447273480) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386186389) (lf 819734300642934800) (lf 8117513256112264724548) (lf 103914386186389)) (node (lf 1581247) (lf 123158187900992) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 1062972119015325738) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 972875381952888844) (lf 3391789) (lf 3391789))) (node (node (lf 88255274414894044026257412) (lf 85767544537116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12175328513094792527882) (lf 9298140915524447191126) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 1004421477447696454) (lf 16040714415) (lf 16040714415)) (node (lf 3211609) (lf 6936777493816350752788) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 8707709960891962720276) (lf 1138821)) (node (lf 12349391012) (lf 1117002669220626460) (lf 12349391012) (lf 12349391012)) (node (lf 1695823) (lf 105014366601224) (lf 1695823) (lf 1695823)) (node (lf 1126035163082014898) (lf 972892981051457618) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9887652997286160605188) (lf 1080953531236483100) (lf 945846088681275428) (lf 9887652997286160605188)) (node (lf 8929061901273685835922) (lf 131956428636204) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 118753631862796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 1062939679260966920) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 123159127375939) (lf 8707836078174203740210) (lf 12282159239)) (node (lf 138001394393267) (lf 1135024762163740724) (lf 138001394393267) (lf 138001394393267)) (node (lf 141302345474265) (lf 90166933577764) (lf 141302345474265) (lf 141302345474265)) (node (lf 3252619) (lf 882786895388639244) (lf 3252619) (lf 3252619))) (node (node (lf 1319067) (lf 981894679593959440) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 138551887888468) (lf 1614019) (lf 1614019)) (node (lf 7449960523) (lf 1004413779926663224) (lf 7449960523) (lf 7449960523)) (node (lf 3506491) (lf 972885277557686284) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 6936723459416915230756) (lf 1409392645)) (node (lf 24741897609229) (lf 9298275991627431346204) (lf 24741897609229) (lf 24741897609229)) (node (lf 184725470298128) (lf 111063492804616) (lf 184725470298128) (lf 184725470298128)) (node (lf 2023543) (lf 1062968272133914712) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 136350381572140) (lf 7969822193439333613606) (lf 7600842263877932630150)) (node (lf 4094074917) (lf 109962840408110) (lf 4094074917) (lf 4094074917)) (node (lf 16711885001) (lf 1004400583371014164) (lf 16711885001) (lf 16711885001)) (node (lf 1139548160517701820) (lf 846774590507466760) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1946378251) (lf 123159933378650) (lf 8117513249515194957880) (lf 1946378251)) (node (lf 68723570860085) (lf 123158725574710) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 1004413778718703654) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 972867685371379724) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 1008923973939544080) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 1117005965339295822) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314408036) (lf 1004423675799896124) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 129749620686860) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 3408255) (lf 6789203550022498926628) (lf 4764917767)) (node (lf 11745452199) (lf 138546787024940) (lf 11745452199) (lf 11745452199)) (node (lf 981902380672499858) (lf 129757338238984) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147497) (lf 103358119641096) (lf 8121147497) (lf 8121147497))) (node (node (lf 10134659219) (lf 138546787024931) (lf 7231970447087142141994) (lf 10134659219)) (node (lf 135801968320663) (lf 100061195714612) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 81370840555540) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 101162049536008) (lf 2056431) (lf 2056431))) (node (node (lf 1286173) (lf 702640712344371216) (lf 8707773033276978577468) (lf 1286173)) (node (lf 139100906021021) (lf 1117015865373425722) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258149) (lf 1004410480452206634) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 828755793682972684) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 85767544471580) (lf 417827) (lf 417827)) (node (lf 119310502125765) (lf 123159932780628) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211023) (lf 990899676537126980) (lf 7584211023) (lf 7584211023)) (node (lf 3293521) (lf 6936723450620822208532) (lf 3293521) (lf 3293521)))) (node (node (node (lf 5033287691) (lf 79170474893328) (lf 7453331372673524531236) (lf 5033287691)) (node (lf 131954281660560) (lf 13422460972) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241820741) (lf 122607894986764) (lf 6241820741) (lf 6241820741)) (node (lf 8389615707) (lf 909808493555515400) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840616371454885892) (lf 927847087293972544) (lf 1062942977796407338) (lf 83418980840616371454885892)) (node (lf 1515703) (lf 119860189937716) (lf 1515703) (lf 1515703)) (node (lf 16980353243) (lf 1004410480049553444) (lf 16980353243) (lf 16980353243)) (node (lf 17249050873) (lf 108858631045128) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719763613) (lf 123154966413328) (lf 8707836088069808390212) (lf 121508719763613)) (node (lf 1581121) (lf 1008923977160769600) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1004410480989077554) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 846777889042399244) (lf 3408175) (lf 3408175))) (node (node (lf 56628540203047) (lf 819740899725983772) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772278987) (lf 1080987070501879898) (lf 15772278987) (lf 15772278987)) (node (lf 7584211049) (lf 122608834904134) (lf 7584211049) (lf 7584211049)) (node (lf 3359067) (lf 801722104512135188) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 882786897804951572) (lf 1204359)) (node (lf 58827831894059) (lf 963856087936303132) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644899552838074382) (lf 122606686879752) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389599333) (lf 1004423677276291154) (lf 8389599333) (lf 8389599333))) (node (node (lf 3154239499) (lf 100066497314860) (lf 8707836070477622345764) (lf 3154239499)) (node (lf 33538661834773) (lf 1135039055815114796) (lf 33538661834773) (lf 33538661834773)) (node (lf 1549304248486510676) (lf 12818645004) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 114852675792889672121417788) (lf 990883183660941320) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14563860629) (lf 1135020366734786638) (lf 7969840217733447778360) (lf 14563860629)) (node (lf 7010609527555859234970) (lf 131956428636212) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 1062972118612672548) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 990873288056143884) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 1135017066924834832) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 1117012567778066522) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 122607895380024) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 909835981346619404) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 747687705076613156) (lf 4630683653)) (node (lf 59926403964941) (lf 109962840096812) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 122609640030216) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 120953259155548) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 95668451049518) (lf 846767996390572070) (lf 2214731789)) (node (lf 1499191) (lf 927837186387722286) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 1004410478975811604) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056863) (lf 945853783786012680) (lf 1056863) (lf 1056863))) (node (node (lf 3959644171) (lf 131956428636227) (lf 8707854095871248138296) (lf 3959644171)) (node (lf 35738221977645) (lf 1116992771199762486) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990887) (lf 1004421475300212774) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 765703198936973324) (lf 3293461) (lf 3293461))) (node (node (lf 12953329821) (lf 8855419019271705673744) (lf 12953329821) (lf 12953329821)) (node (lf 127007486189767) (lf 9150548944137946316878) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314358828) (lf 1062972120223285308) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3342663) (lf 6789140490831622602772) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 89620667195420) (lf 7969795170742057713700) (lf 11208417415)) (node (lf 16040452263) (lf 123157516566572) (lf 16040452263) (lf 16040452263)) (node (lf 5973385299) (lf 105014366601228) (lf 5973385299) (lf 5973385299)) (node (lf 8658034745) (lf 115454223941640) (lf 8658034745) (lf 8658034745))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 846770195413827626) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 109963645501492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 860278799299035172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 909830483788398600) (lf 2023647) (lf 2023647))) (node (node (lf 51129237020685) (lf 819734300642869264) (lf 8707809062073997606972) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 981894682815184960) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 827461) (lf 1004418177033715754) (lf 827461) (lf 827461)) (node (lf 3326245) (lf 945849385739436044) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 900815593455075356) (lf 1466531) (lf 1466531)) (node (lf 118760746303684) (lf 131956428636244) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194347) (lf 122608700686404) (lf 16175194347) (lf 16175194347)) (node (lf 3227987) (lf 6567806583544469602324) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13624270987) (lf 123154966536208) (lf 8707709969688055742500) (lf 13624270987)) (node (lf 32439150206995) (lf 131954818023468) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106587207) (lf 107758515421196) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255266875) (lf 747687700647411720) (lf 8255266875) (lf 8255266875))) (node (node (lf 85771907383428) (lf 1080969474624847936) (lf 7969822200036403380274) (lf 85771907383428)) (node (lf 16711688377) (lf 138551887888436) (lf 16711688377) (lf 16711688377)) (node (lf 15101304989) (lf 909832139095752740) (lf 15101304989) (lf 15101304989)) (node (lf 17249018097) (lf 990907372917112840) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615939732) (lf 900819990696345616) (lf 1062960569982451786) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 1135030264285593664) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 972882534818578482) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 972878680487821324) (lf 3522863) (lf 3522863))) (node (node (lf 10847144912192639614982) (lf 9297996768450533867548) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314768011) (lf 1135039062526099568) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952557) (lf 945866978798223434) (lf 17248952557) (lf 17248952557)) (node (lf 3490139) (lf 7305739396888977145876) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p33320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68409851df819e00f415d846d23be49368ec80f48e7f202439f524b871e057c8f2876124931ecc3a0c7990e81491e0e086d90d9613fc28f4eed9dfe11a4776524588f211b477f46958a7a14fc34a52438a6a14dc34a524181de059a91fc36f0e1207341c6523d8e12147a91dc6fd0d6948e62ec836d0136094a91bc38f0ab60e9291ac073244948ce2ac869b0b7948c62ae859503aa01cc90b822323921d52917c3990a2a144c1ea522d8e1248b28e3c60708ea033431a91c705111e064238780a45b143c0e68520a45702ac06241338ab24222097c12f033204ca911c0e708b90b361b582cca44300d41d28067243b19cc3d5521b806a0e9290cc39900ba02d41ea52098f361dd642a8774a3fb06740d780c48e8f213c3a351f9822204c28fbc6850d0615328f8c13b099110b628a80b5085947a608781c505e604c2801c68102820c32412c3710d22205e2ef86e6830b185407382928307060c0cb81848ed314c490e85bc8ec30a9c23d80cd01ed1c962ab81ec8e3b464c38bc0690e271d5c339c8490e49009e89d8673004e085a387c05100d5009e769867320d647c42a7870f0aca44f48f491930eb21c5c39887692266009c868807b24463dfa013ced323e21c3c2b2913d0ed244cc29d853504ae08bc1d580268e1f3b4c339906b03a247c42a7853b0a6e44a48018ed3225247c43b491330726153c3ae871d0f620e92339ced30ad244a48f8876922660e4c2a78567227a0e943d68717104a164c33987610b6d19ce2a78ed323e21da48998567227a15a48948393074a1ea4387880d0f561c4c40b91f703a615d490d86190b1519be33986cd0cdd1d868fe8567227a3b4c2b4912923e21da489983930a9e0e943d4870f101a1d8429d8537041e47e485b8585009e07fc90d82bf0c0e486414990fea3fb074c8fb51f98a9e3b4c8f8876922660e4c2b49129074a1eac389881723f2162a8f8c0350066482489447698a9e1da41c791f0a3f71be435747698a9e1da48f8d1290ad21594835913d080644e47bf8699048a17e48f7d1930b76476e90587588ed3153c8fe87ab0f5a1ec438987170e3a205c412875d0ed244e48ed8567227a1a642fc91e7800e16da8edc54f0a7614dc83581d1200707b415d82b7054a3dfc801911f21fe07ac06d8295062643423b4d1e723fa1eac38987d10f521c3c3ed839f0ed212ec26591db226a400c302844b018e101c27c856b008603fa3b4c7691da614e429a8401080e105c89e8f7f017a17e421b51e788f611dc2349003227244d406e91ee8ed3153c915912923ce3b4c7bf802f010a43448f8854f0f621c743ae8769227a159c8c9906a8ed31ea4387880d0ed248ac894838f1efe021486891f103aa01c40118595244247ec87f522b9da63dfc017808521a247c4038854f0ad241ac8c992298eb21c5c3989224a44f1a642de5225805e488e05e8090a44314ec29b8225060a0a528f7c5390a6e11a48f7521f8a62487641088471019009e2c98026a4370e4c2c98530a4331814303913501ce43fa90bc1d1007209140f752158b2616e2909c595047e16e2908c3190365483e1d285bd241b1eb4905c83f104948262b4906aa40f17e42c45205837607141ad5203838604c2900c7b10e3a47fe3ae9192a3fb153c1d251fb8b62075c2a786070ad614c48fcc57523ef083c85b51f58ca2046c16e51f38a7614dc1898294a3e308fc11b913d0ace41aa8f7d1350996116a3e0c7c1108e1ea28f6c7ad0e2e20948f5c5f90b71009e2b2913d0ad241ac8f4913b0a9e14cc03883930bf2009c2dc91b907dd47a61228f7e804f009c00e841708320f4489741eb8076075411b856303d5479e1c783a5006a3b4a8f2c55f007e11ec1d451e38c261a4c14a51e188da033c07b51df8ac20aec0f751dd8ca2046c24a51db8976132c89a83950c0a033c22551d98eb61cf6416873ca3af1f04423872ca3ab1a1c26e45bf8a1e14822ddc5bf0a4a16ea8e9c123023a06ca8e8c5930b79472e31985290b15001e2938588800b001c00291d081af036406b81b2a38f1e0442388368d73472c3b040098ae6471c004442d8bde10b235bc6b70d961ae28e8c607050d1d9e28a842c8e431c843b351cf8eca1ef640487bca36f46dc3b451cd908e1f023dac70f0f69472e4238814a393211c3b451c78f7a162c38e881ca38b1edc3e147e1822206ca3c6c7210f191c6638c87e08013002400091c38ae60ee28e0c58b237f1c4c40b51bd8b1614a431747b78e261eda8ddc7c5107e1f7a1d8c39707611dae1f787c90ed546e63e091b7908e20823b1c8490ec546d606d80fe8f931c743e451b3908e1d820f8c1d903e146c62ba858aa35f037407f4119822a04640154113822e044c01551ad821a042c01551ab8a220fd421641938326063c33c830f0d3e46a63c7885510950dfe1b3837ea34f036c14951a5811a030a8d1c1db04c208aa8d0c199034206028cfc1bb021e04c28cec6d30da205c40ba81b2a337066c0d18180a32b0adc836519383a207aa146c1db0a7e0a341065191a32646548c851999ed60a947965193855a464a8cbc6d30d96051c191519585360ac482c5191a322464e15082b720ad464683382a521f1463e89185f92249463602d805f0365462e17b810f025d46268c4918b005e00cc785518ba312399c01c8e4ca31300c401b803d1c9d) (ReplayFast.packedGroup 6 0x4b562c083d2a5a7068c06252d1827613a4967c67709914b361fa84dea597072c28f52c987ea10b294bc82f0eea1e3c94b8252832719e434f819310961dd412952c787ea4b160a9869309bd4b0e0db92c18dea0dfa95fc7390f454af61bf824f25771dc43d052b981d604b295bc0ab255d4ad634384de906b1e9441a52b3838e12cc2df52b18e1a1ea294bc18f061d4a3621f84c6a4d313ac58752598bba0952925c7190f5d48f60d48130a46b1ec43a65231882a103c1fa8504a44f01f40428766a4430654407521b8bc610ba907c5e30c0147c61de84968fff19dc3ff51df81ce185414a51c78ede092a8e1c015003e03fa8dec5590d3d21761c7920e90b7154c8de485983ae471a42bc38f24412156019871c898b142426248538ab2489a427c509252d205e01a92588d0b1a1440b476b80f61daa426c1db251921261b69268908f143c91e484383a2477a1d4c38f075120fe122923090670e3c90d480b807e492a404c23f24691ffe28491f08f4f0e448e1472583a21c923b0c03f0ec1079e0e881e687030d9c1c0425386da094a112c1d50449088e0ea822287e70e4c1f943b787220eda1ddc39107750b3e1b582ce83ff074c0ff41fd83a607f212ac36d04a90fbe1c983ee85970dac16542c986d60b22185c369061507b60e881ec83d307440f441ef83a207ba144c1d705110df61b3837c86f70d9c1bd437986ce0de21d2c38f07490e861c783a088930e5422443b987220ee2223c395088d132628484c88f4b1e9c3d2477f8f4e1dfa0cac80b03291d2640587488f9b202c3e6479990161ffa39cc80b0e71004e3cc80128ebf1e643af47378f321cda395c7990e551c6e404871a900b202440247d790121f5a39ac8090e6920c641988308ef720cc3bd477190661dc23c1c8430f051f9e42187e69077213c42647f9909e1fe23c8c84f0f211dbe427876e901b2154406471f90aa1c7a3fbc8550fed1e3e42a878e905b20b441d4803905a200a3f9c82d0fe5200641f88008fa720fc3e947c5907e1f12398c83f0e611fbe42487ee8fa321243e84753908e1d4a386c8470e191f6e42387da8d932164364481390ba1b22408c8570d91203e42d86c8901b214c3644531901e14c23a9c80d0a611d4640985308e9b204429841958ea606523a1c75103291c7e3a6819482131d0c08440138e3e004a38dc71b00251c5638a80128e231c44009470d8e1a004a188c36906210c261b48308861b0da4186430f86d20c3a263c509098d120628584808907142c24144858a16121220fc50d083d0fb61c983ec87e30e4c1f843eb87260faa225c39508954a860ee92a0a5270dc494951d58a224752290c50f0a4149ce1b79272a4af144c92b527586e249d293fc39d24fd49462cd9250a447185491151e5871e479290bc55d242d478e0ef91e2a0070da4801426786ea099a115c1dd045508be0ee822e845b077411644d98a221362200c39b0801469e0ef91a68857145421544298a2a10a2217c515085d0b6e1b982da85bf0dcc16f42e186e60b8222ac39d08a90c9e1b8832686430dc4190431f86e20c7a106c1db041908c60ee8230a34701f48d1428f83be0a3a149c1df052511761ce845c88af0e7422b43d387320f4a24cc5130931125e2898496892b144c24a42d986e60b6216ec37305b90a5e0ef82968523077c148429583be0a52119c1dd04650f561cc83d487a30e641e843cd87320f321e7c399079d116e1ce845a8923144c24844938a26124a1c6c36f07191476287851ca55f178c8d544e18a22138226ec51109b9136e28884da89bf144426f451b8a1e146a28cc50f0a31147e287851ea53f0e6494f529d85f64a7294dc4ad253549f61ce927ca4c3077493051dd8a2647720c2c1df030947d61b991f4a34b06d404691a5031e0592956cf43217208fc852474f8e9e0652955c4b316414aa60b781b2a54f033c92447e990161fa23c2c8430f094a9602d81b2a547033492452a184b201f4117457f8afe19b294fc0630b020f52056c0b1015a00aa1d3c38f074d4a761b98647021e0b72861c5df0c01406e80d845f08ea11cc80c501ba18611b4234901aa187408c23d916c88b30e7422c4fdba53a3f6c23d90c2a53b11b42348fd8a5370444944529988da45ba8b8c47b08da45c23a5c7a70e954a5e0a08681087e131a94ac1c302554a4e3448320a523144c28784b88bbf17842ef854ca51f0dcc08782d89083210c420528d84ae08b2945c6cd0daa1aba924c38f007e03d492483a688b3185422c52898a2619341e1849688b3039c22c528789ce2fe2262c13b087e1312942c50f0966071c37d851c86470dc41915283832e06840955281833e06b4095417fa4f206ec0d0817ea4ff037422d527d8a22144c22a527b8afe15ec373428783ae0a1a93cc1bb02552a46548843f152949de1ce80dd08b149d63448322902f1be440b52738dfa0e32938c39d08b149be2b980510b1649b6035926b903a1ca64048728a4d3026c12a5267837a0d5c2819262864b0dc4192526586e21a241925263828e0602930c5ad010a08c292fc5550b1517a62f685e90a990e8e1c783a2a4bb075403982248a431c14290525b938e023451852598aaa0e9a92bc11109291dae1c9859b0ed6494292ac03b0751494e0cb81a1025949460ea807b04490ea62ad83a88f6320243d8524f832e)) (q (ReplayFast.packedGroup 6 0x261e0a38324928726745d484311711235625983b0862306f405380c486130804133414386224e1c96e936706124e14989850315322e940a1894317f223543448357028e49d435a923b0d9e2df421783bd17e6488c3b58be1067e10fc8af85f922b9235696e936706124e1c4e3938526262fe41888b5702822354194835926222df43b585ef085a06e496092610f36099c3c78201250a2d1246ad2dd16ae4d9c1848a99270e0c449c28143130e17bc216926104d2099c5be821304020cb45a2918f05ca23524c3d2dd26ce0c249c2931317f22d5c0a08a99270e271c933931086234e1c96e936706124e149898a99033602d456685d9130e2fe44e0938116ae0d64939821b0d0205041788311168a09ec3b549c18a064e224c3c0990a062704987898727130d5c8cd530f84361a040a082530eee1e44187926786662352184d30f037a050c96e894312822a645e58ba50a06499c20a826b16ae03141d68acd043602640d180a5014e09c4015933302fa2df406e877723aa1e449bc8bf882874d9c96e85b102864e140de938715322f2c281926704d62d5c0628acd043602648cd827126660ca45be87770eea1dac37a876f0f221e6c12592c106f6061c14c8308a70f4b749b38bfca70b2ff44e3843117954e0e2f780b5085d4e065be8b5717f20cb40a093109643041c5905379865a086c9744143a6ce4de4216840702864dfe1ab9350a6fb02f44d741438b9a10b41fc85a1080e10141cd80b50bde0dd428a926104ce076c10982050406080410791f70a9a4df435486e70c1e18349bf8143270205f40cc80e8a70305cc06b537f805603f4024537d830623549bdd26923214de69b3930f26ef09dc9bac1bf06b20bf49395373861e0dfc3c8879ca6e329541d2536f8b4608ba9b6c5d9065a086c126876d0ee21dd43d0825303124b029b3c27526cd4dae9048252a67b0d5c99e53698ba21802989c4f726254d9e96e827304da1be44e38b7d15322b340dc809b0ffe2f2c2e585030c021b7436b86b506520d5c5ab876b04364ccc3bb87750f221e6c1bf83790d760b8c172830b168a09e4979536584360cb4126876d0ee21dd43d082530d7a0dfa4c1c2e513050c4691c8b0506214d8e0938216a48304ec2739240a6c30fec0a992eb06494d4e0d192a106494c465ab8a99159a2ca63408b28859b041c31f81950f0e0b32955d2ab029a0a3a97dc04f03fd4aae0c292ab05214be62d58230a5b319dc34f52c78daa192c328927709b94aae30984dca50b09ec801526981b60a3a923c111092d064e10d81929653086c91c8b05061d2c9610d9238964318fc16643fb87f6054426f4b1b87ea1b2c3678b1589be2c3e0d187668e971d2c0b44b058f221dda57ec11123e12bbe0d184de95cb024439b87b294ab162c4f9d1bf0f551dae955876a92f33e3c05e8ee491ab235452a876b1642070496e851f16521c244f948d5964a23544bc876b037a295457e8b21155712cc28d48d594aa1dac97d88d508622c8457e8b0503824b74923851f0a362ca43748709094a2bbc58a8b0f03720dfc3d1879926222c6c33b843f09ca456c263884f244604d41918ae494ab1dac27f8b2093e72bbc1a38a548ed727cc97c8aef16424a143b581cb0a3e1bec59483490e0a2c9437481b724d209ac52a8aab0b664c644f992f915de06dc59092850ed6072c28f86fb16524b7c3cd87750d964bec33c867715ca2c6c9638153160a0c94051821926654a163b5928526062c82942c9f325f22bbc0db8b2906924d4c590476b8ed64b64590928515f94b3634392cca5b31dac27e8b208fff1be4982476b965225e496c8b210ed62c9438293088ed727cc9348431160a4b644f992f915de06dc96f879b0eea1e8c3cc86ef06924bec3ff8f8f085a454c208808d155616c491c93190cf21daa96ccb2113e64be457781b725be1e8c3a4879906924b629afc70525654d761e0842aa6b71d1c0b453598b9618029abc4b324594bae117822b0b5a4baa9aac56703e14d4e96f87a30f321d2496c53518376498a9a7c6b5269b1b5c300534b89fa147a9a4c37f02d24d1e3a487a2a68b4bfc1d3534382221262990c13926414d060a1814500554c8619e9320a67f0bf491f533d828e499299dc0950b7a4ce639b882aa66f192437353358c1e1b9a999c5dd04a54cc602181f0a65f162c996d1bf0ead1a463488324a6571c343aa81eea5bf0d2496f53298dba099a993c21924714c968ea818524e94c8e09c93218cf20c3a98fc7050a3d4c762d1822c8fc3144c3f052db8e0a4b6a98dc6ef26330dfc34f883b0f394b9607e92e4a62f086c1875315895247e297dd2fb25572c840e084ff0a364aac57e52dd8df64b72989c68726230524966530f837a48aa986c4fd25094bee97d8b2126171bec27e9309838e147a983d1bf10454c162e5920ea6071bec27e92caa60307b497fc75f0f654bf60d4812aa5f70d9497ccb21245a12cc57e52f78d26138297ac63f020e1212979c10f05b94bc61f28410a5df14dc14952ed830a0c9a975c15309bd21463a3874e8e971d2c42852e982821a0418752e79ec2091487852e581f600aa3ffc3e507ea1ffc58d52e3833606a409652e1821e0b7a95fd2bf06fd4b7e377837ea5bb0704280851ea5b7070427f851ea5b3138c2798b1b161e04ec33b84c708da059a96bc14909bd) (ReplayFast.packedGroup 6 0x503c67f82770be6172c8c9875d0eae1cd48df8d5d1a7235246ac4d5d8f4e37d42ab8c1d27aa33e46424d59a7f634e405e8c4702c630a267fcc8b285a1e9c6fa8557183a4f546358d5918421c7602880bd0e39322e0f587a7183a4f5437281af0da60674a07942b191608dc1228d591ada1024202851f085e47f46ae89a7817a10644d34c8b983a503c6fa87a727aa32146358cff047232942028c8b083201eca0e542f80d23706935858883d737040f5942b98163074a0787a7046e30820f5c7a71b823074a0793f11bea155c0f5942aa7e331f411b8d529b8350b43d38df50aae30749ea93f123261d7439487b128561c3c6e053f1a85a1e9c6fa8557232650b43d38df50aae1d743d883a5185533a6333858a83d71ecc3af8c1d281e50b43d38df50aae07849ea93f10e4a3564674823903d550b63d380330072302aa10c3e1076148a620c83b89beb313464f92291c8e50842928df4a843327ca1792291c8e1e9c626803303c23074a1694211ad2166c706840519d2376c0f792ff285550be3d38c1d046e503c6b44df5983a4f546fa80510f4e0784291940d080a383420c8075238a0ee2a16d2291c8e327c3d38c4d0066464c60e93d51bea1d543ae91cd0f6250ac6ed84051c1a106403a83eea8571e9c01983a4a453327c3d38c4d048a50ac706807524521e9c122855d0066464aa15c7a7193e09142ae8c4d00664fb46b4919300e648a2a14c735244950662ca85931ad24fb470647a78f4e506460b802f18bd20663e28818a84f509c01a802f18f9509e615803b18154ec637286d327611e9e60e820f0f4d509663593ed191533e62b985888f4f1e9c62f8d1b1a2a30749ea8cf92842338ca11c23f0b2a507aa10d40f1839507e2a885730bf2162498385b88f4f30743d39419281e338aa0cc20f18391e9e60e820f0f4d33fe605805119091e9ea0c8c1d27aa345467c8cf318be10140398cff0832166c1f787c30f6e1e9c0288c16a83b166c3d391c5a38a0fbaa0dc0150761506660e9419041e3452a0cc555183a4f541d287ab237e1ecc39587a90f6a083c67c8c1727e701442b993f2995f32bc0f654078082501aa0bc5430465505603980751aa64fb46e35413856207b23dec7bd0e99504601a93e8a81f0dc41b9837527a308b49e8822aa81b50342ab855519e550366ed85631a29502e0bc8360a81303543865407806a305aa01c47b254535c6331876a9a1f00f49c54ce9a806501ca0193d51ae233e46748c17006a01441508cef274e1ab4687847727d20e9a6b8d403054a0ac41098d70a80f33cc1528d74a80b11ac924540386e20dcc1ba940185220a3c29f93ff803e08329fec71323254fee0398090a7f346fc2c453f78ebe464a9fad3e907494fce3d38069086216229f8c0330ae601441ba836f0f661eac39591bf00d2162405c85f304ed4fbe028871283d707ac65253ed86e20dd49f5c5ad010a08ca9f4c7b30e5601aa9f3d32d0b114f962ca8752a7c7166c1f753e18eaa07b2997c557265e1c929efc56127bb0a940f647138e2601aa9edc71323254f6628680a303294f5e38d875ca7ab0dcc1ba93d38b02018c10653d18a7a007410653cf8ebe07b20f4c5b910561d7c0f453cd8eaa1d743ac91cd0e6a482c1f78091086216e29e5d34702cd4f2603a93c78eba1cd404a53c58ae60eda9e1c0bd00d14f0603a9224a4bb198423a86329a93055c1b04d4586e20dcc696c0e70c2a0a5a694c1e71a4734b40484d21835606740954cdf86e20dd498e4c1d9a42307466f81ab033a08540954d21983a337c0218d2126aa3522690cd2106e60dc49348d230db61b4c1b785b11a8a34a435882a10d362bc44fa832f15cd3516690837106de0d6a690c37306e249a46918c1d19be010c36d86d306ea0dbc0f885350ace08b46a48d211a8a05e4357835c9a8b16c436d83710da634a435882a10d360c1c5734d3980e60252699c3070b2a4972696c7310eb1307669c8d23054a35142ab8c1d1a5a01043928caf8eba31963d883a4983b30746328d49195e351437286d3033a00cc392875d0e5201ac0288d3307ae16fc30085f9163d4efe2fc858e98cb3074369819d081231948fe851f017a25da9dec17b02ba4ee64f489e7066227d29d3c37106de0d726a0c6610ed534f607a91d90e4932be6a293b7183a00cc392875d0e7e3514181876b0cc234f40938caf274e03d423c8d4108124ee29ddc57300a20eea9dccd491a8a1b9436986010bf22bea9dbc1e1042d4ed68ec81eca76715cc92f53b18c024ebe1ba836f04ed4eb624392769a730dc41b9828f030a49a40638d39195e11b415d803d0ac249340f653ab8e7e03d29d4c82d0eb54e9e1b88373018e03341478d22a74b0da433c880ca7471e9440953a197462e1c2188998a73f010490083a0a73b14fc1e8939b88a2126299ac61326694e6633c869ea72f071c088851d0d9a125a9cac19b0ecd4e4e386873b01e94e460d084e0a71f06f40c0538d80661584158938b80d61c4c0f65389809e00d4035921d07454e1e0a9869309b94e0605280a700554d2e37d934aa6cf07344235323839616fa988c5650b9d0b3e31f8107059d4c3e1a8821b26451e4e3c28792a4cf1e44408523b8ebe1d428c7c4e909ce2f8a8afc6610cca450278ec16102c63c728aec11b0931038607280e1036527061b881470365))) (q (q (ReplayFast.packedGroup 6 0x38d268cd4991c4a10246ef8469291234642b08039074e00e42b094991c4a181428785110f661ebc3af882d03de18d41208697292236eaa58d4991c4a527c2208443101551c61589470a8cf1454289949f08fe37dc94f8d4703a611ac70883930e1a013c628473d99b200dca5d8e2528ce1cf43d791e52961519e06794b9006e143c28880f328ce055c6dd86ad0a0952eea5c85130a220e7491184571b0a031c153840901ea377c39e87af23c952e623d94b18812377a07cce4b01f200dca588cd881f352c407c54b787060d92a58c46b293238942328e11276b12f4405c50f0a222f5a07cccd902be11e44058ddf0aca35ac68c856105764ed407c480b88f2057c40591e51b0a1ecca5487411c4a033c0794d6b808e07c2429c23f10a511ae289851108d6389428a8d6b0802008c22b4d6b88d638942a1927c88d711ac651485d8a1e2f8a235d4b51ad611ac66c94b11c9608fc42e8e41296e1a642328a8ca96f11ac66c94b110ba1b6436886ae90bb11ac66c94b11c9652d46b5823f0b2a0e5442e8179296e1a5c2ac84030b7a377c41484690f624952a5bc50f0a22141242ece4b1b762174a5a8d6b047e01cc2ca850f0a22141420181571bbe00ec04a8737105648ca42ece4b296a35ac11f85950d2e100c6ef803b0ab62172a5ac5110a2a52ce04285ad080152c628885150b42101420384011bbe3904042803b08c635ac1d187b30ebe52c4a448d190ac6464aa58c23728e3522468c446b819e00dca388e4b080a101c6ef8e4108d6057c07994ad8e7a1ebc1d15471a8e24f3c6ef80eb0362067c0d38c51080639040be80c508ce02f44ab53cf806e033c1ca846b279e4952a38c15f1c82055c23694b102ba36ec0af8e410806377ca5691e5054e1ecc6c2873718a22024a388d6aa963143c28894af8d2e1412a56c5130a2200fc2af91e50f661ebc3a0882d01ea18d406380cf0c06117471254ab86260d72a54c5130a225252a53c31306b54cce05193328fdf1fbc3d5549fa93e143c2898ca318a202f44db40678ce6019aa4fc275293d4dae05185dd26d55296033808f29471cc439354a18d02499c942549f8362143c289819f0a2a2ef45f88431018a26daa4ec04f10ad526e37a837aa7b74f6c037548ba916328aa4cc5130a22525e06e8456a92b0e7491154938d5a52460bc8504a91f0aec0f6548ba91615541d287b30e56523aa46d48d1911523e2898515181e1c3c0358c89009e523694f8c68a917010401f8c6318ba52262b39330a90f173c2d0840ca90b1a4c0a98324a6331bbc33b9318a5ab018c96a54838dfe19c2a40c2f705bd51fe4f98588a5a7065c969525d8aa64972a3ec05903f9356603a8d589d6708dc759547ba8f60a941538e66a8f739b415d8e82a8f314ac2255477a3264f3603a859327991cce39e8732a8eb0a54a39c543046147fe39a91fea8e30c4c93051ef8d3247baa37c6dd0c0151b690f91eaa8d70adc12081eea8d3198424f5467857205748f054658d0e1362421c2371085518e12b936ea8c3155c8c9545f85761c92a1ed43d0511517603a8090a8b704a409081b2a8b3095c11754578b2647aaa2acf0d28a715d402781fca89f01d4a2754518ae601441dc544f8b260fba3d3c5730f4d513634486b0a89715d497d54498ae6162aa23c7630e2151160888492a2bb19448ae5443808207baa20c03900663962a1dc7630ead49362b1804103d90a0e141924d287632eaa1fc5610c0e07b4143943d8f021d52a1dcc3d1aea033462f82a3007a0dc41b7835b02ae03c4a0693b4a49b317c62c8c3d18e20a8c23d924ca8734b7ca1bc71f0f354d260db9348a49b158c020924ca603158c0209300a49b07b4066924ca8674ed407b53458ac601048c94aa38ac64e7a4f2d34503dd0a0e63c8c5f187a06740d28c7d18e231640bd80410ac60a74a1981ef0eaa1d743af873f05051d460f581d306e20dd43a84283819a0e3c4f2943515460c1c1418c6a95470dc423d8ae0850707ac0e9837106ea0dbc141832f15461d460fb81f50ea21c342c88071046550d606680f0a86708d41218c6b19be3292a18c5950b7950b61988a48908b1e94422542b824e0f8aa0ec1eb03a61b6c369837306ea1a6c3588aad0ed207dc56d540f8de60e029e7c7b30e8203ca569c15706b527961b8837306de2b44569832f13c930f661e8c5f06e20dcc9e1c28f05220064710c53703e130f60f0940d279e48a461e8d4519aa388402093c2a7ab16542dc53c385764f0a9e7cc3d1bb54f0e0f6846d019e493241ed3cf107948a61b9837124d130f61b8837324d230f28edc04f00d537d62348cc78cc618ca61ecc7d1a8a30f466384691be937e60f982169beb01041c781eb1822013c9f48816987b31f415d8c3c9adb033c07a4c3d808207ac3928d451ada30f40278d0e9adb1d743d8846b074d3576122919290a716544294d59897a0fc26a4c03323261d543ae87570f6a1ca48df93f299170dd41b791fd04ed32168ed85b88f4f0144914471d8b724fdc41541eb83d6322ca1687a71bea155c8c98757237e1c7460ec573240d1c7664587a7285a37d42ab8c1d23261d7439a872927aa30c46429225017a002c03441eb83d6322ca1687a71bea155c60e93d5194a37e438e8c5299ff1d7439493c283d707ac2048c8b285a1e9c6fa8557183a0dc41ba836f23fa) (ReplayFast.packedGroup 6 0x52dc1ad8697062618d41528d889aef368407c86d10dbe19b433182b10ed534de07c85531bca0e941078d4b18ae29560279410888b110ca4c80f90aa209146bb8d371a0608546cb93310cc615a452a84449aef091c12285930e7a0f9c22180f91aee103c07c85f90aa2143c28985110a2a369c6788cfd02f24a7c2828ce10d2e15d42db93070b11369e022891a9aef154420c944f0f8646fc60e4d31805e00e460d87c9005a246e2b481f08e7b110c1f384090e7a1f24a44891a998b0b04a25491b8a1e1444a498cc51236526468380f90aa633c41d287af08d218144168d310c660d343174d318cc2198c686812719d934ae2ba85889237090466280f90aa60e943d7882d01f2246c69581790d5a52da695c7ab237e144c28a8d31276636ac94f8d2b0aea497a698c661024e36d248dc0f90aa652646988daf1236362a698c50f0a22524a662c4090a1e14446628cf70482524c6d34cc583c233123e4c03b005e30ba39ec3e708861cf4a44840929321f22667c5a304613316a448cf68e7b526439e4cc18aae4fda39ec03901f2155c39e8cb1a4020e9239ec03901f2155c0e8873d0812372c6e88e251aee0e4c03a80d50c160a9465187550f021c343a982890b22166c1828d57109a34c40278c2e980b15d42b98a9199c24a7c67e473da952102439e94890f93143c67b8d0708d22a1a39ec40901f2155c01c91930eb620b43ae87b129521b4436f873d0cda0e943e4491b8c0a0ac46fa47c98aae144c2888dd11b2218141588663152218ca39ec5570072464c3ae87b10e52084c1d28c2f23b634c2222ce011b9630ec1ca8469102d110e1f380f9198a110c2228cbf0aaa00ec1d287a90f6a1064a288c14888b0e4c07c8df70dc61b4428a84190812337430085510b2617e4a27891b0f861f248df874d176a186c2c34443998a0f9c07c8cc108861cf465f844508123372222c5150a264a7c6588c15009e00bc3a18cc903a601d41c98df70aa2164c2228815240d111638684450ea51fa605e949c8887110c65f873d81f2305401d85550a2a144c660929f1962013c9fa4443982a03e437181b10da2067c2888409018a337430080bd0bf226fa1f3c0f90a2614542218cd3198a154c39e8cbf007611dc1d387b30e56333c1f38cc1253e32c48ed8c1487cf334c65f84770aa600ec1d387a9239a01d424d83e70cbb10641f643e79bee11dc2a9803b074e1ebc41687a90f6a0e4c60285130a0e144425e84bf19920e749118cb703ae181c6f786570cba1d4c2cb83e7101e1fa471a84810906015c1dc4e358a1e144c28a8bbc9bef144c28a85750ae632c494f8cc09bdf181c319829b054a32e410a8cac999f334c65f847701f21b4428786df199e19ac6a3c66117c11cf607c86d10a1e1b7c39e8ccf0cd6269e3308e4a8e7b269c66484bd0362067c288873d182a03148e0473d8362067c288851507ae330460a80c50e79269e1cb80750726144c2889223196e49f422b81d70a7e031c00f922f182a3304017841900a21c443db9450888706c4287819f0a2a110c20694991c6a39046fb8d4707ae03146f78deb134e30fa6f7c44308ca37ba6a3c6d10dbe351c9484def888638d425e8e411bde37dea4c86d10dbe19ac6fb850f1c9711c45f04df78a22386c2328df69c83110c2068e352932390472551c1817a265a725c0f90cc2386c23293b49c831954a4c80f90a1e144c25c812707ae144428a86631b36365423284bd08322ec271ac0f91c8238d433186611b2e049c7034e418da21b7c6a3866a9c6b526470084651c5f143c5f04d378a2614542ba85731a6e4a7c6f44e258a2614542ba85731c2334c494f8dc49073470441c4def8da21b7c6a3851117b534fe28985151a7e4a7c6f74df7897a2f6a221c4430821351e093866c8887526470f8e0b0362067c28a8df71bb201142b283b11a8e38bc1eb80c50885351e22f8d469bef0e7c2064ddf8a2614542ba85731b77350c94f8df29b0b168c2e74d478362143c0cf80c526fa312a221cc4b088637ca66cc0392325328e2ab803903dd314606d8294934b158ca214443817a106422189a0901701642bb83b88e87144c288845724fa007c29f922e8e2b1c54235c7c5289d110e28985110a2a268c21f89a480a7014c38643b58fce1d0a07cc0f9076a377c2ad85130a22328c4058dbb088638941ce92232932115c6c28cd9018e0a9c9244443a93e110c62880f9076a377c2ad846b1c22164c1c985130a2a00d441987a9239a0fbc20c8df7253e351c0e9804f0e1936ee651846b1c22143c28a83e91765328e07c83b51bbe156c2358e110b26527c23d8cd92932389421f8c51006a20cc3d487b3239a1cac1f8800b00d50ed637180f90b621b4430083b51c4a527c651843f1b3f06c4287819f0a2a2ecc5ef8431018a26ba651c3b51c4a11ac70886d10a1e1b7c2888515101611b422f8cd91c6a049c336929107ae37dc20c8bc2876b11ac70885130a22115c93e801f0a7e48bc6fb8d9f0a22144c22b801f24fa14fc9178df7293233641cb92231b0a033430381d701f215642358e110b260e4ca4f87c90f8a1d341da8ca300ea00dc38a4d9f883203e4a278ca281f303e46514d198abe492239ec0bd0832269207cc46b1c2201d472580f91c821cf4a4c8e25296210246ef84691a3200ec2af83a728e21ea46cf812728ce)) (q (ReplayFast.packedGroup 6 0x3346048d3b0c2a0ed269ecc1f006634f2693d3e703d930262898511018e033c22e8d3a980b144c28886050c0e34ec91183b48ae300f4a47421188da18ca025c5750ae6307c025849b035a067c0988c091b7e0aec10a8c04809715cc2ba8d3f1b12372c2b985751a7e084471280351812301c2b885230a52141c23d82a7074e1ea43d987db0e821cac1da94a91a76033c02543b58a2614546d540f38f521ecc3ed87410e56012e224844b01e604ec037806b036a013402583b5090908462b98575042235046934dbf8ae615d461a4d4198120ac41598dbe8423372c2b68d25181215cc2ba82bb04223012604c5730aea15b46a08d3f181238946928d3504263622692c5130a2a0f5c1e64211842234d2604cdd908f637642b985750a46144c28a8c09253e4a8c69294a9254e34ea604cdd9007e148c6c485730aea0e9c3d9875f1a6a07b41088c04980f144c28a8c09253e301a6ecc5730aea350469f8d891b97049c2224dbf98ba30126a0c49b1a8136d602294209b5f1eb490585b69b5735e494f8d249a77144c28a8d3b253e37aa6cac0eb2501362694085750ae603ac61ac0911aed307e2898515186a4a7c60f4d418ae615d436886df0cd6350469f4d278a2614546ca929f1a4d35de289851529191c4e01987129acb46cc3914d5f98ba355e0488c629aa3013c2c586b903f9301628985151809352e39587be99ff00cc027938a995f01046574cdda9163202669c8150b0d31be63794b5191d32fe1eb83b0996b07542a893e498bb11140488c5c98d3036c977933098bb4cc42a78569041e32046348c0f10a7013c3e4d4111065118e70a84bd1c5111160488c5c888709d42e743e78aaa11dc1d087af0f5620b48df91ca8123144428a83e70122110c2d084050802005c22287c908c6522460d4463817a118a414c1630129118e28a840501f2144c2a9948919ee0e943d487b30f561ed439591bf27e601a467e804f253e3382222d3551959110e1f380f9088a118c41494b5196a15442018cbf0076110a414c46307ce52d465a844519a6214c414873510123052231c44501220f9c23180f9296a339c2ca823f0aa247ac41487351012306a3b4c4e917ad118e07c84450aa20f9ca5a8da72932337467f80f907ce11146d384630ed2154401d83a50f5646fc33093be99bb52642958d4b0c0a154401d83a50f5a482ca5a8d5f047e47aa3b4d499296a1da46a5860519ba357a6a5d4990c0a37423b4d4990aa252d43b48cff9aae38946e881d5047e16541ca946c8ed352d466e8d650ed2049c3318d4c99bb00ec2a88443874a165411f80730076110a3b4c5510ed127ce4f9925e8ed352646af838f0a1e144423492550f5e20b431786970d3614140bc8d5088c7369c07c8551296a33743b48d671aae0e3ca4c8d5f08c649543d7882d0c0a1a6431747699b4e03e4a4c859503aa15443b4838f19fe377c70f84690c0a48d492a47698b2a08fc0ea85511ba238943b48dd899bb369c07c8551296a526466e8d571ba238946ec81d5047e16543b4c3950d3218143b44cdda96a352c3318cdc9a97165411f803b1a6f15448f683a499ff0e3c23b8853241a495266ec2151a99111607c85531a6e03e466e80911a3e11141d28da71bc9111668f87ab237e11142c582150cc63682048c3e701f202446a58cfe888b144c28a85750ae6111267fd4b5184600e462b8d3119fe51826b7c04f10a9352e1f380911a9603e42ca94b51846155c8f580390aae36aa6a5c3e7296a024465a94b50072308c6b780f91aee359c6a585570dc61b4430085f91b1216ec6d5c82b0ebe35726c4c50f0a2213a45fb4d7781f2155ca5a94991abe100c6ab8469273d352e01c85570a2214548c9875d0eb21cd4905809500e210042c891ea998b09dc10982669847091411b8d6e812300e407c855707ce52d428885150b4210142008071012208dc65a8d57074a1ecc39b8cc502ae023c05e8c22998b144428a85a108023306011801701fd024601c80f90aae33043d983a50121330601c8cc101f1024628883e70a2a16842008071080a00e407c855723fe389401c8557012233149f39192998b143c28a8a8588622a124dfc241056e328a4dcc4191015110e287851108851cf62a8920688871ecc3d68737241602542de8157295d0f9e221873d07ce3314a4c80f90dc606c43688513033e144430080c51a9635dc70085f9017a26c44df843f137135de03a855128ae4ce49124d4b8aa2143c2898c3b187e01d42c985f928ae20848e683f117be10fc5f84cc5998a34de0178c56998b315c6988e1500ea0e4c07c8cc50f521ecc39b875f28c2347c0218d77018e036c38681d71b11331662b8e1501f234c403a8393035a1b7c66291b31a6e347c0218215041e368416f8d4b03a6512c38682c1018e362471082929a6f34c403a839303a2155c3869193018e1d7439a8d77008a0e946f24cc58eaa34dc6988043042a083c6d08d4b03a636ac06380db0e3636243b28cc49b571cb46bbc0ff02ae025269bd4611a3d34c6289851500a2013c222cdfd253e352a1f3c73d07ce110c07c86d10dbe11146988dbf0482347c10a8da10cda0ab46b84d31a93238a469881b10a1e067c0bc8d371b4e347c6bb81271c76315c062845f26f934de714860501f237942a98d371a3e08dc6b783a508d21ebc4168d770706) (q (ReplayFast.packedGroup 6 0xcb44fd551d89360f8aa8dc13926915466095812f022212e2a8bcf91048a41f2a8acf9321c208dc83f55138dca1b8ca88c0e108ad543e0e580c4aa1b4094234901ca93b158ca4e550b8aae4f9aa84c6f507012d0e31d8b429963158c65855078c7a0b2aa82c1db03b2085aa81c6f50bf5540637a85fb106a4b029f3c23727cd53fe11b909aa9fb06640d480c4890318ec24054fb8cee04ec27484c6a9f306840d48087235953ae27e841492e3264c1a78970a3bf477c8ae405980b207fa976d2ed26414a26944854ca8870cd419b8a0aa54b510c6ec4b3395e20b9c5994afd864a31424c8c6e50dc653ac952820c930712b457e497d81ce116a4b7c96f12fa26424b7c98305d60ba44b7498393061daaa7bc9730c46267a4a8d4f706860d244a854f792ba0d044bd437d836e0d041be406587820192a46c6d70dba5232a7ac5410a8e17c2a79c57907a953c67e782a720c953be3798b7aa9db0a947fc437d8de60df2687c55d1a1d53ae02f94d8a9d30d3c5c152018af20f323c3d2010f0d539e7fd82a721f152bea5e94ae93ff0cac1a0834313fd2ce61758b388a93036c2a44b438c7a2d0a2a4c549270153962ad8856a9c70d041a18a368a93152414954d98dca1b5c37186cf29b1484637286e329ae524c908431581c60c5414754e180ba0f42a6fc5a7045d53761ee83e3095a0f52a6dc0810365536693d820ca5db46a49cc52eba70e4bac97654d78b4e08b2390c72128a553561a092408f9b1f343d15203821e0bdc90154d3889a185aa68c53f0a8617c2a67c1990929533628185cb1ab527464e889cf065e291a4e8c34106562742a65c1790d5d53262ce85cea98f076c0ef82da90231fe440845e78bd6179aa62c4ff2595530e1a789d2a98329e4540849d14ed52fe10180648ce30c0c36786dd096e19c2a5ec39d07321242a5dc1df073a18542a648b9916e22e42a648b3916222cc2a654b9854e417aa58c1f3059d52be08c8496a943052422d549f89ee137aa49c07d045d523e93884e0975b2eb45cb862915fd523627081a10931522e316876aa903188c3108aa6a5af052427c84de89f713ec96b547d862608b2a20c509288151e6011801f016d51c60e6934aa8db041c24154678d5a4d9aa2bcf0b054a3c42a20c36b29410bd617a866c9b9751046e5544380a24eec6a5cd4b00d1510615382bb20c53b1674a82a51d8950fe0d082e0a87b01a4388c6730e213f1626f84d9029a49c26e5cdcb1f9937666ec8fc4a8674a7c1ee54218ae64cba9cfc051273e33e29edc03327b5506e0a9814b08b5046e08d82dea82300cc01c8e64a7ef29d421889629963010465853f58aee51f29d9c0e327654fce6b29452a7cf00e48ff93fa8e9704ec3a592d882db181ca1e416b82d6061c0b64f75854a3dd282ec2bb08f627924bec97d05ce25c27e2cfc5054e41729f2c4f70d5d4f660a98326a43b487403753bf8aea514c422c6b90b110df61be88450cd14ed60a9814906c54ece18a829494c31c8c0344a5b94b629841728a7094b70b9c1758a5aa73f49ac034539d949a2a343118a8aa737038422e539784020b7a04bc20124f9024e04b800301254e2e3d891c084c7098c2f84a69a7160d0c1958a68a717298c19b8a72a6fb18b43148aa0a6c3037c14953158c0e03341445307a8fe0e9204ac0f7002202520f4c55d03d10b3628582cc9c6b192471a4cc78aa6331a977c2a5287d47ae2a891ea9a1f0abc68752df8d264d8242cc2a710b14b3623983a293cb158c4f24d5d80723572602c03d18094a9e01d83a6983b154460e51d18ab64742900c36d27b134ce11e8d32898b139c26245dd8ac64802111c23f0445045e08b85dca5470d1496152918066518293ec10f2901497e0209440a4ab19249cd524989524e5a91ac1b725bd48be27b92cca447071c98a4847871e495240bc38f102d07260e48846a40f03ac62e520180820e9219ec33d240223cc1978898a4030cc41a4888a867b23a4481833d111947b60ef81dd23970d741b28147064d47062aa8832844701cc2ca82229c97010c720c17901fd38d62a58549023200ac1e284969c5f035c07f4e2987f202bc2154e2582921372710c1c10a35385603083ce9c2306840cc817c9bef007c08a939c9beb16942004df380ba06ca2eec20705bd107e05185dd083d37be0668c1e9bbf15d40fe4dd9854a0aec7f94dcb854a0aec7fb4dc5a66a0a526dfc515015606ca6d5c8010fbd3656566809b138d179e2f3854c9b1313cc1fa8b1b9636147c0cb819b09be1b5c3b349e5808227926adc6cf0dae1aba69fc6f70cd534f60df838c87cf198c15883e69a6b181c1434c3585760a9c6754c1f807a50ca604c0911901301e6ca8090980b0abc0f649a986260d8a3a1c4bd28f2356232bc0310e1d0ed630080bd083217e44d440f381e634d41da820f152103ce3a18d3b076a2a4462e846d0e8634ec1cc8c05076a2a4462e8c09183e00c4603850f0a26141c1ca8c350caa198432b8d3f09720f5c69e80f3102d30d636886df1c5e0c0c3364a918a26145454843b5876a30d26a0c3570d6534f628985151c210ed660f80331a7a0ed42368d3a907f506c1e743b59812144c288839d2446115c93e83b5003e14fc1528479287e11ec9178df3057e371469a820d081235dc12882571bfa20fc6ad4d3d98120aec69e4c09819e) (ReplayFast.packedGroup 6 0x26fc23b83e709da13bc6d695c31b3136762848d0b1c5a26fc23b83e709da13bc6d98d9d2b871a5c0ab94b6ab77121c29b853308aa49c400f83f507a904f6ada85370a9e143409e95bb007656fc92583a50f521eac3da91cd0fa24f14ad084330bf257142b38d0519f63404ae18d0aab8b389c6fd8e131c72570e265848708a91c66ad887190f5e0e82addd5b5027a56eaae0c4f317a156fe28584730cc20e84adec7ef093d56ee29b854f0a1a31842b38ca70bf210cc3e787d10f6a1eac9e291e5074211cc23495b8827b56d40f0856b027a153c02083a50f5246cc8e685350a1a14242038c8d07da002c038807b18da08bc12b82511bbe319a09ec54f00820e9409e87a9017a4734ad084071871568628685092b4156e66488c5b190e4eb464b55b7857632baadac54f189e56d471f84770f5a02f465055b58a9e00d49258e230a6e129493f8cd708f60f62252c50d0a12132c70788330f5247341f6807519410f6628685090a162e3c5d88bcf17ae0ef425283d8ab5b1424ad6524b88d2492aad9d3ad1a15492e1d3924b2b6314242858605088d1eb628684350f5a0e826d5c5090a16181423295b11b56111aad8c5090d32119427655af803e49c2ad6c69909d956ae05e9598ab531f6c3f655a78a1a14242c983eaab4b1cac3ec53c58a1a142c9e255a3890e2e32ad0c07507d94a262fc8432844b0e5c1d59288827b14342ee87ad086901e68e48079044a04f4386559f8cce163aacec01f040e0a3aacdc59307e1566601780689237011c48d52278bc6489c9b7559788622c0aacad4d727d61d9a97cc06325f1564e0e3851aab231914336518da31a08324a6c94d05760a947f8558f9e720a947b852f98b020f425d6c64d092d2e5618d92f8929b3f0c153905a92674cd4148492f975a2376a458af50c462e52466c8cd1266253431488dc919b522c49786231199522e310948a8c1b184430686e6ab1b192437386110931562e2329080ab1311dc84ac4692129561e15d8c1eab0b11dc23d8fcaa35346a418747ad8fa61eb2ac1c1b506a202340b455818d120c9aabfc1b9068e0dfa92cc0a324b155f6238847502d51d1e3a3879d06f155ee32186410a9944d689a8469225155e617d92e0aaef0ef48f89575835210ba8ebd45d23ae513aab9c4a5077a0f82ab8c277298b02d42f794c4aadf1bdc357556d877a4e0a229cf0b054e3ca2037c6ad02f901b622984e0800301bc000806caad7168420055698afa1b9aab3d25302f95596208840d2ac715941d853f78ad20ec228ec701096a147270ac0fd01f60dd405681b3028a4b9229cc1db04cd07260e482690a712bce57d897308622bca29cc4ff0382147c36792dd1c42072496d85391c2a4fdaa62c42d24c2099a70ac4b309520dd40e0850f01f6047c07e81272a0a02b44e081b3028a00ac10194bf04ce3854930842ca7ef060c0be814706b9467e02e83ce86230bdc8cf41c989fe4b6c0e093f7260653140e486cb0a720c4496980c5030205f405291ed25c94fde27f92db257f4d9c13b51d983720dfa53fc10f025503c601e81ed23b203c22a2d3f714fd030e0dc92bf018514e61cd83970a8a14e42e7840aaab7556c2144e2189fe3882ab0d55f149629ac1a18a82aabf557c574834715fd557e19f834d16cd5576299853d0b9d385690092d5079a38541e7853d00ba27041188266aab70f4c02e8766a85b291ca168a56aab306d41a8808d0e954dce2cf85ce83130cb410d86f50bb255641298189031e4dcaaacc7770eea1e443cd830f030e4b02aabc1c7096a555638085beaaa7074402793d7a7ae079aaa8cba716c20d2450942638b4e098aa98c5632a6153be37894ee9bef19246fb52cd806a4b32aa7c0330e4935762ae8d5c89f71a1c27d411b8ca2046a92ac11524a950762ac941ca757033c9d55049a0922e92aa6d4e12685549612290449a5300e46945515aa965452824d52517213d6e7ad8245047e41227adcf5b04723cbaaa5d54d2a954b9e85192e71f6d5536123823d04863c9aaa5d53d1e5a08e47ac553d848a54f2a9dc5f92a2d4a1e9438a30aa6f41f47c8823721bd3d7ea9d8f5f2a6e08ec2348f349ebf090411a84691ebd55262348f8a995f158c657554788da3e52aa2cf25047640caa9dd53b046a09047ad521d88d211ec7e350f1a43a43c2aa1d5432a7d098e2bd8262aa87411411f8f2aaa83155c0288716aa7f41c47c1823721a954f611f8247208d547ea9e951ea43b4874827823f1e6d54f611f82451d0143c68788fb1046e427a9f1c07b27c5409623a847108be4092a9dd04904763cbaa9cc241046a3cfa86dcf8d20f208dc86d4e51846a3942a9bd04908d24132a9ac23b1d0154ce039815f011d501684a846d1f9540067fe846920014bfe0679404934b269497f85dcaa63156c2aa90a2aa5f155c2ae856322f154b623d846d224d54aea958e7308d239e2a95c47b08da3baa31ac6070c6954a63028634aa4f42042368fc2aa4b12745cd5343a68612e2a8dc32f2a35548e0db9500aa3f394411c8e4ea5cf08dc87b4eb39cca3acc74b521d84724b9a38bc0330e2e07b28c1d1ad026145de4198035243945ce8c1917708be45ca8c1c47308d2460a7a4c051009e3d224bec61512f934a603982371a512d2ea8f8a0114d60ce45a55521895a47e2a8fd51f068a0cbc532551f93aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8425084070f5a1edc6e984771c591ede2a995bf08e2375a250c5530a161edc33095bf18fe3724ad087c70fe612823d6c7210aa61fb46e98c970f5a02f462147ed880e16843908553027a143428495bf100e375c3f887d310021f7621984ed0be61efe34b85ce8f6f374c64b87c11c091c863f68c55081210143908c971c0a56843e187d119ea310a390c13d0fba1c843e787b5239a1edcad08c9b08f21efa3dbc50b1c1230e423c93bb1986379c0228cbe8e4304f43ee87df08f21c843e187b70f7e33d4609804507620f5c9e28c328f7f142c6068c5b2776011465f8c868e4314342848dad191a303462d83ed1b3a01140388c6d07620f5c64393c526de518c3df82510e42319a3efcc9b19ea31223eec13d11aa56c43ee87df0fa21f144008d171b5b33d4ad08c389a2f14346d648d58a1a142c46a8c911a2e321c9e287bb0f72200c3e987c51b5b10cc2f9928891ab142c46a95a11bfe30e467a87cf0f6a4eec68b8de691ab1f1c3e188030fa233d462485090a1613bc0af8c13008a0ec446a84ad17a133d62868dac98ab329c67a87ed1c7214342858c55017a10d43e787b50fb64eecad88dfb1c4e345e1eb95a299eb329c09e87ed1c72315428680bd086a1f3c3da91cd278a56846fd8e1307ae100c1d88e43008a11e466d47ed8a1a1fb467a84711c86100c6538e132b421f0c3e88d1699eb1fb428688070fe21f4c21a8cf5194d1fb620484050a1a1fb42388c9b1c1256843e187d1086a02f462447ed827a143440387ed0fe247343e98801086a10cc2f992892b4202f461c52898a1a142464d8c8d09da0fac34b85910b9d48ce3e987f0a36b38b470e88071b6756a4ad84cd199a211d47164ccd88e211e46664dad817a10d23e0c03b2b421f041d24da588e611ec2348da49b5317f43734da58a8616846ff8de71c0a4eb46614d9d8a1a14246d444f18a1a14242858beb077a2f0a1f3c6fb264504f609e84f107cd36662fc850d08661f643e887d70ebe208c40e954f0b1e162431185270b6d364e28695a70866363e3e887c29b0f178c68ec6ff0c01341637f86450cd531ce3eb881d0b1d201e285946889e3159427885f9194e15a468e803918e6055c4038c5499471d743948000900f02f428684350fb21cac39b95990016023a278cc7302ae15942b4854f0a1a14241d58433088e1f643ea875f100634146518ca71c8613c4277862d100d328e28485871946326a682c5091a3a3444651c69909e131ce2b285690a6e14342848c731a3a31842fc84330f9e1f543da91cd10064f14ad08cfb1a02100c6888dab0d3213c4ad68d0502be11c4ad98caa98e7159465183af194e17e42868c7308661f643af954f181931ce15d8c7318b5334e2b993c50cc21ed46694c73854a03fc06d8c72994715942a785870a1a328c3ae87d71a2f10d467ac0bd18a9328e2a785870aca201c15d82a519b61c646c349bf88465382403c0390e49161e28685f9048a10cc3ec87d10fae1d7c411881d242e16e42dd85270c46161a1f3c3e702791c6602291b487cf15a468b8ca10aca392428483ab075e0f9c0ab84471c7e1a6427888070ebe3572223c50909f213fc5ce43e7994200e472482450a1a0f9c2018e0f23ae02f462743e79942392428685091c7e10446d58e2307ce28341fa8a1087cf057c8d78cd6827b0f9c09e844718fe1c646d2856719ea377428689bf0eba1f5c67284348e331c642038dc88e33159c67a8ddd0a9e366435687cb0ebe31fc01c945f197a504c0bc87188feb090c9194447827a31fc2078ddd0a1a378c2fc84330f9e1f6439b91b30a6a30b44048d55010a08bc128825728a634ba1f3c13d1bba04f46eb85370a1a142428583e71bc6159c67a84471ba61984238849f0fea1fc43af87d3100210d427684ef0d2e1a740ab8da518fe023465182b10e3352dc6c744478a6e375c1f38de30ace33d42a7850d0a12142c6c98dcf0c0a119422387e30fba1f7c3af87d1100210d4277871918fe02348c94d939b3a103429b850d0a16364c9e28dc3090e32cc22a4d938a1a364a6d4c07b07d9367629b8dd70a1a11e465e93ad1b864f146c9c7b90fa6364c21a4d99ab4231fa6c9cc7f19cb02f46164719807231fa1f3c50d0bf236ac2198dcf0f9e1f543da8803278a56b46e1847908e232f49d68dd2827b14dc2a795b5027a0f9c38c803f1b2611dcadf83a10f5233943ed95b09b2714dc2a78e4319a22eecadf87cf0fa238b43da87ab278a0e846f88469275a387238cc3e70a6e153c9258719074a33963d487ab0f6a1f449e28bbb1c86389c6fd84771c72121c22a840b8a1a142c2058cb387ea2eba5ddc50d25111c6628584730cc256f41d343e78ace153c28685091b261ea43da91cd278a0f9c1f295a107da000c038807b0e32321c2a7924b2b7e325c64885370a6a4eb42438455258a08c4adb8cb28e3314342a785671b261ea43da93c52b7e14d4284850b1a1633ec38c8ce5090e08c411792c5085a2eea6c9c5dd074211dc68843e78ace14246cc8cfb1be2177423b83e70f5e364c40184ed09de1a5c34e8157296e36a26ccc54f2b7e159c6cc8d9d192e56ec38c80412496324238cd5890e3234126cec54f2b7e14dc6808e050082492c6ff93ad2b6e330a6ccc54f2b7e159c01d924b074a1ecc3d7875f100636746cc95bb081936662848d051c3a) (ReplayFast.packedGroup 6 0x161e0e395550b7e1b3436786fb092e55d42524519877e17ac21744ed87b60e8428485870a321c04276458787b60e842c387ad838e16fa2c3c3db09fa142438083ea89db1bec1f544a58a1a14241ec8bb087b714241ed8b9c887311cc6ee43db874204f4284850d178613c42858beb126e0e74714843902320eb41ed4439975a47c436e86490852102e1fb854c8743142428584390742102c5f544339c4611a423684ec87430e8400187ad0b0e1294219842908561b5c0d184e0894b1eb41d084a508520e843d684a50fa213dc3e144a58b0e1eec00183d71bba313c2af8477094a38fa3e1c5870f5a1eec21c813d0a161f0c5fa862d16251f0e1ce844d0956179c4a086211289161e3d68439074204f428587d50f9e0e743ec858717ea25143e145878f76000c09e84f70b0d1f6628587670852068c243922f17e91f3e3d683a108721f543e784f7174d1f563dd84390a1618b43ea8b128faf1b54365866c8fab1eec3108439095e2e923e8c42908561b5c57747cf89b2136c36b8b0e8f5b143421c850b177a1eec3d68bcd0c4212bc5e547c7a79a485a3e0c15325ed1eb621c8003027a13dc286850b0f5a2ef23ddc13d074210e43e08b910a1a14245d9892317ae24941de87bb291a1f0e22685e68f8310e42858bd08873555c25984a9087213cc284850b17da13f43dfcbcf0c422fba21cc4a908720e8458d84a9000604f4286850b0f7d0f66286850907b11eee2148767090e0f240d184e10f6f1a2c347854c8e6f178c3b343a18742000c09e850d0a161cdc1fa87b7177a1eec5df84b10f7f161c5d747bb8e6e0fd428587b70a1a2ebc285850d177a18849858bc08f6f1cdc1fa83a1000604f425487ad895a14342c38bb28e6f10e425483a10872000c09e8509095a161c5eb4721815610ba2c3ce3f08ee11e4276cddd19ae128602283b08873142c284843917da2f3c284850b17d618849858bee887314242858beb09622e621d0c5090a160e8421c8beb09fa2f3c5f78621093f555c5f644398a1a142c27983f5177910ce1eb8c4f1bba388c01a855f24950e861d085090952102e2568b9c87d72e3c5d08621173d0e8600183eb0996143427983f507422eca1f5c003080637721eccbc50c422f1a1d0c4691c45000e1ec8003074231fc1ec8003074217e428683eb1b92569c3e187d119ca10e21f5c3d900060e842fc850d08661f643eb8737103a30b44048d550b5a021439e857528b234ba1ecc40b07d60f64001813d07ae0ec42018047093e17e42a98d930b0e340224fc553181a3664630440b893e12841f583d907ae000c2a9813d07623124023840a89430fac1ec83d7000617e42a9813d0a1a12846cc84330faa200cad68479076201140238caa89430fac1ec83d7027a128423c83b1008a304a250c0030bf21a64ad68803104e16ec48d8c19048a303224fc0030742375c00186990bf2154c28684330fa21f5c411881d23cd0fae00183a10bf214341f584ed1b850fae00185f90aa6143421987cf0f6a4f146198d99123633ea1ecc003074217e428683d91b26127c1f584a109db4f143dc87d3086512866e184031bcd127e2fc850d08661f3c3ea87b510064f14ad684711bd90fae2a98e2d19a637c21ecc003074217e4286850b07b213b41f584a11b5638643308471086648cc24f44ed8a16374c6e7866108be36cc24f43eb87b2000c2fc8d9307d6100c70243eb800617e46c983eb08be100c6ff43eb8cc2000c2fc855307d6201a250ce2d1c3a117c8da43d9800617e42a9850d07b2198463984328817366468843eb8fe6206c2c743d9992e0f6462180030742374c2fc8cf51b261f54702880307d6100c71643eb999a56b21ecc0030742374c1cc85f90aa604f4286850b008a03741d88c431b2610cc6cc8e050fb2325c6858737101202f40ec8d630b5a021401583c5078208bc13589a28743154c5dd87d10f561efc91b40038aa61c840018de32b7e38e41d0847708f611a47218cdb1c4e0f642438dfb278a1ed43d483a50076329a1ecc0dd0a16115c27984f717362fd425b862117e50e862a98de32b7e38e428583a10f521ed43ed93c52b6237ec713848707b2570420543d98a12142c5e7400389421c842a9850d0a1213b420683d907d61edc3d693c50f721ed43e287a9074a000c01d83ed19191ede2a984690f6e126c28683b3090e1eec2f984330fa21eac1d287bf906600ec60647bb8aa611a43db847b027a1eec3e08c5b2b7203742a1845709ee173a3ddc47b027a369466185cf01ba13dc22b47b799221f046ff43d98e4213b41ec83eb98fe3724ad087c30fa233d461643d98e4213b420684a10aa604f428685090a160e843d487ab0f6a47343ed87d1278a56c421985f30f5a1edc6468c9107d6121c2c883d917a213d42e747b787421eac3e887a9239a36b23d6cc870f82379a276c4a10e421eb43db855307421eac3e884070fbe14342a983a10f561f4421985f30f5e200c2d0813d0a121efc27647b78e4212843d684070b4204f4286850b18fe375c3db8dc3185a33d43e787db2b62373c2438cb307b11ede2868509278a1eec3dc88030fa61f723d6c4070f5a375c2328dcf08f232f406e8c7f0a1a142c67284350f9e1ed49e28dc3090e4eb422b853f07ea268c5de81cb018a01741ea47ad8aa611dc64d803b074a1eac3e887de8943)) (q (ReplayFast.packedGroup 6 0x1d0470193ed1ac250c48db8d328e8307e423d8ccb08ee38ac2348e1701ba392c6d882470b6235146bf83a70c0e0e3c2c9941c874f0a9415083a71a1107e62ad838f06e20dcc1ba81f91ac24fac7018593192a00ec42380750f521ecc3a087ed19961fc415382b91afe36c4148854328f91fc62c981eb03f635fc6a28d6d1c2d07ee3c081d30c0e03343a9870d03f634d23f6c1eb03a648a46bf86070fbd1f962a1845a874f392c6d841f983f235fc303855b0fca0e9c01a8c408fcb16542ad838f03d6074c3d487df8ea615d471841f98b2a156c1cf838f03d6074c9148d45187a332c70b803b00e6211c06786050f521c348e4875303f2088a3eec27b21f11f662899336891f123c1ea47d581ae03fc08f92a88f9f1584a3547c78dde04ec27493488f87138c9b347bf845601f4a6d44cd899a1152141c55d05051eeea9690008e673cf411a8f668d7f1034ab584148b0f091c7954539a97a12540d980dd27010a0e01c82450f8d09fe0ee853884fb3d6c8739089046e3e720ffc1ff19e609f435f8c7d282a00e413f8cbb0b0e35d415d82828b0f07ac1b982a30b0e1ccc522427f83fe33cc63e8039282a1afc13e81eb03a60dc41b992691aea161c39988a1148a09fc6ed8c2b009e511ca25473383a60a0413d81f5113a4f5a2c3c37306ea28e413d8a3a850b06ac0ce813085070dcc1b88d2d1b9a0e540ff8cf303d630f401c9415019e554c615427d83fe09f41418587197633cc1b882bb148d09f614281ff19e607ac0e9837106e60dd435f8a3d114a07d463e9415007249a45238d7504fa1c343aa940d23251afe2c38c7c850b0dc41b98a590b0e30f41428d748b0f07fc679824527e2337c6f0428586e60dc40ff8cf3054a2b420ffc1eb1bb615d435f8d75042a36341608c2b009e07fc3b2858703a60dcc63e9427282a1ccc142871b072622846e3821b27da354a142c1eb1bb61afc6ba82151b1a09fc14286630aa60a1a399c1eb1bb61afc6ba82151b1a0b041b886d306e61b84336866316551b1e14f815d13cd1afe35f82151b19161e10a81eb0db60dc4369837306ea0dbc6c685870d7e35d41608ab114760cb46d18d2129120d74a65835a8d7f07ac1b883731a5a30f49148dcd282a32ec1ca80cf08da00dc1598c2b03a6013c9c945879b1a07ac0d58371033a0dcc1ba8aaf058235d4914812a8a3715746428d5c8a1b0dc41b9828e850f15d4160858b102a46cc3c081ff001a0a1a285d3391a7111362268d1309eb481c10a928089e30754039870c893f011c9fb40f58e6603d2226cc4b193a15842268e0b296a359c249c0bd27cd113e5728832889b158464e80750726124c01c844f03a2464c3aa870d089a0242249c5130a2a013c0288dba889f113c6b382371939113ea5a8e0b0926127c64e824500ea39142d182bb007a1134227856103a24f84a5a8e0b07261e0438684f1109a350c0278c4a89e30c1418982891b0113b62b0883d2a51127e0488c9c892736dc1208c9c889b033c066844c889f181c302844d9b0252a470f4447819e11b4302844a88731fe43f244339ca60a94727440b895a495a0a8c15108650ffe08883fd837604b20e5c1cb0a350f6e21483db0ecd0fae27a930887b30fd420743a182a61a4c191439d860207141c6418b8bd60f24217400380060e84ac983d909e6000a09ec6cf0d9a55da001c3a10006102c1fe83ff0316142c21c813d07fe0e8428583ea827b0ffc1ec83a1027a142c1ce844707fe062c2858438888f2f4422689230925102e1d083ff0316102c22343eb87d62f42223c50b07c210e61de8bd0881710e409e83a107b20ffc205818b0006111c719847519ad111e1fa83970a16011406e84470fa20ef41e0893500561edc1fd444781ba011427c80fe8873000c21c83a1000638ca205c3ff03160e841df83e087ff143400183a107b2102c1ff8bb31c66313c70784711c7e102465084f71c9202f40178bcd1b2616cc8eb443988be388a1ffc50d07fe2eca219c14d00550ffe205850d123224542858bbd03160f641d08003027a38cc1f0845f078a0f0c711844f089a132c2a683ff005601146668cd088170e841f1818a87fb10e4719418b8a1a2e1c1ec83a1000604f4363850703161afc205839d086611344838b910bce124c24683c90f6e15341fe842d0ece2ae40d181af0156137c3738999093e2e8c223922f174e18845d2870316c25544a8091d90b621e6c2d78775264d127e28386850dfe2e9c3108ba48927179c214842f07fa06a45d6854c8867142c5cd440b8a16102c001813d08662f42205c3d907420fac20586dd0dae10849c88494881704441d083eb07b2125436a91ab07b7068c21184e087b30e8428685090a160f6c1ec8beb17860fac2788b9c87d7124c24881a90dba10ba1ecc5090a160f6424f850b0a1213b43df83d989da0f6c1d08003027a0fac2c3840b07b20ef421944a5838e1482205d5550c8a533a1f5c40b07420f6c24a81992aaa12442768509094a0ef41f5440b8742143428486cd0dba16fc0cd840b0ece2ec2205c3a107b61b342df819909260e6432686450c9213b409e8509094a248420544ed87421eea1edc5090a160f6c27687c30f9e4c345f747cf87b6142c28487c309da4acc3808bed0c422f3a3e1c3a107b613b42c383bd0f86555c25247c387420f6c3ddc6fb0f59) (q (ReplayFast.packedGroup 6 0x9b449e826b124132cea5b8cabab020d6a653c6ef2afd2f1637c935892430cf443e833d117a09fc460c43112290cbe438886f065e219a41ad503106a526a198c33111450cf645e826b067922d645a8887065e228a45ac32d068a222a454c1b92a11213e4538903067623a219ec92103be213c36581dd03b622f4367826703460c9c38087090df609b413f8bc5067a23040ec853b0a8e07742e79515115210c445a4bc589fe466a490c1c903be213c36581dd03b622f4367826703460c9c38486fb06c1230644288750c42220a427c8bd2566213a3e3c921112222ac47c8931011a1f1a427c1c704fe09b429d80250a8e006c9a5851f09e60ec4200853b0a8e2f1213fc0b50bde09fa21cc439109d22f645e930b118132862e586f9299a180264ec2371d4d2b9e83d82a52215230e1818216917f1bb457348bd918622f431688be98ff054c63f4c9b872e070c07e93810189325e10d85d9252e17ea64ac28b064d304e24392d497df051c60983250c262fba648c3970dfe430a5c6c5271b5d2cd62ba85570b150cde5c78b4f172e2e3419b8b34991b11cc22f916e97f7139c2758bfa990f06dc0da898c98ff077c0ee8693064d30b60db81b510e124264848343068228a2484cb11069227ba31fc21b04f643221ccc63f18590e5e1cc83972aae242263ec6ff0cd931cea8f8eb298cf1b5c3594c618e061bfc13b4c5b86ce04eca1c4c558e8a0592428c09b10a2560a627c3531a7923360e286fd06aa0e321cbc39912120e5c4664c4b8df6147a624d14708d2456a621c6d50d6531062d88600830f061c8d44c3980a250f2408c71100d50e6e31d8811109d0e5e1cb839b09fa1032619d5392a8930b621f946c87330e5c1cc83dc98573e642348fa6983307c410b4c1386a62e62606c3832a292fbe365829305e634f25f6c1f324b12fae1a487c6914311cc45043a389461fbc1d147ed86061fb25e7d3cb23b1059e0db813b02cd2f1e2b192a6978b173c2074bc1811a4d225dfc24520f12eee44e8f969737191c16d4b99828e0c7a3e5c0cf01e1014e03b80528027004c3e583f2970f074401c807526552cae15290fe8e3b00cc2ae871c8aef29548e040598aee016258dc66d161f1b5435841938676064a577c35907392b9e2d9939895cb06fc1ac927295a7395c7288e4e8883418414d906c8207040c220848295a313f428ec1c70a392ac68c0846922e92abe2f18428955b09b41174a59856e417a255c4ab1a09291e0dd89c0947b405c15d907e89ab0adc15c82a11f79116e37384d508b528ee35386a10dcd28e6351955c93ff0cc49cc4083810610024f9c59d0b3e1b9a4f2cfc9054a3fd24d1c34512b925063658616926b132c282492581ce4772099d52f2a6204ca48cc7570a4e4fe246dc663213923563319186914b1bf4a2648a188be449a44ec47308d23e92421c5ab0645114601d83a4853f3f3414f9062822b0e641e18115092a11442a6483d807620a62aa8575260d209e330906e88c311849d548238bc653ca055c0ab0e6d206e0888645095e1252403c50308290a1e303829b050d200e4f991c08f27071453f4337866e09ec9428793164120062ba8ce88ff3160410991f504191fce04285ad045d116e306845a8fe30a9415b82bb1fdd1fb625b812e8fbf119c24147cf838e043c17b81308e97191cabc474189d21d2a1cec70307390c1e8ef91f483f308ac057959480e732540fc8e370f9e34243f68039048a0c1c6b08073278e1f3c68481f91aba38da183c1f91c6e1f3c6848245007215743ef87ed060e36c41b8837506de4fac701835d00ea1a5c99d41f983f207fc3a08561060e36c466f8d6106ea0dbc9d385cb04ee325405c93e68fdb0c1c6d8837106de2b4a3efc37106ea16542c98d6127d6380a3a8d3b913fe510c4fc4307860e332c15c87510db60ca436986b10d6607e420481fe8f9f07e448d81fe8ea30c1c665832906e206740d2836f277a3252183c1f903fe0c1c3a0c91b1a110c1e1b8837324d235fc14e83290db61b4c1b783071c561acc34e86c795ce2bc41968a56860f07e40ff856106e20dcc9348d7f0c0e0a7419486db0da60dd42048e370d62325434d8ae700721f3c3a088db15b62ab414087550ebe1d446b0423380ea20a20fcc233199632540fc8e37073e06740d287df1b6205ec183815d1afe351480d82b913dd0c1e0fc8e3704661f7c6d88cdf1ac20c1c36347df86e206740d2836f06b601bc1ae46c78466332c64a8371033a06946d8817b0d8d08ce0fc8e372912342464a87ed1b6207e471b823319be3582119c56300821f3c3ae87b10fbe38ac3aa91c9048208cc6bf81f91c6e0c1c92884071c051fb61198d7f054a01042b181f91c6e0dc41b78cdf1ac208dc0f7875d0f621f7c71586ad0fda11eca058cca8fdb07e471b82331afe0a9466f8d61046e27923efc477254d08ce6a28e17073e30f41b8837306ea49a4148828f1996150c0118233108635823a0cd33053a47243aa9216874f06ac0ce8215026107e61b8837503f211a423d84771c2e332c7158d4501ba35fc1d387411a121f7c6b093eb1c060a0c64a47df8e82342402081f908f6332c23b8e2b08d2385c06e8d451afe0e9c303855b071e07ac0e98595047207bc3ef87548e8332540fc847b199611dc71584691c2e03747258db10d3635146bf855b048e) (ReplayFast.packedGroup 6 0x2840ef81dd00264a4c19e825103b2034c04f8869065e01e204fc09f2606004a069c37704e202840ef81dd00264a4c19e886901a621ba050c09f267e061c0ef81dd00264a4c0ec80a1058a04fc45142c581420c3c1628187013e110c09d8509067a06d404d81df03ba004c949836d07d61c7c0ca82f10f361df43cb889f23b20de480186bd058221221f5c1df03b604041f5889f05b20b8c1bc87a30e9222aca6a889a87d7041c45681c709521482187c2c5013e004c37d830f08860fac4574443836a0cf404d81d903ba0234aa59364861f004c37d81df03ba4a4c1f588ec85e30cf404d836d03be076c38f81950f361df48ec83790d7a1bcc1718253173622dc47840a1867a02e405042c58172077c0ee8013252623a419e88a701a7086c069409f9162027c0ef81dd00264a4c19e821b11dd06262e58012830f077c0ee80132526248204fc09f116102ae19e80a184a209da04fc1df03ba004c94988ef015609c444a833901560cf413a88fd10ca24f495185d903121e6c33f867b0eea094c050809f030d0a061518fe2830f07740ec904703be432c0ed90a7039e437c75385750aae00cc3a685310e361d8c14092fa815702ac0698894827f172ca8a40d383be077419c90cb1eb2023443882f110da09ec43540ab83be07740099293067a09440ec8377116a01e6a8a85cb04ed004e19e81df03b2073c0ee8cbf00f2226442782c50156061c22184c90a3e23f447784bb061a086c66586790f36432c8238f590eea1e3c01c9333261e0c3c42f888f031e034c09f92ef07ea094c0fa90d90bb6004a264ccbf00f2110c0c3884f11320cf40ee84c904363d6427f888d011a21c227fc33d04360c343cd87750f1e4ccc9bc930f1126362444744c9830e02ac162889911d6222a0c3c53b0a8e061c2e782750a76151c0c385cf25b632fc47e84ff03ba0764427833d00f2132410d90470a8e061c86f85570a76173c96d85b103be432c44c8679199602ac27181cf0dde330c3cd879d0f1e1dbc9bc830f049a034c09f8039054a4bbc8cd81ed03ea4abc3aa88630e1913fe65f8079067a132410d884f0a76151c0c385cf25b6226447e86ef19861e6c3ba933312291326162853b0a8e13240c3c079109e07640ee9514815701e40ec81dd2a9601e43ca82c5030e02ac42781d909fe212e83d82371f1d13fe27f88ee8f2b0b140c380ab109e14ec2a381dd21c213262e792db11dd061e427889900f20cf40ec853b0a8e077410d8ccb208e437426490e10b9e10242f990d70ac6437c2ba947f0bb902ae162884f113201e465f833d03b20774055888d1116086caa586790dde27fc0c3931a815702ac162884f113201e465f833d10a223a410d8139261e1e5c3ca878f0e921dec4259583117e21c447f92b711c1214603c833d113248d43cd878f261e0b1442781df03b2110c65e9199118d132603c81d903ba552a055ccbf00f2226442782c510a20cf44468893111619dc10d9379028206243cb87950f1e225c3cc877b0f361324999830d07ca02ac4474851858a213c44c8079197e0cf40ec81dd10a223ec47686ef04364bb4a8d8245208d2146162884f113201e465f833d0cee04ec42888e904364c3c3cb87950f1e1d243cc877b1096560c26488bf10e20f9447f80ab11c34ccc47b48518276213c44c807903b2077437781b7269254f498c451f90a22252162c44300f20b1444c86ef03be077418f819706421b2c33a814718fe213c0ec830d2a961e7441d869f09c6147c44a869f10a313a449b42c583be077418f8135028e333463f884f113201e465f833d06da076c47d88e1111a1424274844310e230b404688511e8a0b147b54443909e01e40ec853b0a8e07742219514909f226403c8cbf03be07741a38351109e2e64446489980f232fc0ef81dd1206239c196834511e62e6444c48e780f20cf40ef81d903ba236447388f30436432c152904691cf54141718cbf12060cf40ef81dd063e051c44c81b706f21e6c63f89390a12333447383210cea3394442836d0606252c379863d101a176413a894899cb0cf403c8cbf03ba240c67288f3065a086c0ec904703be432c15288d899cb32fc48181b9067a026c03c836d03be076c0ee8c7f063e33340a38939026a239c44c8509068a02347a28f6b05820b14a1b837891bf237c66d88f08fbb0cac3ee4cc3a3b221f2198c79b0eea1e8c1b6809b03722124163c2c703290c3637791d9246a219a03cc89b197e229c45d8331061a221c66192350f361e3c3d18749036e226c03c88a318fe22bc92088aa861b32fc45d8331114e1bbc67288a319d20b8c1bd879b0f1e226c03cc67910c201e417b889e80f30cf40ef81d9039e076c0ee827b21964164857910d061a3adc10f81f5252200cc03c875499d3330c44d47dd85ca1f72672c1df03ba2e62198c8a703be07741988349063e051c4434cdb83be076c17c8b9a99af1f149f143318662229a669c63b101923ae27588ea99a300ec69c489189ca2242666c1df03b60774190831f0daa50fa665c33d03b6077410d833b214d32fe17e8cbf05fa330e0ef81d9232132fe91f88d0916f086c45b42f183be076c17882db05b21b340cc838c997b222c046886e997707149394921924232ec451834b111532ee1998335110d248644d88c70672222245ec1d903b6230a19ec33d117a)))) (q (q (ReplayFast.packedGroup 6 0x4c4c46741d9867a086c00983290efa1e5c0a0c2530d824c5a055c0ab013e21aa055c09f0036004c194833d015609cc0a0835311a6226c4638079119e3624468414184e6027c34b801311a6226c1b188890dda16cc63f8897119d02ae04f80ab11a217cc00d841700260ca496d8d8903b2229c44388af03721bbc1bf8beb09d219dc3d1879d26361e6441d92d1237a05020eccd8925b6178c010854103b2223447d813b09d2560c3a287f725a20f94185827a83b3004c34b83610e0a0ca40ef81dd03721bbc1bf879d107607dc449821f1782076409a8675064d07660ec869e843f1a5c009832909d61f1a0fbc1b90dde004c194870503b24c6444b889083b316c4907409f813e076438381f683b3027c139809f0036483c10f81d9013e004c19485b10b96110c1ae92db0cea31fc47e8945126e06e498d84e5124509ee480862111f1087e0ec8867013d07de36586f908850766009809f04e60d9437c93050035073e2df8f2a8283513c8dc9214813f004c05583890706027c62783590a76151c2e7814109621aec19e81df03b2073c0ed84ff113e228c43088bb04f6087c30e862b20ae3da4856910503ee48ec6ae409f80260e0c35d814103b221a41aa809f114632f43138f2a90d3004c1b183050a76151c2e7814110de13fe31384fe813f12c419e81df03b2086c44f827b013e415c362c2bb1fd90b1e16388128d0f1a1c9f243318d8a0cc235dc2bf02821aec19e82510026152c0ef853b0a8e076c2a081dd04ee336c1c188b909620b6c16c821b0daa068419388de82831aec2a581df0a76151c0ed854103ba0b8c43482bf17360b6c16c89470daa068419388df028222e2434c6bb10da22f419e854b03be076429d85470a82077447288b904f6086c1589042828305040098329067a086c43492390b621ddc15891c690db21b4437c33d0026094413b88a306aa230445d486d867a094413b86bb002614ec2a388690b9e0d544788ad111dd21a60ef81d903ba0ac414d8f290e27410c11f90648d771aec17195048e031c4c94846bb8c5222ac19e801304a209dc1c184b104360e240ec853b0a8e188c31386bb1e5613fc65e83550b9d1aee0098c4f06b223ca313c4b103be08dc2dfc2a51ed112c60ef81d903ba432415290448283004c194833d06da077c0ed81dd1102176425888bd11061bc42df88790a12189c43682db05b218dc36a81a1064e21bc340814110d2499c98b46278b7e21e444088bd11061bc419e85d900260ca4128863d288221bc13b83550c4622122dfc8bd110612c419e81df03b2076c0ee8c7f10de4a3c43682e704f6432485690570c4e086c6b78eb48963004c19e8251094f0e0c13b430b8e021d9c214819b0b7e12c425383d2803721c400d887506161aec13988fc8d774d7c47a9471120a18b4486430d861a24c4311892c861b18b4314894a8617242c47f93571279006e43888750036242c49e89290bb613f431689488037006c96d89150036004c186887110e60d5c96d833d03720ca42a5853b0a8e150445988ef043622d499986bb0de61ddc0a1879119b60c2c13d88e290e74b6c1bb801306ba110c63f86cb0dae06e40098329128a24dc49184e518824c6200dc37710e20c3400981df03ba0d941ad9581032e006c9a58894803707740ef837700260d941ad9581032e00a40ec801b269603fc4588923011a03bca2b487190ea004c0ef81dd10e2234c46892db06ca0d6c9a581972b0121c643a887104e624f2438c2730e124acc485430d861a21d41398880861b0c3443a888110cf4b6c43e430d90e22384442887300260ca419e8867185a21a41b08c7f061a21e43cd84e917d622dc98c48e1a61621f245ac01306520cf410d936b06fd21d645a88e110ea4c2c442487590ea1884aab888291c310c4985891f2aae24743108910918318b445548bf84e60d9245bc775047e4cca45ac8c110f922b627c8149037922660308df2912f13a4aac488f896e520a445c153264921963e7817c90c71b2c9a641bd837a05f242fc1bb250605ea428c2a720b1213e059802a8f7b1ef41dc444b819e112a3fcc30725f2046a2c7c6dd0d9e19b22c6c0fb1935148e2c785230b1915e62bc95688f6f473c9fa443988720e621cbc3970f6d05461cb81508f9f0e5c9a04795872e55ea3c9c3971c291d8e1cb91828e9b0e5ca7c45e7872e179a38dc39727011af61cb92e48bd30e5c2f445df872e177a33fc39723ed044e1cb81128cf70e5c8d64119872e0462015c397005515361cb854c8bb7071c5554549871e114401d92b086bf47541af45318472091479f45219e4a08fc819451fa15608dc7a944ff83b20774aa144cd89ba1afa264c4711919123e03187f8816302c4a5f42f184b60bc2221d1ed00250fae0a58c9486fb15f4247436b8c221332197c4b30f9d0c3e343949e85e70bcc3c9414d8aae3012036c14d00d902b61cb8251067a02b2178c5a724210b36175837c858b077c2a4428186d60b320c4c57b1321061e2e594ea80cb02cc032413f836e5352069c33d118e086c44d40a18a06104203cc1411651004e19e82510142004c65f82768027004c37c818900f2140c9a740a180f2004c28192d3271d01e603c81df1112077400992931116061c04f80d301420cf2069c1df03b207748658281208d028610d8886813f00a400d80fe80f3) (ReplayFast.packedGroup 6 0xebc1d480f9024e32b41cf81d28097024465783af07d2012c222827b990202f407c855704f5012e048804b190232a411080f91912553c9968c1c809702440258de5044203e41618dfc8097024490b8757237e03e4025873c87d30244069844d181e0fa46178403187611141418c56888b034c204844c87d30fa4607809108f64c045e343e9875e0ea40938c1483a7024467b855525fe341ca5481d319d509ee27a8091185e33dc13d8716875f0ebc1f48dd509ea3434069844d193211142018e06888b0244069844d0506102471d43e989ea34340488cae875f0ebc0d6819f025a526461f845f07d10a263058288875f0ebc048847f0ed5110e24e8b1287d302442878b0a875f195404881ad033e03e402583af2572357a1d7c033265d0ea60d6819f0c5603ac09542c3817a55020e9c55f0981069e038822e81230ebc10a83af0122049c2228c1b195a0b0c2368443034e0ebc1098ce108c6074c0188051019e0e54069844d0e461cac3da87db0e1a1ecc405844b07d2340c2038d1f08060ea467b4463834e111465686571835069e0d3844585761112110c5130a2a08820d3c2c3072a02442898515088633f45488cad08da033c07c8c1b0aa609ec01881a70f52205c67b82219a4a0f5c299883e834f074c38680710096074c8d987530e1a377c231822104a2347c9b78ce68123141c069844d035a067c096817901d618742b4850f0a22141434b81a7012230242398d570bae181461f93891a75175e2b085dd0f5e20b4317847f8cc203e2048c50701a611340bc80eb0bae011407f80db012231d20d3c50701a611340d6819f025a05e430e85690bae144c28a83b30c4e100c02280ff01b635f423f81a708be2eba313c3b30da2143c28986df0cd60f7c824461d8d760aec68645bf848a32c2283c61d0a0e33c415d85be8c3b141c15b82b91aad15a621e94990585141e10a83af8a0e0ebc6c582b7057218721d7c5070a22144c2eb8d73292a366c302839501a6113407c804b0aa60ebc2b4862719da31742368c770d8235340ea86d91b42101c6cb891b0b3636443a987a9254d1b66283804b0a22144c2eb8d73292a366c3028395196a08fc2ca882123d51b0618981f106ba005c134822a8c4f141c31345698a0e15a46768627857618aa2b4c5070a22144c2eb8d73292a366c2b48d9108d2034c22686ad1b420ebc07c804b0c0a0e5463b88470f5232d46a6831303e2005c00c94748ad3141c31582bb123633b21d7c5070bae35cc069844d0c4e1ab42b48ced0ad60aec1d78cb90c6b036c720456981a611343568da10a6a03e402585110a2652546cd8605072a31742b48d9123ca1ea465a8d4d062647cc01182308c4f03e428385110a26175c6b994951b36189c62e85670ad236846c8863502ae4f3c63b46358096141c28885130bae35cca4a8d9b0c0a0e548f287a9196a26a46a646278a0e034c226850f0a2233b415d94911971187662e8cec8baf0a9c222809104f218749038d568b7f024463d45078a0e0acc62e45078a0e0ac41598cac8a0f0ac427fc0eb1aad1306153940286b347343ed87428587144428982c3292a0d6466444bf8ac20a9431a44438c0a181c2218d0688c7164c2ca8d03296a339a221d4a919d5069e6bd84191af1034e0d384e30db21b4428985110a2a1abc069956b080a008c22b844308ca1b02221c6d10db2138c0d386af0b96367a0d3c1a7088613fc42e44438a1e14445fd844309ca28ca221c5110a1e0b1e5fd8a2c81e713942738a330b9628ba069c0d30a1e144428a80f309ce2f0c5ce84430832119423140f381a6069c28785130a220b1c5158a2d142610fc23184191c025264079446388e211dc07994991c3637ac1eb8dd0858f143c28a8a1c81e711e422240d3834e143c2318a230a1e14545d984190b6213fc42e86d90da2138c359850f0b962f7c28a8bb30bae0ca4079952316de09c406989ae81e713fc42e850f0b962f7c543851117ae12fc26080f30a0e2dbc0db82c68a0f14542878bb3086209c44d742c783e614542878bb30bae144c5e8850706ce4a8c37a87a30f361e9420e880d058e18ec3138b3c89ff069c2878a230a1e14443b44463834e143c5118443991e057c04841a789c6067c0d3817d240e143c3cb80eb293214445eb85bf08c6024427f84e30122110c2028c8e8f2f5264075809108ca324a360c4771ba11aee0488c988c57024463b45bf8b7e138c0cf81a702f916fe07594990b7e0244649447f9afa11fc6bc46278e962f8230ec2a518e916fe28785130a222a3c549843f150d12c62188bb288c716fc23194b51846347c11f8ce688c7118c12284b08b7f32a46318c93047212f463744ff897a324a258cd03097a341a221c19f034e05f466e80eb01210d6615d8d06858730d465682a5196d09ee027805101e5087e61990a71e8a08dc81b41f78bfe36a20ecd4f1057653b20a9c5c30b92153209ac5c50b9a1e52069c43117bd02ae0a98693290a0c8c3f9809f830a1f0200dc09f10d602ac04f801b067a0db400981df03b6077404d889b11b204d4464835506b2034c4638889027206d404681d91eaa31b41c181951eae040416182d9118904d609a86f50ffe234a09ac3771136004c19481df03ba47643cd878f03ee22241ad9581026a065c5e088d109c6312a0fbc89b067a004c1ab88c726f2)) (q (ReplayFast.packedGroup 6 0x8dc866414b864a052c3f883209097212c86e4c6fa1b631bc7b082351e6d31be11d8241209d31b66778c79046e353a62ed2d30379252e14991ca858f4b4c8fe922b129503ce62e80f3058d31765f18c5d17ad318e1ee857929b9317627480f31445315e913936f003a0f525d6c4f5175a1532625c03f1e151936326858298831534481c64d120530fe87794ff1f59053e04387cf029e0d8261dd0cf1ef208dc8344c358aa215d45224c338da61b943004c2f9fd211e48794c2d80c204441ea48458aea2114a2545498a9208e412190a69847155c441451f8a3e410260dc6cd28dd305629e83d4982708e41228f64981f0d1c95e4c098aae302211ecc0f1d0208f47434c0f8472090c7534c0980664e7a399d5150e6608ec12090548f8f3cdc3e38f8c980f0144a7249b99eae08f47bb407b8b3601ea2a4d033047a40da03dc07b083247144dc4089811215225e3cea7047e395a5cdd12d1ef208fc8674b99883210dea278d8f086d1efe8b287bf213d2d8e1208f8296b7090c1228f7696633cec11f9052965b2cb4123823b21a92cb6892823f21992ca6a9f8b29047e5492594cf2b04723d5a568c1110ca51d463a8834506a20ce45a64aab8df21ac2548c33f06960d345054a478b82171c33f8920948b37040004a3b8b421d9a4ffc64f05b927ce32792f293cb0114ab141159c6a045492a49c18de219a24d4d18f17f62f5a492c92523e9268e1b8827b0d1b0ea434644978dc206ac24b49678daa259a467c8cf0a1d19ae3ca866a932315fc33686470419251e2d5894692cf16bc327495f8d264f6229dc5470a76173a4a5c04b07a925269e991f525a9251e18d822c928b11ac938493d87f21d9a49cc22b045a005c29a81f0926f198c7d742f58e060bd249ac04b07a524ce01180b692630ebc231492da7fe0a4a478c6a511e124a67e284549243193c13d491fa0ae0a9c7df491d895a0ffa488c04b079d2436952947a921711ec34249058b3e1a36346854c8fb31f64326854c90db21b45be479793ca1e5ca5c49038786160a480cd6500d523fe0e2844c91f70dd42bc921891ab457c46a48f9872e534a47bc6631f3523d623580e181c249c2479cf1708d23c6a478c6ab04f523be7bf86611f0123b69c194b291d724d420748e98af20f42473c35b06ca1aa43f8958091cb401423691368c9f193c325854c844f094419e8375044e0c6433d81b289bf0e5c0a884de8b5316a413d48e38ca609ea470c5a30a990a0609d828091bf09ec19384450ca5236618c835a91a70c640408cce919f0c640d948c984a20cf41ba86a90b8a1734235854c918f1a8c354827a918b2cb41738b64918301f405b48b39166198c3329162917706ec0bd48b98f2a19b245bc08d140122d608f8125036522ce8918661223d22c640f8588850f198c2a98286915f160c33f48ab8ace361244cc4b70cdd224e44c8892914f198c7c848a383e607ac22282d50ad2153244fc6f70d61222644f88891401227e1a383451431226e25b8652912b22541a38345145122661a389a2912b2dd41a88a029127254c1a889929123033cac3488d85763fea444c35116cd221e2aa9306910b1554a3f84509107013c2ba942e91033e2420c8f8690fb198c79d48798f9e06ca43ac0db005521ce4398f3d0aa23cea439c5570aba3eda438c6f70cfe1aba437c97f133a0ba44c4486d85ce2cc2435ca5b148a2924174876a90d325844af82e912cd219e1cb84d8812b00dc39f87350129079e9e381e690c31b6c26f45718ac215c242ec03903d9214601c91ff107d211e2d1947c907f00e4a2e4839848a164c28d482596b610c45b14817a7f613c439647f1888a0a4a3c9c7930fe23e8411b90ea8fe308e41228f5c8fab16a4200473b872e137a1acc59307261564302921f242903de067815f006e0d6439d80f681eb00dc07a945c8f8f090c3dfc2411f611ea60a7802a8f2f0aec4f247939e62423411f904a8ed3414479c823f21411d8632a948a8e371c6c062474783364bf23a1c7f110a23f0238bc3d718251b9e05682668dc7095c3f946df8aa60a9438b46d980be016c0d946d18aa646c2360c11b08b11aee23d94ad0ec11a16a86846508ee4062315c68906aa1aca313c5e30ece10b4a49461d810206ca17ac64705e918360df814706a605ea305c303025d012e02588988af3012c2bc41f7809607da2ebc04b126515a602589f288b7012c22d45398096291a28ac04b1475144e02587d48a23012ca2d450f80961efa283c04b0a7113fe025951089eb012cac644c18096371223fc04b0f2511ae025860c88c7012c8c6444d809638ba222c04b26690fa602589c081c3012c07043b580961a121d7c04b24f50ea602588248587012c8e940d78096035a13dc04b0dcd06ce02581b2844306dc1a08747027d074e025860d273506c6025889907a106b62a988390c65056601880bd2a65032e065815901ed067e29383ee81f317e490940d38a560fba048c9b9083211ac3dc404b8122012c1718c07181d024607c8091195e09ec1d780d3089a1024201822101f2012c01980910ac207b43ae8729271a33fc3878d311aee0a0c6f440f1801a03c207cc04b05c606b40cf812b09ea13fa025c4f501a6113437181b10da2067c28a83af0096306c63181d319ee088420180f919fa340c2228d1f018a0ed20e9c4f50096) (q (ReplayFast.packedGroup 6 0x4b84431894f0a0a23ac269826d0fe637b44b4c365064a25a43a88dc1178e08fc86f90d70aee429a4b4c3250ea236b24a7c26d04e617cc6e48275081e37343f983651b6e2cb44b089690692253a5b1c2750be62d8c4b2486d90da1dac57682e915b137de4bb898d05d6271a56bc76b15d60ba456b44f5822213d26f9c2b305363fba6f8c07d116937b65378a9905d2297a01fc03f006a39c26f5c67f0d6137a6a7b899c90db21b417282eb1689224e96d84b890d3224c4344de78c9e4b826ebcdd718a523164628de68c3b01f430e4de78ed62b541748ae89bcb02bc35e4de3a926233a4afc95f0fe61f026f0c567042d377e7c28f451f2215dc72b4ddd891235526edc957135a13a44da4dd792a630826eac4590f7535ee2348d7a9ba71d446614c85983619b257ad2710f7525c67b88f4f050e3eca45bc8b713111a7634d869d227d200e80588032029254e2ca8c848f6f1edc405495192a225c44a9434f869e2bd26e4cdc91f01374615390fa9b9f48341d24c81835232026d6cdad2a923e126e6cdcd1b9202f4765883d1d31372672a8f79006a37247a14dcd9dae02f47c04dc98aea3e044438f789b8f1a241ad4dc582f2356a6ddc26d0fe52d8e6dd823f16c5268e2c189a29b870a8415c8fec9b8345ac8a58ee90aee43025b1d0d3219e2d8c8524dbba28244b485c8b6396c620a26dbd1231d92446c85a80351051208e30083dd0096208a5c6c3a5171a221a6d9c4e917f136c68958caf20d936be8338caf223536b67c28f452712395a6d5d26d0b1122864509134990b157464281ee9b530aec7374da588d611526d1c9af136e12744e34da18536416a6cfd14508d245626ced0fb054a41a26cdc55d23dd36662ca871c88871dac2218b0a9b2f446c65890669a5b007c6964d9381be0a4a6c8caa322353586022844c9abf35846af4d8f844e0d6a6c6c0450ec5362e0e287629b03165428d4d7f8712251c13d4d7d8dee55726bdd04d1e6a08fc84c4d798bf2148a6bbc64f05bd35d6a29938b0ec935cea1d94529adb17bc05a82669acf12842074d5584f615e43294d2d803a055436c4b63806a00fc73746c18d8234b24dccb2d13723e0a2c3c5871aaa2d8c8384d6587120e1c4a393d129ae468c13d82d7119d2d6e795823b20890a5e06f82968b0f35545ad8586912f16cc37688969ac7096ca6f4d6185620ab483c488d911a419a6afd06b056e447a6abc0df052934f63818d3c9aab3ddc833824522491f1ea778bfc869f1f1c5b3834f1401354e1208fb69a9f545c8b544cf899e135e26b840c89a3105420784d10fa934367cd9087048a45e2675c54319d52efe68690728f8f0d0c1a08a188f7f1efc5df87c69a9b057c04a45a5a2ca17e48b14083881e105404185170b49351627389f09a874874a934d3b8aae349e2ba8d269a6b117c23a8fc6979b2ffc4e48431179922beab78d5b115d34ce7ba8f3c9a63424c2368fc8977f091c5df4733aa961cca697c8230c0134a615b82a120b5349622f8f949a3f420c22f90809a2f11cc22f91428e8713543a14d13912a2a34536834913ad344614e907c9a1b435c6948f849a17326c20747418dd61d02684c3bf07ee153265cc1a11971341e216929e9a0b05442704d038292020a4b3c6dd12cd336e14a94d10981037e06f8cda92170a948814685921611e434245a98dee19b22d2c5a50b511f963f284008997132c22b436b86d603a2680cb1f2b2e25da67ec9e719f70d441a28af099e701046794cf78dee22e2490c373124119ae37b866a82bb3eb40ae902899eb0c74a0b8296989700ec6254cf3807200f478b4cf18dba1b5c30b85e699db2f7c25889ae99d714dc2e74cbf8bce10ba14eccbf056a0a747fb4cbfa21a0a8c80a4cb9833205ea62dc03327b903e62a880f89523066c91e40538722014a4e8c1b718b511fe0dd847e8d771aec4e849e7952232e235dc33f13cd1a2e01f86ba819700dc065462b8c2632fa1bec6fd0c55054e675815281630434058406180c20df2036c68b00d933ae13a801a875f07cc1d74bcf836a2f3a227c035089d2e1e1c98b8698b7142462d4bef86a62fba5e0c3451781146e122851a99d306ecab34ce18bbe160a66eccdd19c20d0c1a489f099cf0adc150906099cb0b74a63811293ff004c35e88ba85b327fc0ed82d8941353a45044ce195da0d3c5024cdd94662dfc1a08b22967349dc27048c5918a0b9459c4cdb81c606ca5d6c111248e1b845d64ccf851e37dc1484ccd88d6219a485c90b25321a1257ac9eb15d20d2457f4337866e2bd2665ca8114d60ba452e47d98fb209ea664ccb914a1273e52b89cf1491330e534942c997332e4a618a728d6b1be435a4cbf862e0a4265ec3170981273e1a489ce95571a245554cb986860d044ee4cb788f611b48a14cad8de60dea547ca87153212745474cab99560d92654d4fd02552a569c38a8b88b2257a1d7c1eb075d29c653889db1516088454a43a98a7a150c32983a8926b15e449a4c9b8c02483c6fa4327a5a610443f9832699330f84616812c992b13945494c938aa6220a26fc3c3078a137a647c15109b521860d28860991b3ce411d905088cf090411a8f6281ef119c07b4c89a23e41ac1208f7e99030684043811293d32a444f4834713e931b666f8c6c98f70ce44f44c778032523a4f3c32d068a279a63acf7720ce) (ReplayFast.packedGroup 6 0x200e6a186431fb615d415d8629100639c27a7c20504cd27e61a586bb066627e26c8c9d91b22058c15b8f2a9e7f4e5c0d483089dd73b948a390bd1aea459a664ccc91dd627a278bc2131ada09da776cd6304f52d3619f8333069a2d326d9ca31153236cc1a58e3722413bae67d8cc89157159c10788ab2992099a75ccffb2242057c7bb4eb39d660d2c1a08a6e9d672764740c33f1409397e216827685bb320416e4e51815e1d9a683cd07042d3776331914890fb21f46ee823b1c69377633190528a2b1a9c3508ddd0a292f965f289b308622eda724ce1b04ed391617e8cba94b3350c52c952a81c70a4c14880e324c9390e10b8c7b840209da524c6bb15ba31ec524426584ca524a720c2f714fd38fe62891a7021e14e2233c467109538ee100811a9c73198c3684e37856241ea446c88d05620ab41598fc0911b223415b82b91f7d25be366896e9b2336448334e358cc641f2719d1952241312668582a9189138c64fb8a2705d2280a67eccfd1dd938be72c84691cbd38b610682169be737cca734e2b8e9a04c2142ca91050a389e021844c9c4b0f749e982169c47037c14748358d8620d2504ca090ed5387e77080bd1f153876232847122b1386e90c929f04cd06be0cd81ae9c2f45348a990dd00f642f2666c145010d218629f8861199917ae3b3842b0bd60f4a30ac61501ce385a70cce4f0576393218ac62b062a24c270bc0af142b179c3b34a0d92aa28542188a0c825b071c259812c90cf40a423691808417219c26d820b02a1385632492569c2715842af8553210d383e6768bcd0c424e12705c0af085d382615d900a9b7f0dc4147493d805602bc49e49119b7e244237dc6fb25950e161c2870a9c0f070c283812c9c0b0a9475c44358002569421a409f813e0a42701c28f0c260c9205bc05d016d37fe6ff89ae9b6736cc6004e01980213945fc4dff939213944de4dfd817a45da499d1c3089a24cc07f4d079a0e0f726fdc5a303ba16049e98905124137b693b94970a7e1cea6f4c48708b105ee0d1819b02f5044692b86e102212826a718a089bcb41f4330907896d710c45b54ddf979a188c9c24dad88420f72427cdad04f502be057884e9b9f016c2174c678d9e319a25fd25f0ac207bc9d484be9b9b1b3c2c14c438d9a310a6e4c74d02593706234909280db01b41474db7823a06ca0bac17502e206ca6d6c3af0be132164c589b50692255a08cc0870231296667f8fda8c23184452c8ae68c2332143084dab8cfe1aca170d073054a441a089c11305c1364e14887429757267c5d584311715342e68584772b15348605e8f2c92d311ac93b44c992d21322685d095210933f623b84651dd5339e8f18e2492d311c423b896894b311c452c4c8588e211dc8a2411182221254558c6cd19090c86a42897d064113262648ab08c234584239914686430c8418f86112835332e0a484da993728cc2728a2c990b1b5436e87d89867469c149810b02592f1e20684210d7d2b9e6738ae693df521495542a185423a0a484caeb13de2c4458481b712124c625b1c2b91f992cfe22a94d11b49052e0a58b33852253442eb414b864a052c0d194d11b252cbe3308f3a965b473c02c4ad795ae29661508a5895af4424152907892e328bc4ad8431143925be36a86dd0dc21f624b4c46522d9253e2bc854c926b53741fc88938d7a49e2411cdcf0b71190e8b8902708d2407a037c82300de1bfc321482380de1bfc64246438cda1406320864302a51386511808d135d134e1cb84e0810705e4945406f8a02224c28084d3010606ec941806f10bd140604184d30a021be441181791ab61802411c8eb09a5140626980830df206ec09792830e8e34843f0817d0a02208c25c48eb8df2218c358483d907a2b5c17582e5167d134e269889311d523ce03f86bc89a7134c20a48eb810606ec2698889a50605f2269c4d31112224ea448216911309cc04181bb025e4a0c3a38d210fc22224449935f010606ec53f886c912b2ccc5c14889810634840dd92830e8e1f84097889301064d7c93c810b1a4206ec94187470fc213e422b87bb161621a65f0862317c51eb63d688f289a7020c60d92e109a609cc96d886c907b2b5c59782e716e51eb623d954689a709b410b808304ea17cc6198dcd09a605e42f98dcd1b92020c96d840f0fe62d8a269c1bb0036217c0b893311bd214cca9083dd07c6012c1ea8de5116906be0d181af126903ce57c8ba505d62d82041c08301e609cc26985cb18364b8446244d38b961be4907841510c630cc27b8c63003a342a079c083042e09b40794187809e15d46d540f38be637240c385cb0df2105420788631b9a13dc3f98d0b16c6008c72586b0810722fc13982750036020c2e485c31bce17cc269821701e620f4665886f111202f43d6483d810609d400d85c90b86379c13984d3042e03cc9af883d10d237b404689e8907b020c13a801b0b92170c6f3827309a6085c07985f30f5a02f44b747ad9dce3a6c41e8eda81e7377c1a78ddf0b9217fc2fe85f326be0f8c1ee84ad1bda1d441b880f3088a116499887ad1aa903ce3a883a10a0a03cc4b847ad8ea2225434985050d09134e13a85f31b9a25446db44cb99fa27a2041c415129e134c911935f0e0a13cc9078863183630cc3d6840f010652cc64d92e10046132c13989691995134e139840f1836)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8768c48c73166213c43c980010aa614b42978051273e1c8c339870d0bf21d5c10e8e0e86bf2e9457c862917210b361b2849b017232aca4982650a7a150c47886370ca611f4256848914262d845d28af9121a0b32193c35b06ca1a240e180c5014a48ac969812705c602e420883270fe606141af84010b2214d42a182930032031c1d883d709e2387e5438a510ea718a453844f1a31231cc59887930002154c1c880510ae64e7c39186730bf21d5c70781d509e21d4c3028faa9c1f3fac2b890549c07157c2a9855922f135c674382a1856e0a824e7c9e7139d275661a89d5068229aa688d26b00012d2e5a59275069d30d619f834b140127a62fc8c34939f27a44e74a63a34e14dc9988db293a70acc6b8429f89b21a8c9da429d853a0a7c688433594c60cd44e944bf854a12fa60ac22b045a007460a4dcda5aa099c6b6920092234b4c8fe8910980f0d3c6e6914f2292301c7734dcd869e45aa4fcc9f9149136fe20784d10fe60c921afd38706bd36ce29f8e2c9b274b5410b462f8aa618ba6c8c5530ab2428a694d091054a444a347d38724c208c434784d89a4f4454152909a9a17380c6194c13848e3cea598d2e71662304c9734d07a7e60002317c6610c5d340e330909e99f71b6c35848d58366037c46a417fa99255740bf4cf5835203a40574cc98fe61cca113c259044d2e0e2be83d49207178448144d786060f8c25984d6886b02f421a44d787c633245c18213275e0bf4070827707ba1aa435186ad0af212b40948121024e48640d988d31ada33b434284d709fd33261f18b832aba0bf4664835d06ca0dc40a3827707ba12b490c851099932e0c070445388a615c47864c9b995e342c93b958485c334a417049e999f627a25b5c98d16d62dea5c1c5cb06060f8c25983e3095a0f741d983e3093609cc17182f71706326c65ecb2317c618a46004c9b8dde31dc1a1837b0f3e1f9c3118b4525ea2fca63bc76b0c422c2a5c1cc7715e22dd43148b8298ef522c5b74c5b86ba364a624ce1318911fc66df87f0929f15a44a74a37811a28da624cd430c86349c7ed4bfb979a18846764087a49e2a440434b4d8ad2213a59cc2a521f529a674982a51d85296676082a51d21291e7b782a51e6d23064608de693530ebc10649598c8e0b7249ac6cd1b9923fe27289589183200c4f9426184c223020b0c9a902c1058e0b18cec91f738cc1568e3691ef40547e08fe31ce23c542ab849291c7127451548e1a3864bcca6c484b96162c8c2728b1886e70dcc42548dfa6f6223246ac08119e91a8636586a09157158462d48a5969a29a2451c0b326b9169e1aa88a484cb169c132487583be21d2445c1dd11c1053e00e814e90fb0dc446f41fb854e07ea1cbc3971671045629b81148f7b0e443de484b8df2291a401c1df11451a8636b8cbc87b70dbc47f42b985c62352070c0e107ae101420485651d7210a4259818199da4e143148d0082ff33ac9b9870b11c5058664d8a2281c312b4259801b01c209a40e282fd24e655746758161081a16843f985cf0ace389410b810f05e6081ca19893524ee0fd40bf818108ce3d7c70f418194a206046248e3282ff2c2c5438a2302fe36ca0c0cbfb13b105fe0bf834b18e905fe158887c82c3038417e81c524e633ac1c686cf0d961b3413484b30036101c0b0817f0a0a12b46758e250ace4cc40f8928318ed05fe67586cf0966006c42f80fd01f6469ca448d77232234020b0c2fd095a12cc17992e125e649dc06d943307b635dc07e850481c312b4259827706ea03842068161024e04a417b821504260124709817f1616340452c83f5016a13fa0bfc37500361d0c0c2868519da17bc05a80df1aed05860c08161003609dc070840d0b4205fc25684b31006173463382770572083c99881f10e8e006413392611116115c3428b0a85731dac13b821704ae212c5284181803609dc070840d0b4205fc25980971886200a0b0c0e1081a16840c0801b04ee05fc12884b3100622ac10785cd18ce4cc4941874704ce498493a81850d0a20f451181610571060613b809718861a820bfc1bb234205fc0c0820300ca340a2e9c5d30baa1d4a15cceeb05724012455c277042e464412b818513de22ac47b8d0b1ebe0ac463a48f7907a2dbc19f8c74915721ac5388e330c523642401c6a110061dac66488f68d4333ac3508803915652243a346a19c8632320bfc17f234211fa070c27706ea12b42598407085a03842b383dd10061a9c3508c63002a07c2401c56704ee22ac385937311f503862568277080e10b4a1983750966383c683812702520bdc70983dd01c21a9c35084f718c623ec00e801f009613fc0aa8f670e860c745428ced1ebe200a070c3752aba33ac2829219013e03843a18f6794b22c2a683c4ad04ee101c6834e0f84ee101c21685031c1d38d6158911a9c174f4c1f04ddda63a0df46c24daf8bde35de61d893c991b22348d39190990332046bb4905920a261a61dc3c11c152a1654b8a8512c92d6e20683d7085123de6d78ddd195e38d2425cb5b195e23dc61d446788ce32344254119834206a408c464f8c9e0b7275ccc672991058e4b884eb1799058675c816302c23c4a70fcdff08ca387a7b0cf1f08da3e9a7add5351d0d23de6ee824111ed2d6e43e8b5b1b5d079e01c81e6915722ac13b48a7914e3dda7aac7cf0301) (ReplayFast.packedGroup 6 0x3e64e780890386031497183e3008a03fc06e8029014a029c43a92d329fa246c05c8733273a11240bf8a8f0ca6141c08880010daa1b7439385af2416100c8b38f8f21ba03e48b4462f81fe00a404481c324ea143c3998449151e4a6c28386cd1bd5112656b8a5083c702240e180c525c60f8c02280ff01ba031c05280a710ea0f84135821325a648ac48d830305fa0b8c13a94b706b632ac34b895f0432524c3f9936f0a7a0b1c23e869103c62c7c4f88b0315522bb4528936b2545078e044844903a202e43a982a503c618bc1228e531e8227a47b9462f9d8e34a469990b300020e4c03a804f0e21112605c86fb0f0e117c30284490fc61f6c3958837000218bc7624787a12e3a3c4f4903a8ea729c43148a868df7428c84c8d0308be2f82348c27501721a445288b1f0df61e1c8c385530ea51e1e12285f91f5d1d4e7828cff21891bee84e85f9213d1a465238a59000219cc3ab802f0d2235749ef91168d23427481e909f0bf2324a329c45f1dc118de44e8d2489e311cc68f44d18af20f4a190c321195510e69718c3301b6150ca498d0a870b1aac1c243978a661282190c53529250b36a45937d14ad0a060ed8063005505fe54d84eb13b104fea4987f301534dbc29a8d668113022425984b501334c2c4974089811253f494a80eb0386031405480a7014a026491592d304ea05fc0ee8219292608ac3f9936f0a7a14d42a185ab2662359c25b84ad29ba0e5c022887508220c8c27185050652169c10b81f3050204fc5768b1f163227c4961934702cd04fe3148bf9159a2ff45be85d904aa1df43a4813f14610a065b78bb317be288c561936b258505fe14081c3018a029c052808929fa4a5491592d304e2522410b817f096e12b4a19804510ea32ac18f919114922944166876a82ff02240e194fd252a031405382812912085c13880a923fa4b4c13a83210fae26440bf86f7253a33ac1b28afc864309c414081c3018a02a4053808929fa4a5491592d304ea12e4a44821725f2134453182d522ba1fe419083650d5210e2268ccab0ca50a060448281095a070c06280a7014a53f494a922b25a609c4268891b266214cca6e44d1842e50cc022887519561ccc8c88a50850309c40e194fd0c6e12bc48880c5014e0294044929524564b4c05c8281041e127c02184d110ea4cc4655854f113e2d2c603851722ee13c2140c1c329fa12bc488865501720a0453e46378386031405480a7014a0224a7e9295245647f4969827504e218dc24f9331082a103c29a840109ee24ba31bc4b9042e18dc3fc8ccf06b6194e8c88af88c6f4be425c8637063e298c146915d24fe0c843438364863f32ac18f46378d9a1b2c367870b26860c948d788f10a5f011420a452d823e077406b88b50f52143a28bce9b1d920a1c75b45159e8e0a1c7b644f1a176441c143911a899b091c743449983e607ac53f928308c510e60f981eb0ad21aa435188c704be213a166cc750cc654da140cb3118e61e4c2a98d11289105fe4c88d7d08c5052e040831d28e6355a044c121024e070c17b82fd060608541358213018a47f405282cd029604b4254808926de524c13287f30a7a150c2d5865304f6145c208408982fe145c04441f594ca29dc52e8a79087229ea044c0130386031405380a5245647f49698275099a16c420480490056031c24c8e13063e1d0c1408b4b15be2ba44f58afb11962b54552821f04364db40fa808921ad13360e1922b23fa4b4c13a8733050212665999265125d0a063a18a4a82ff1bec497414b83860314052922b23fa4b4c090814b02fe4dbc6df850e82ff070c06280a7024e052c91591fd04ea05fc1408743030a1334071853f0c1e5374aa6428195f2294425683dd29ba1ccca79853f0a2a55720bfc1270296070c06280a5245605fc4f786be82ff070c06280a724564b4c05c831f0e86292457c8b0b095a537429f8c9b177d052e0e180c5014a026491591fd25a6048409382e304ea052c0bf936f2926143c29a85430b5602ac1918279052600641d884ad0a5e0a043a98eb3147a54ec278417f824e0b8c0bf84cd24ca2ccc353873309322a1a266c70b0a0a02ac599449994a213dc3a9417f8e86294420487328297070c06280a502964dbc3f984108297070c06280a5013248ac8fe92d304ea05fc4f782e309321c2c599814b0d221f549888410893327bc13c92650d6e0a3c00c9563095a18dc2338e1e82ff47f4093827509321d0c57c84ad075605fc3998a5089334b4c18f86b70e86101452492b515f20f5c5858b191a8a385a166c2fd06ca4c2c16682fd06b60d9434481c3018a029c91591fd060612643558c6306bd126616682fd03860314052826b05ee12649b7841489330d6c1b2868903860314052922b25a632ac0c284cc859b0bf41ad83650d12070c06280a7014a026491591fd25a609ac18182f726160b342b286ad0d524dbc2028cab256a077c13c818502420b8c2e28499095a14b231bc2810a5e18a4943452d850214b4297cb1916262c0c56c89f115522bb45908107036e04ec3c3452d8c522fe4518822116f913c65178b7b04422fda140cb6f14462f5c5e88b3d036e0a0224cc4b911d20c9e4b78498859b0bf41b281c3018a029c05291fd25a6049c10a918904d60c0c17b82e301720c9c27b82cd03be0614a53835f07ae0eb401580c71c3e)) (q (ReplayFast.packedGroup 6 0x11dc232912693235064723469d8d3a448434c912492bf325454d49238ed62b6c1748af091770dc40cb81a3028e389a452c2091bcd1b1e92988ba86772294363869719860cec1a38adc81530c0c054866e8bcb00a400d876284cb10a4132842a8a5b095c10b40a9815206ec29683e9096e12d4257814706e21444708895f0bca094427c84ff1322083c24f89230c863f6c3d6952b017a341a4c8c0291b264e0c9d045e58dfe1794280495f828e02a40dd852d0c1a0dc428884b7005209dc630895f130f085c24f806e92bf15fc24c494180524e82296c941015312dc0a383710052006c07d80fd116a02b4057895f09f202a429646bf893e085a296c4b7095e03f40a38371116a03ec0568029003602bc35f81270fae261a054c11f037652cc296861d0151257e25b84af01fa051c1b888b501f602b4014801b015e4d4435fc1792aca01fc3f98a9508021afc29a84a092830c0c3a34923896a12dc5c84915834206944674911854a3ad2486cb2f1e6d241e483824504863d12483d0c104823d4a417c039046e4fea396c5f920dd196e01c82451a463572292c88d0ed5142600185b30de2176419d86790a12196c64b41938bb216cc0c945098de24e9441786630bf50e6e1b4839a85a71b3416987f084231814108439b8d0214241cd42338dea0d9c174863d274622a20f7c2410072106403a82330e5a1cd48e6875d07de14940f7474196ce2d7c3a08a0092034b549c1850689232ac424848fd891e4b52478cca3029923a62b080332825239e01488d184ee0e0c10b48cb9bba09da397c0bd2939019e033872e917b155c6a448ad8c8e16a244fc04f1202514a44ec02904ed224e05e880929465662261c2150985208e2ad882289a31f64268484f8d6e05d48ce8cfa908706ec27f483788521d9c1eb92e2892b49fc24a48278d9a2c3a163c2b7058d08c60278230904b29dc3fcc62915011f8e10182768fab09dc3e6c25d042d1ea65268975154e2c24586807915c11e1e99c8cd08ea700e49e48cd88e772bbc13b40bb831e02ec0b446378c6e2eea38dd037054a42ba388cc6f02b91bee33288268dbf14e41ae46bb939e22ca0aec18302ba19b2358c185270e4aaa34fc13b25191a4695d824a8cf720944c4466d93ae2764aab89db261619ea280c66d0a02180233dc62113b9194e1478291004651ca317cb951dd918ae7878f2304723c2a305ccf3189516be377869e8b5704bc0e38d8c846300cc9fe41dd83ba19ec118402b81fa03ec0ee802b0f9e37c2296c11f01fa03ec0dd81dd0462007403e847f0a5908c6118822f015a14e22d2c91b0829130e107806e88bb26740468a16889711ac3ec845c87e71664261844b23760fca2c6c2a72629151e28181828a83102475c4507a7a6373c10644f1834633d225fcb93091b2e14218899488b711dc25f444995a610e67ad82411939107e8608d7522950f9e28186b6870b1b344a0436b8a6a4cc219ac5ab045d0c8615290b0861b3c5415d8f2c82bb0c3478e815c861b40447c6815f22c10b863118be085a3344429142c79c1241ca135cb61068a284a10ec6a90d4617143ec41cb9972143c65c83e883870b440a581b281d30c3caae873a818b1aec4fc83351491029e1c88c38805347f401440a582de36da014c02903860314a7e80a5014e03a4a82889281d300a40e180c5014a4b4c05389ff01d20874093858d02f2072c483421d80523174074830303c7140c49741bd8d9e1b5c35840e981d200a425b860b01f603f40e188bd0e35050e1898e2281d300a407495050b1a070c65440e985c60bf417b826b042a03a409383e1005203ec07e81c304ea48ac06292d30e3602942a08547002653d41638179039206f420084110a76248c0a1862911a106f600983b318fe0d748ea92b5091a0f9422d86e900260ca419e88fd122a0dec3e6841e81d300a448e81c304ea02e491580c529fa4b4c0de80a5014e05ec971812d070a078c1eb88ad0a060eb42048b3f06ba03a40ef83130e36031c10e82c594a24df454340e981d200ac18688d083c700a40e180c502f6029c96981bd29fa48ac48e94dd0092318c2a0871b0c560daa014d1fd005104fe2788dc11a3d02266588e048053022401481c329fa04c207cc0db01b232aa014c30305fa02249018029038609d4915826b018a53f4969821525c603e421c85af027e01144f284a101fe1ccc29980dd03625114a608b4b03c504fe07c81c301120314969920304d610e4a7e85af042a0c0c014813f07ce24ba09fcaf908920b842398b9081f302240e180c525c64b4c13582fd240600a407c804509420b1419040f981120bf40e180c525c60294969826b2456480c0148275027e0d941ad831f1866036c30794d111e2239c20a402981120f8c48d830305fa070c13a826b018a53f496980a5014e4b8c022887501fe00a407c83e72646564ca5b89cf0d9a10242d78e070e664e740f1937d0ed6127452741e395ae169452940f981120c0c1f183ab04d6084c17e81e30386031405280a701124b8c1f1804510ea4b4ca7e85af063e03fc06e8029123602e407c8409080a323c224862f0a0e310c4e781611dca459c85e907b2216013c36f462f951e27e423395371c3a351a224cc6f089103e60e180c529fa4b4c05280a701124b8c1f1804510ea16bc48d862f01f116bea4988430a1d) (ReplayFast.packedGroup 6 0x2f6c3118b088117034495986e90276022c5628b7101360d245e789d101d6040409640d186ce0db455a408b886219dc0da92b30dd2555c001808b158e2afc55a9573069248d498c8ac10f3617d4669408b9a26026c09d81b501a22edc4958b732ae64b0c5f59319179e27445e987a301160324082879900f64b3a068c13b036a03443cd92350c462baa068c5d9013619dc3ba87f70e3e203491c8849259e131c31d863d27c6015406887c50211084698581c900522e5c5078b93091a36240f5cb8f112e29da0d5d30b005226844da8d89135a19dc0d589ab2ae626520d5c029136225b42ec836d261626d4aab89b30dd607244ab80030c7620343cd899526ae069691a898a81731bec46d906a81232494140406b847601aa039c75b105a0842035c1a50ac201ac626803300e6391c4c880b90122464a05cc245193d02462b0875924161d7439a80b90b7a1a6471e8403193e4f04706407399be01cc6b493e7193d01ce05e8c9e80d70694048806b181601cc60882bb0ae21d7439a81eb0356314a0f5c0390172337c6108409046e34e40af8c4680e701cc05c9229184a0a940d5956318a506ae01c837106ea16c42fc82450506375c9f58c3680d706942b0803303d6013c2ba802900d64ebc39585f31161069662f8d1503d6024460b81a51a360676017819c834b01ccab180b8812307ac0168c8b0be6069462f8091182d069664580b90dca1b4c3008405005a02e402285f303561b4c372860119be06920d5c1eb18b233544f78c10834b158401681eb034a06ac15180cd03da1d5c8df8d2b03d6327c6268e0d1ad2013c11b8b86835707ac6388c2513de360a0d2c0190a1906762fc89ee80f70e4c03a871480e707ac1b886e5033a0694370836f00e647f403d860719be31ac9d785f3193e08ec62f80330aae34ac40f875f25221c9411a8c7913b60d740d586ad245205f211dc60714c202e203dd1fd275e47f40f580b903e64ec42b2807b00e602f401781eb009e01a4393873123fa4ec42f9821519be02f401781eb0476308c4178d68847700bc0f5809193de345203dcd6b042d01ce8fe93b1017201ec60591fd07ae01cc6268cdf18424ebc2f98091103e1d7c11d83a7182d08ee2ab823719b102460f58d2b0a46155c3338c17042a309a03dcc0b06e20dd403d93eb19be07ac6188c370122314a03dcc31184207ac03d8c37189a08eca118c528477101405c41ff8ab608fc3c393d4835731c41528c5e8173116c34d838f047602e40ff8c17182206ac2df8c52835706ac0ce83751562308411b905c88b71a6c1c7823b017207fc0d583710dca067437083752452305c61287f518a62ac44ed93a7184205e434b823708b6311a3fac23b071e305c34d85bf03fd1a6e11d8c0a8c0f00a49d8444f8aaa4dc211dc38f03d6503411d8c3d18be31c41528cfe847700a40ff80b90476113c0f581f306ea2342227c1eb006a17cc414423b965e07aa05cc0b90b620e3c66f860703fe08ec62f8c7918d60adc11a89a4847707fc0f5872f047602f42278d148c0f02e466f8c4d071e07fca038c29182e308411a94610eba1ec42288c0a84772cb411d40b981720e3e2618c8a817302e41c78607165a346a303c247048a33ba1c7cc5f18f2090c65240b983d602e42ba81ff071e1fd461e8c5f008251843aa875918f231c4652920b0d36181c8e88cb528491fd60ff803b01721fd468d94610eba1ec4228c55508a11fd60ff837106ea1fd42c88595045a16fc67147f583fe00ec69b80b983fe36e472389910ab602e468a80410486464c3ac920b0fe902e60ff81eb098631349d7804f01725392597c72f1a292cb60f0824118da36f24e1c66328912576057842a88eb11e423a48ed9e2a40544f78fd6874349843f983a111d9072e6ed895d09ce270a0bdc17b03952c3ea6b86c2899b393c2668e96922b176412a4461aaae2be20cfc051033d0e563ae803d0576118208ac5430229075e1ca81d68db7068c48a469f806a476a30ac4e70d3d0086010861489eb152c27a42d38dba0b4a305c39f0c15098602d82608d431b6c35049838b464a820a7c017029d23e62a88b8c85bb531c16e420b83b6082a361c36f1afd04562a5811486631b0c1984615802a30ea0efc1df0c2913d629f88f8892f0c0c44c413d8bc64a6c25683bd130604f424b84f502a6306a586c2b31a31202e596880a86670ccc9744afd8c3a08ba570c01303763d5256fc3030cdd2b7602291ae95b73d8423284791e352b662328e7895ab501423284791f8d0a4e6d9829295a74d5410b4ab18b46337c6f14aa7a8ce48fa11dc73318da317c11d8ce283271bb40c945f19e76414c11d95368b3b16742f84aa59992103a0bfc17f150d2a560dd886494f30ca40c18d1294e3138c2084a6999da2f342728dff178610c45fb447588ea219a227c555089d298e12b884694c315946b5419f80ea00bc05e819f14c1294e171812e90af200493591da889f215c005844e949f4ce49094a498aae17e4003851a813f00a426b406d830a027c3e0806c93ff563c05e8a6893df02f464948f98c9223e24f4c1a3033605f24eed39510c9276e1ad836306de231a4ecd1f51006046a1dcc1830cd9067e8e687b500a210640cf83b893af4b546b6919f1b9911de2e48ce102a5075e0eb940885b74a7c16d446988ee44dc234912a88ef))) (q (q (ReplayFast.packedGroup 6 0x13a48f0446da1c611b47f242d785ae06ca101c20308fd017e02d805e84b7096c2228023124a037a0aec7bf02b9249e680938505d62daa492c2590455247e0149376908704d413d45df84ea006c2ef4721802a00742f245e98e42210a19ec251067a17a212dc25b29ad243e08e847e8007000c910474f80061d3a0cac00303291b2600186c89027000c409480f8006203a0eec1bb0c3a0772444c1bb111123de3448d4091eb013c9f440838106209a476c0fd0355236e2e593a091ab043c0d548cfa0da0a9488048c78052259245ac23f221d22c65d38a1309d62e4243cc34716c10be617c87f090ef03747254867807648da34cc22d161e116c29e8543021e2b4202fc05f040e1a621c7c3d308460e3a424c86323f5210e9c182768f8b10643e2483baa2651e422b482f893201ba40bc2fd1139203605682768fef0bfc69e44a5896a12923fac7f515864d7c55b47f5913a2adc9ab8ac28fc3078412447d98fb20cfc1a38b108fb32a341a18a4c8f8b51440288d4a8f0f241c79243a187421cca3a5c25f04ed1abe35b8dc70d5d11d681284748e5f18ac11f82451f7517b62f682768d8b247c15286c48bdb17b47a7471fa48a2b6473d447588ea219c2329022852f553c01993ee80d701ac14b42c380d60b0a30ec06b0c391c56035884289a301ac268449180d6124237dc06b1ac918be035862e843b01ac10e417b80d605ea225c06b08950c560358314838701ac0e146e580d62d32015c06b0055029603580a4829701ac0a546e180d635820a1c06b02851b660358e268da701ac711469b80d6253a34cc06b11a91a36035896882eb01ac0ba463980d624ca303c06b1b49175e0358d548b7b01ac4a245af80d634b206fc06b01bd15e60358cda8ad301ac463451380d61f62288c06b119d143e03588b48a1b01ac49844ff80d61b620e9c06b03a506c603581b0809701ac02544c180d615e20fbc06b03ed12a603585d6891b01ac2b4446b80d6144a231c06b0a21116e035850e889b01ac27f444580d6130220dc06b08d50ed60358462874f01ac226438f80d61f821c0c06b08890dd603583b481af01ac06b427b80d609ea0d9c06b03650dc63998a8486df01ac47a4367932a29dc0468a0e86b3299404689fa85f725ac04689de851726545c98b4f171e01e455b4265860616a2108c265073a0842141c7d72add099617d88ad05ea094e1b2823b81520d72119c02918f50846323874b05f600a463e8c7a83d71b5434641ab80d606ec43c41a580320a2c67241679a122852096d3d323ba4a7a080d3830fe6099204bd01502023f0404b90171e2a0426524932d1ab9040680a8097202e03248058e71020204241eb900d00a2307440e87292b563c52084c097202e17e410a8ffb1ce21544808959f103a1ca400080bd1e290406064849f2015034634c899e819339c401a8097202e48dc0648fc1041e29547eb40c9812e405c2df8f14817708e49ea40979ce23c5480a80971f8202ec805820f0aee3f5a05dc09712363f0204bc1e111ee00a44c180970aca1014807819f201a02ec6c2840918ce4c2c8098767274233b41eb8471202102ee4c1802f0be617fc2fe873711da4a7c12b85810426028e4ec93d2812f0784805872f1fae32bc109888c811727545258ae9068a27aa03dc06b15f90156014930b038e555c02a931f09c613cc03d808b012e2dd45f489b517ba1bcc051409780aa09b40e38055263e13cc9af8b8f011601ec0e38055263e138c25284a926be1c14aab930b039200a4689809701921bbc05d40c980aa4d7c03d8b5c817704ec5e08a76812f19dc0688003136626ac4c586eb0c7606dc91a931b0f3616c49b4880c811701549af81c9141d01ee1398055839201549ab8a0f26ce13cc045930b172e07ac5c9405581160154aab930b039201ec5138a25140628a437584310372283c50d85db256655b46c484e30d9a287c510863b01760e0404b8e30817728a433b8a0306ce000c3cd880d0bea344c98d407b81164c2c03d8b7517ce1bd42188b971772176c6c484e317ba028e09d8bc1151901ee03d80a3246a2dc2051c08b00f648d4051889714d9028e03d808b014610c405d8d89246a2db203dc08b00aa555c03d80a3086202ec6c48100817700a45d8848d09e6176a051cbd909e6176c5c9407b8f3a20ec3d187990e921e6caab8029000604ec33b84e9259e53ecac183e5085a2f94375807b124e2dc45da83670692106c96c880d0c720d6203dc43d09d206d40148431091a243c5b484b325660d240b386cd17d64c6405d8037019e495c4e8807b020a2eba045d557261607240148957136626d44d880c9135a03d49ab898b190a022c05140f580522652051c029136a028c4ab40c9805226c42798d890bb61232051c0290349022e2748677027606dc3d1879d0e921e6441d816702d24b3c26385af0c46033c2d980f480ab4c2c0e480290116255c4da89b110ee25b40d585d9082e028c24693570bb6262c64284e309e606dc91a89ad0f461e6c4e88beb26321d243ba85b302ce094c12a80370192015440b408baaae4c2c0e4800304224d5c2ed84e309e6022c5138a25140627845148a210bb219dc119832f13ed022e068800301162dd45f38ac917ba10c40848d13258504265dc957317aa04ec04d81b50f460654083832f1681022eaab808b0203) (ReplayFast.packedGroup 6 0x457c15c8026924b195c9358cf891c31fcc7d1434186820cfc33648af8992279423a45158a2a3e6a232c2b116550f161e29516888f119422346fb8bc624c205dc55d017507ae36581ea8db7154c4e146bb84ae1bea324c2ad1b85152e2a586ba822b192408a460b86ae2aaa01bc60b006d01f603e8924834b008c0d24537832e1b6a0a5c1a30295008600f802089eb14dc27a48a585ee2292380d28b115d136e0278700829f1b744704025804a053a14fc29f09b524161948b4a8c130ac459c43f38c120fca10ec5cd0439218600989048d7714dc43040a5824602920a5c197029509fe13f8dae85ab1fc416a86ba92d70a6c1598fbc92cf1cb4838495f981a2ca23d8c383039f073c15887b092bb1dd45f6495388f211940b2818d090525260e29518926747a463d491184d20832467c9ef1e59222e69d8f44899b24cc266824504823ba2064c2af05520322434c4090225210e947864b18a11c461bf92c10e211f1e1bf92c10f8d200e7da823721e91ec614d8f288f17253c92f8e89005e3cba39dc6f710850c2e00d830b0e751e26206840f09fa1412280c6ff0a011d963578364806f33cc79780371f8519162b9844e82831dd43c781408333066446745f1972e2d745078beb171d024608d8091295d156e01a855b18ca1d921dcc6f72b224b52166c2cd273908d6a9b85f1046a09047b240eb81d6138c0af83b88b5f10a44ae80db19e116764468af88a4b259c16e44df88622fc224ac8b30cde1492039c0730ae1123652a92cc8837353c1e28d5321450f161218c1285db010c09742db873a32ec49740058cca0b0417687890f161e04394800523b509c615886632841076e138826903b615ec2ce41db84d2084c10782db03b6159471283c483b7076c10983c483b709a416d93d304262b940ed86fd08360d5435686a3070e0ebc4d485af0b8a15343d888608837084c65d42db8426081c10485c50b3a0b6c3518cba85b7076c37e827b12420b542b282db07ba0f1655393a0878733c4728438b82260466181892e8227044c09383e0822700a426b80450aca101400d83d70226137c1e283c3071612ac3228d8519d6046424a438b878e106c2ff838a8837135c1e38da7008a159400d841b0a86123432891a70b46167c3538ae102c2119c573939d0ed61d8452b46a78706472a20dc5cf0a9a17f420d8e148227044c35385c304da0474091807a82271a9c2fe802909ae17fc34683d7078e369c20282730226332c07d831106061fc4401895f151e349c5284803900630fc6d189ff0885200e6ff884b1006291c2388868900702f452c89a71d891a9e01484d70aca3614aae94c905fa3c5c72443738bfa0dca27ec40909fa0f8c35686a70b8a004c2e688b90b96114427ec0290d5a101c27e85cb19760b623d8c40507b9114601480e08883321c50242d99cbe4e820ccc2e305621102013c0271da503a61c48802811f555c9d04027a276009c89e808f216e083c7bf810920d5009e04790b71efe02f422883e307c2009c868950b041e41aa013c4050b02009c44585a300c6076c12b9463130621349e98081051a0b6c16c91f5244e1d9c0cc840901d2544c67844519efe02f4017808f216e083c835855708a24344371852d005244cc4b187c5191244bc423894888a3124c7bf408f9bf224443d8913d009e3dfc01780bd00ea01a4393872b0e621ecc04784512252254c204913892a7057ca448956922344cc02789111efe00bc05e80690e561ecc22884052251244689e87b183e6085c2ba873d103a1ec48e0891b2251240e4888e848e5f04ec5e047118de61bbc601462b8e5e18ac7e782371fd5039607294a08d7709ec18b844487170e2c38545bd8472254a005c245001511de44686bb0ed50f1e1f184092b2505fe36a8fc4822717f42ff84d7042a170c2028409075a159400d821302fe4b141b288610a9a25ac4818fc50daa11dc1eb83c7191e05446f684590b7a1c4401181130fda316c221417f86ca05fa4b6c607083631020bfc9cf09ae0854204896d02fe41ec86e91671f1e25e4a85417f8bb605fa4b6c4d7042a1024233896b02c123fe2338449017a072e6ed81cb09d623fa4b5c4d70812176a4afc95f150d25a6a598a7087f70d8c9da869307f64baa409c4af24e114c6298851e8a17142c9ea477f8efe204a4abcf131cde255c8034965885a232a4abc0bd12ae3ff44b290090aca25a47df82170aae25b46048fff092625ac7f0826d0bfa17fc6fd931c92db17cc4b5c9691f7e155c4ab8ffd12ca40242b284931fc200a4296931d1b0a09dc204837c92d3255c7fe896514c240224b2c0bd005e17e408485511f7e220c4b2495792ae3c4a4b2c20f1fa9255e8038e6f0aaa37f244dc4ad11352296014801b0a6614f445247b98f4e106466b87b8929f00ec01a80411c9d15f62be8855856236a22bece850566399a005c0bd0aba336442a875d001650a216dd1f507aa15f416d474f9236130a0a0c139043605022e3d35b0e9d17063c39041048e40da185c5c10b8e33da059c76701660c2a4a2c661007a0aec2b8932f0eb614a4416925c905f09b441749339cca393c1218e56926309d400d893c835306840cc81a90e6e06c2495d2af0a091f6e0dd951889db09d400d835d03d6472a223c03d088d13a698484b8888f15c43ae873f0eaa1f6c15d84ed088e)) (q (ReplayFast.packedGroup 6 0x6ae1018a9f152e555c0d54203a6162a5a0b3c167197d07761aa8e4483572a743108a8883430e1c13b417182e21b120bac16f07b905c6158896a82df1594202842d085205bca6483ad094e006c215891f0e8e2b742d7416f87ba15942a0414989d62c8a08fc6491be5045e91684b3096a51c449740fd80561fb207dc02b111103962a98186816300ac67440ad83722662052c58f0a0101fe8a490bb09b63b6a032c2b1039e0a6c389405d8ed2200c11c82451ec500ae07d80fd039200a4015811d05fa01740328175015a01fc05284092912135c709878b14fa112411a821304ee087c057c5f3030d01fe07d80fd005604740328175015a06ec30e833500fd029601582fd01f603f408e806502ea02b4014827700ba0c0c431807f0106140c1664083842a1cca032c02b00ca020c2e5838a8107019402e802b0606218c10a826d0d6a0c9c03fc05d0056047417b812701f603f40dd81dd08b6150c0a38c3306450196015881700ca00ac17e811d01f603f40dd8029003602b4487820305860fa400e8149082255c46fa94b31989019602e802b05fa047407d80fd00520e2c2e685c5123e3ae40ee80ad1989017601580fb01fa06ec014801b02f205bc05280ad00ba012c35e807f08220e2c2e5891e80bb00ac0bc80fb01fa029405680650716017403f8029003602bc17e82f7102e1fcc431894b0d4e150c358840080cb00ac05280fb01fa02b40bc891f0b96212202ec0fd005605e409383e12ac900ae02e8269010600ac0dd80650622085c02f93d30a6636d2032c05d010600ac9ba80650622085c9e983df125d020e015805d26ea019448d83e3125d00ae02e937500ca0b3402e811f0376020c1c6802b0162085c634919708b603f456989b901ca0ab414d90cb116a3daa072c0290162085c07e8ad300ba246c13980fb0392006c072850f015e3402072c171082902c6041802b00ba06ec1c686cd023e4dd40328273039200a49e9820f0162469c646919708b62944399955d01c20ed407293428163020c02e820f0056047c9ba8273039206ec29f854319d60ed403d873302e20b84528402b837601741c686cd26ea09cc07d80fd039200a400d92e1022e4bcc107802b11aa2fbc0578c5119d60dc2041c11f00ba0d4c04180b10313210c16f40b1810600a400d80fb01fa06ec23580af00ba047c1a9845b02de05e49ba8273039213fc35e807f041e0e242bc82dd258e02c20a2c029150902c66808a690331020e0b7805d04e64dd407e81bb01062b4caae83b481070174014801b01f603f40dd846b015e05e413981c9274254842d280fd037611ac02e835302de05e49ba80290036085c1c483b509fe062428686bd0d1a1a5403f8c8e80cb017413980fb01fa07240dd802900360e7456f84b708d602bc9d0405d80ba02c4014805d01060194054821106ba237c3a78276810716a4185808281632b7c07d80fd023e12dc25782030162275c10b836b03b9019602e8065096e1182032cadf00b9017e92783b480bb06ac02e81c9028a2c8a02ec1c9028a01740d0862300bb07245d2876b00ba09fc08f80b100ca051407d81c9037600a4a90805f291209dc2fe85ff0d1a0f74204840519960b8416a81991c022f82170c0fd0376464457092632b39017e032827f01fa06ec014801b00be05e40b7846b05c2104202fc065041e1dac02e827f023e02c403281452322017c193c7330599017e0dd805f00550b8627f88f284ff01740dd91f907c20c9a0d5d48b03920b8458541a18c522f8a098c923112a0b941758b4880cb01740a281bb042e0194193874f01f603f40148277123602b405883df0342143a02ec14503760174032d521125d0176193805d035603f407d81bb021e1604014801b00c61f3c1da827f253d017602e8327028a03ec07e8029042e2b4c3a78065026209fc13b413181fa30b429981f080cb03ec07e81c9037600a40988065101a11ac0ba869d179901761938373023e0f9c45281ab00ca4a3c97083d50c96017471f41ab81f603f4014801b00c606ac94f43e786e6047c1f3820327a50f9e0e48029064e0dcc1eb811f00ca01bc4934373864e0c441b983e708af246c10b43e781f603f494f827f27a50dce1f18327839212e4824831107cd06ae05788ec828b00a400d8145021e0c9c10381ab11d90c9e07e8ad301064b820d5c029003603ec07e80af015a0514452826104ee4cf437c837301f6020c97984451b8a06f20a2c0fb01fa06ec01481ab08ae047c0a2821715a61d3c3b14145839212e408f820327a60c9c0d1817102de310c9a181450d6d0c9e9e9811f037600a400d850f09fe0ed435e85330a7a14fc03f832709f649fa22bc1ab039206ec8fc904907cf231401341ab87ce126c3a683e709360724436821708fe126c0dd9521039200a454782770a5a2ca454881bb01fa17940d58ccc87cf00a422b811f0fca085c10182770b9609dc1f381791091080e014801b04051f9622b811f037603ec07e80290e9e083c569876384ee02b4235884e88af115c3a6c91b07c5115e10b847f004e115c435447f84da382a22bc1bb026203f401482770a5a00a400d90f10e9a06ae20283e280cb03ec07e8029003602bc03281aa816300a400d80b108fd05160dd8029003603f40a28763029205bc4f280fb08ae12bc243840d0fca10bc633892e8573) (q (ReplayFast.packedGroup 6 0x11e477a83f108324f8c1f783ed1d5e164425d884d12fa0c142c68ec280a701d400f857d0ac207b43aa91cd1cf639d420c93e307da39ac273810113da0724581400384e2462400f857d01a615840f68755239a0024204840500b206b403a80031cf639e473a84bd0cb9000e03a83930ac207b43ae873f0eaa47348d981d1003e032c04a8ed5188a3bd477f8419019e478403983f307de1c34029815b0cb2197c2cb8057000502562b0815f01ee307c04a82d91de60034120823708323b84756884704a2095c14b41ad9df639dc2238ef880b309c48c4801f0afa034c2b081ed0eba0024204840500b23bec73b815f1bde025475e823712fa3aac96285a3109a1b0202cd189003e15f42b081ed0eaa47348d98075076e079c1f881ad12ae39a420c81ef27ea01649f1809704a20b0473588471cd90fc68e691b31daa3a7c20c805907da0b0425d897d1d85079e77a8e7502be079c6f78241046e3aec76e8ea906261b021dbc0750ac2007c2be83b71dea39d40af81e71bde090411b8ebb1dba298c75443b780ea10f48c4857d0ac207b43ad882d0eba1cfc3aa91cd076e3b546228e7b019610641f783ed0a56165c2cc84c70c661e6432c865f101d0ede03a91890afa15840f6875b105a1d548e681ad12ae10641f7852b071b331c73e41ad80ea46242be856103da1d74402815f03ce37bc0d6897d097613ba0d6c57d07fa10640808b0081a709c400f857d001210242028e8d1cce3a4c03a80f71d1e3a542048e931cce11e42028e8d003e154c7428663035a3a2c2b980d31032162a0d6c717042d034e2b9841901a606b2138c009081210142b2801f09420f5c1388e851d2a3a2c7468e930cc6154c2b980750832162c40a87b5239a0edc1f6847d097612f4a4b8e8e84e3159425083d700121024202801f007209c47668ed71daa3b3c2b9807508320e3439287550f6a47341db83ed08fa12ec25e94971da10e360228203120509c6004856509420f5c20484050072158415881ed0eaa1d6c8e6882d04e23bdc77a8ef10cc601d499785270a520fc466384e50c6109c601c82b10ac207b43aa91cd0f6a09c477e8f0700ea10641f783ed0a4e12ec25e83b71e0211f4a4b4009880a159400f8e4f1caa39742b0838d0942398c1eb86631cb610640048270871b393c00f8e55231210247308e4d08f2398c2b082b103da1d6c4168663198e14a4997438b8e521c3a17cc29b20bd0336066881085bf00ac655423585be288a10fc0511021060e01c94768227555c24b8b9081cf00ac363409f80aa2f7a040c3f50fa1007e089801f013e0e3200fc11309ae137c43484d90306159413682130bfa17fc139821504ea006c2d8801f0b46260c9b7822d0812008c04092df12da0bdc9af84630716058423a8908803f137c08984d710d2101426c82750306084c13982150be6087c2048303003e00648c4801b046a323c0738743087108d68c489cf08720c3447f82cc843f137c0898183042a135c434918909b2084c2fe85ff04e617cc27489e70e86025c17c82cd0576112411a88cf043d13a626f81130306085426b88692312136410982730be60c0c21cc9cf08c20b3421c8235043e34ec46744df8b96044a26cc113030609cc2e5836489af0e3408944619e5a222c7c843fd9ca63a8c11b8e828307044c0c1838c85b3307c44880cd1d7d060e08985cb0812044c4348273030638444f486de83033ebc79b8d3b1e99044e16c809f0052085420285650036044c26c84d708120eb40c08ceb1b0a4dcca6488691f8a24a423a8ced150e10b41fe8161094e119a0c0c4d705b2027c0148565003617143358029022611840c042e1893a0b82230c2d9013e00a423044d785b2027c1eb8029022605d4680830309ad136618182d90052044c23f818089af4e143148cec899300ac56e447f877a05d216cc21505b10b7624382dc88a7198436842d985b2044c01482fd274211fc10982771e2e55c405a88d306260b0c57c878b1c262534a3d883311ea1ecc3af8dfd08a511fe08980292742118617e84051cbd0b6617e80290226118420282d888c3044c01493a105ee0bf40148277085a3c5c230811315f111864c1811308c2052c0c28463080e13245c84461842a044c3a18407024e18445c8429780ea0fbc1f68527097a07f474e41138052116c230930b0812044c9b385652992361423f8297097e36241b3429788c2159420493672616361478b846108124c2c20285651b0a5324675811308fe0ec400c80152aba08549b983d1141a151414b924924e10a5e26c8adb0e3e2b540468bab046e072c31690e9052e30ba23fd36713d23312089c56502261282230d30b08c1113e2ba844e88c3027c08c445b89660f1a215ca6b15064c6453d44299402286498c8a1086cf0d9c2f843fd914627721f3c4e7011a26f21e7c0c50d12273a1e6c02b10bd0ee637b8b1a87532bbc96e86f719424e8428188f704ee55c49c1821307710e3e015891c8097012c1c7438d8b9604621c5c7f10e850dce22d83a900f50dc6383920e86d707147154355912e2fe208dc11b25c21b3432384e8866b1ec48cc43278c82185a185d557125d0bb601583fc85c300a46d184df17790b7e4718a30844b345c6cf4115875a04541124013802636aa16ec3cd079e14fcad7427f85da4d5211cc4ad08b1080e06d802b01fd) (ReplayFast.packedGroup 6 0x10142e185c904ea4b142fe85ff0a96054c065826d07ae4c74047820f0c9a05fc2c1408fa58a006c00f808f0522320411c820a81d303a420480f681d3172c2048275003e0584074891b139e23ec4bc827081d309d407440cb880a0eb400f85c904ea006c2e180cb15a5028e2c0801f0bfa17fc13680a281fb374c1b0888081d3000c074840904e60d9407bc01f01f5032e2ff85fd0196007c1f0858104da1534106838123ea315c32740e98b96000e02980032616236c202842d0b8a006c2b2801f093e279467b859d03425462029c05302de0f5c00f80fd00a605bc10b8405077a24cc07b405381fa014c070c6d70d9e1b7400f821704be1b92029c3ad00a615940f84053811e014c1d6820280a7000c2e28409080a4c2c00d8565003e07cc0298cf700361d9c67680e90b8a007c07086a30d5215a40ed8921070214b41338205113503a62e2801f07c2085c2c094bb08e9014e00f8746800704d4001849f01d229f2001c565026a0ec400c89e5093e014c204840519d6000c9628294800704d44f2849f00a625f4204936702c6000c4578366800755742b2813507620054202840926ce09dc21683d113ca127c029897d299236140b1801f00061f341848055096a2b6c08880bd10dd058e2048565299204d420289e513d21d9c0e493a0826b10242b294c9080a007c0b18b5b0269058e22d816282231c7c47281110395058e07e80e9150903f62b283ad03e103a62028565081203a4a6480fd0ece27a40228203011d03f69d08bfb01fa4e12074c4090aca4dcca64840501d2058458a816281d315942028d850812023c38c955d2992119c074956302fa20dc67640e98aca007c1d693a1085a1d9c0d1819b0faa085c07483b482fb10242b294c9080a007cab1817d16b6077c23a417d97f622649c24149891e4a7a088c0bd1f023dec7be87b91ead023e132845b02fa132413280290036102402280b90aca023c1eb84050b5e340458585cb0b8600ac09289f10dc218e4137814925420d942338a50811f09940be801f099200a400d80b90aca10140478d0119e204d2047c40502fa007c2648029003615942e189f30222023a132c9e502fb014c0f980b902f907ce029802903e609941eb816f003e006c2b285c519ee03840ed840925062224134852d1955076e13b81db11a109960f984050052006c029801f017215941e38d01081217141d6817508fe10b407b88cb0c9d07ce2e5805283d70ca419d81eb0645014e0298265003e02e42b285ff03e60f8433782170b0209cc136848f18ae13b424a847710c20cea0f9c275080a007c1eb8409014a2abc1368273042e000c0f9827101820a249af8b2285131dac375948b29022c0453c8aeb24b248241bf427192f6522c4ba426580a6099438284092611099605c8af880a700a402980b915e6014c2048405017210b495f8af880a710242b28ceb26e614ec20280b900520eb422d8d0108fe24a402942379566496459d41ef803e085a0bed30b15f102e600f8171099210240be8565003e46440cc80b909420f5c202802902de073c14f81ef26ce4c2c6c29373239507be5428ced00560f9c4b840b98812007c0cc9191099201140be856513ca00a41e3801b080a0a7c05c8217019607bc21683c304ee008c6c541ef8b02006c1ea812d14d2087470a833c81731024264817d13ca101400f9191053e00a400d83c70cde066402285650b5e4e146768a6901721714232849105c105f600f919102e2172c01588be826b2a443b3406b88e6128a023c047024a048c33740478606011c3f6806b008a011c07e83a6811f03dc1f0406b808e12dc548404780d60114023812f0e8e163c25781351b2610ba035c06b253a0ec424f85330cde12bc2c78029011e240410b41358052023a035c0730606070c941817d0e8e29fc095810d03862b7c2578459250601ac09a84b7093e14740148d930b3a023c71485eb085e101436e86cf0c5e08da09ac0df03861474014801b02c207bc09a826480d713749c3861300d508de02e8a7c83df1adc350956e83cf00a401581230c71070e18188990cde12bc0f3858f0806070a0f3c029014a023a0e1c7672ab60e5c3a34195827206520d6cd351a6102be6a182b702e6350c1588fdb0f76007c09980292a5633cc32180af11a105ce65b8096828f273c0a3833a82bf0864126413fa2e618dc122813e82b7147c298852081ef085c0658581253e10b410640d581aa0a22069c8bb0645033e12e820c8197018c1f0407d8706036ca53831302e601f40e1828e812b011431a4073808a080a002c29b0009016601484a680af4be421688fc80a713c450a40098b0e199c20d40038812101400f800904e215f48c480d3000615840f6875d00a6015c755823700b1015e8c4856103da1d548e683d700ae01cc11b8eaf02be11e407b8def1d5a37a475140738ea6057c75793e3082e4be410b40579cf639ac9f1859b082e356402b8e7880b33bec73b84791a99014e1389189003e15f40698009000615840f68757237e1d6c41683d70812101402992f900ae1c7c0d680591da23a7471c8f0080b3007c302805901ee0e344ab40599daa331c783405787ae0b72029c5a30052102420285650c4e2592001c0d304e246240048409080a000c0298efb08f239da029c71f003e15f42b081ed0eaa47343c0807500a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac0018edb010a3a1c227825481d7082c00f86631d9101de075813700ee171a075c5932b360fbc09d841d0b8d021672b8039010a03ac12f81e1099a07fc774820b0aae09d49e6826d0fe63b7a0ffc20b01d6097c77485f903c213340d540eb9db603ac774801f1d920ac465740eb83c216c42668cb11db502160428edb03c211246584085810a097c77440859d4e078411e85950416155c2fc85b910561d7c13a40098212097c2ab8ee9017a4f6c12f8ee9017a00e40f0873305821c8c3da800907ae454408087c52776455c23e83a1010a16b4201840108b21a3a004c1e104be0b04395881f0e4646cc39980291dd202f41f080eb03fe085c004852d04de09dc8f493d283ff078401c8213120e07fca298251102d0b0612f8ee9017a000213ac5572522336472b426f8be6148c137422d8aa2219c3d591bf0b7e08b47648ee31d0e200412ac20f1d3508b62a88dfc815b0a9488240078e9e09b400392db015a32845d340ad815a2372003c00705820ddc1b280ad26160d7a045c557011507fe04785f31106308c045c55120fd001e05682c106ee02fc04785f3045a1ccc003808b1eee419c8928d812199022e5258377011e558412a808a800f023c116873314960b041bb800703fe558412ac32b0c1629920ffc00702ae0b0413a808f045a1ccc4b181b9015a0ddc05f8a81281e1e6c3ba8a3f013617cc10581ff0aae0c2466c8757237e1624695856f04a907fe04785f3208e41fc0688f2d03fe41ca003c08f045a1ccc16083770be6022c003904720fe03442ca878b104641ca003c2c106ee022c10585f30aae0c2466c80390eae0b848df800705d108b616083770be61fcc116808b04160b741728557061200e41708d5d12320ba2184c20b0aae17cc1098e571e8a00cc0c342e98be6146a16ec2c106ee022c05680bf011e17cc7bb9067224a20e488e422d85ba08b2172c20b0be60344109878b20e620a481b42e1811e082c2f982131dd2061c86042dd811e182c16e422d811e1fcc116822b0a6a005c1d8840e83e307c40e48b6085bb02b449742c1815a0b041398b6716ca18845ae42c184e607de9858b60815b02b41398303005607dc42f40ad894a0b041399561015a09d41b2830304222be44cc8a7d166e284c172808d1eed0b660478c1a858309cc5b082750752284c160808f173a2e4468e858f15f20b8c11042c1811e1bfc34341d583a20754125429f853e555c5d1429f9752027c3148afa852f090c1208f9c852b1c2c2eb428989122e0a138c551005e215a132c5f9105103ae7c6810922c900d6743907b01a241cc83c846f006a37941d140d181d6082c2a880d120f23a1c69085f904ca419c688959e84cb082c7968e87033a084c81b40d19e5a0344075c25f20fd03461058e870b62067481b80d1012e099483b840320f61b8c075426584163a1c0ce90370bf234845cc907507ae4be420b843681a3082c743819d206e17e469080d1080641dc5cc907507ae01cc02b40d184163a1c0ce90370b62348483d841104e2099483a858107ae26fc35b80d12a1e22c2132c20b1d0e17e42a88d2104c909c62d8841104163a1c0ce90370bf2154401781570dc6411c399850a81a3082c2fc85b1133623ac06840eb8e6603aa132c02f273d082e138916b04ca082c83e427184ca16c411d426f811e45ac773826d04de164c2ca91550fe6437a137c08f22d6099483e85f308361c72132c91b041e3b9c8a48f91217e157c3f44003811e000a12fc08f0052000a11dd07d22d615747c8823b21be124c773423ba2d63e4483e841b047642fc2ae8ee7017a35ba11dd07d22d615747c880391aba106c9e686e322a9082e7c8808f0052000c8a485631bfa3b9a0fbc27503ed08268318f73048a44620dbc1b7045907de1d4823a83e73c84122903083bf071434c41cb86264814189825a838f023c68e41b786ea0d820bfc08f10c50446047920e81fb208c293888681e7156ca2940e9811e159ca4340bf81e602960e3934b0615028e014897280a70f74047802900a5023e047827502fe007c05280a3004e006c2e1866f174a02fc59b85c90bfe17f408840a38b92007c0528275003605fc2e1866f0bfe17f40518bad209102fe17480ad84e62d82052c01f014a09cc07d92db0b9609d42d884e309f22e745d38b6101d219dc056931a814b029438293090b960294139834f039609d42d884e3080e13cc0db85fd03ee19d40f880bf17424c6c5af40bf8b9609cc1a785b104ea06dc0f88429017e028c557826d0e0a172400d81df02762e2c55e816901fa1d144ae89a283e306d40dc8a0083bf19d42e582730b6209d41a781b7017e4c6c3a0955716c906de4aa8989133e265c0db9318814b007c13980a503bd05f60be8ba6817f0d3c05f8429011a10aa0efc5cb069e09d400f8a1314fa2e944cc808d06ca229a0e5c5c30b9209d400d896f0f2a12e40bfc5cb061505f65d281638c462be2057c0af1891054e29f8209234d04d60e4802b0fb5044600f88a5118103de03194dc81d303a45d340cb895a4a7a051c08f003e028c96a806f003e028c96a86be8147028c06540e990f229f2065c01f130d028e2e480a2811f023c261826d0bfe17f42e185c904ea006c00f806f07ba38942c088c0811f09d400d85c30b92023c3ca801f111d023e9af808f04e603a2047c3ad0812) (ReplayFast.packedGroup 6 0x97c01183dd26aa005400b822e85f3007c08f948923210b7e04786a905f10a4e047894100460a4c16f82f98dee114216fc2930b8a173404789410046007c21784508527007c27e85cd0b8a1aa4351829300a7023c02989408527023c12f84c1074652ec1c080e129121a1421e42919c8221aa144c01f033221b46d8422f8512023c00f85a908a21ab435186a90ad2134ca7984f5178d087637885fa80bf0a440134023847a008c117808f113a48b457c4023843a08bc00f8023011e464444e821703420e2402f429188ca0be202fc01f011e493c8f4850d1472017a117c23d003e08742968269003e008c117919102e209fe92782de845f19bc3b5924f025e00ac4828cab1165008e011821d803e09fa011c23d0045038e00f84fd06f9008e00f866f01c60a4401182690439008e2d1801f045e00740118292843b007c047821c8523038c00f808f23d20876296889c81c7038c18880e3003e023c10e8ae504d25574675892d042d0876071808f003e085c285821d267a33ac9b082ec843b023c9348291095233ac354854681c7007c04780e319d61a0c30784fd042e087419e850b0ad2493c097832524d10cf6134837d2801087600f808f042e47a411940e3803e087416d821d003e023c44e80e3042e11dc11991a681c7007c2e684fd01c60cf46218f3e843b007c04793b3042e0d7c278835b04660d9428585210d121aa410e887c86bf0e1c1c4826923d20c52174c08f003e066c05a927311390a2e047894084ab23bc3328936847b097c1f1423986be009a108c08f0b9e532451d415d86d22ae45ce8b5100f229f20a3c28b14ed04f622e8a8081bb01bc650806f027a037412a413d84e609dc1e382c104420b8206ec4f704e61be404786ae80df01bc1e382750c460e82037c06f04e6094a037c3c704ea0d3404780dd07421bfc108839d05d209dc377837b0f3e1e14181869d2b22070c1b394b100dd03761e3862304e903260689072815f0cec1ae80968043198c4ab401b8ffe04f49af80dd011e178c60d886306e2006c09787472506486c28c83d700de20bc0dd892b04da1d3c283813306ca4bcc4e78239012e13740b0914722b6032497f401b8042023c1b885e30c024d7c06e8d870be60bdc136874f04260e140ae8037026615ac1df823d028e006c0c282cd015e2c2c3ec834d16e90efe2f980dd011e0dc409983bf07ba04841ae853908c3108c207423d806e08f21dfc03706ca273c11ec20b0006025c0c390bb2b6e40da0aec2130e9e023c13680dd1b0e178c41b87f323120b34072c08f0be631cc59880e502b50086047837100424d7c06e92e307c61cdc10a815d080602c20aec08f06ca24ac0ae42359c9a3c340c38f208043126c06e92e30e6e54740478d87025e08549af835f151e178c01083ad2356100c279823502c2023411e8fb3128a3ce21c2c3bf12690c8e05e8e911e06042478240dd8a76023c08887050df21c1c295853100561b2c2f180210be61bec1d580d901ba036c1c2832302ce374c001820b1236034401980091f2646642de846123463d6229dc08f02221c1437c802b246114c60158045246114ae08887070df214a601583648a4f071417e91f8855707241b240c98192149c83682ab20f5149e15a82af2241032680e8fcb0192255a292c1b9058100a6014867a8a4300a42f641db8052076a0f5c02915e5006e00d81ea816f00a405b447f805211fa1b5c01b06d50ea601483a88a3f00a46fb4115803604520d0c029034105d6014817482df00a40b7451d80361492048c01b0121145e00d873a888300a422043c380360f0a289c0291075142e014874a89c300a4270450180521ea217dc02905f50a2e014828a82cf006c0b344f380362a52278c0290fa9134600d84d089df006c67b44ed80521f8a25fc029097d087600d821c89d7006c2d5445d80521172225c01b089513a600d8cf089bf00a478b44d980361c0226bc01b10e1134e00d869a898f00a45b544c3803635da25ec01b12b112ee00d8d0484c300a413044a7803624f2252c0291419128e0148baa894300a46ef4495805218e2248c01b1b91123e00d896e891300a445b44798036342223ac01b09a511be014895088cf00a492d444f80523402224c01b1241111e0148970887b00a467644398036144a21bc01b10c910be00d88b8885700a46434429803632420a8c01b02a1107601495708833006c2f34409805236521fec02912850fce014938487e3006c33f43ef805221fa1f6c02910f50f9e014897487a300a44bd43c7805225da1dbc02912c10ec601489848747006c2a643a18052271a1cbc02912fd0e36014896286d300a44cc4367805226da1b0c02913750d7e0148da2865700a44e243098052263a174c02913010b96014899c85c300a44d742dd80522732160c02912b50a7e01489ca84ef00a44c6427580522722137c0291325095601489bc803700a400d419586d2065211ed02f205a3c7c0848fca83ff14b43f94035806a082c0048f8e810b010c101403f8b6603aa001c0851d0e08541058003007d03ae003829e807f0214743820f0a2d000e0428e870006010c01f820b0bf24d54774403f810a3a1c105820f1d3615d401f8edb110a395a01fc0730007082c0018ee901d63b6c01f80851d0e099412a40eb810a246c74340038052000c76d803f0416)) (q (ReplayFast.packedGroup 6 0xb6413683ad051601a40ab87230e4e1c3439880c7107e03fc12f841b03e60a4c0668208840b023c102840e854f023c2f98f091b023ac2102c08f0426085413681330fe6097c14a82a7000e32c41f183dd1d2a081481f42a7811e17cc8bc90e51b02421a14ac26d051105b645582a502d90a4ea3e837529550a2e01794a48513023c2f98fb71cc63cec38e85950b2623847b242879d2a0914731427b8e9e085a12fc08f0e9e2cc2117c3e3042312b4a19420587ae1fa484341ff835629d4218838c830715740c141f18576255a01dc1f11d0a00ec765825f1db23b5c2fc821100763b2c12f81f1040a3b642c981ff1d9d084628d8e54840b39540f88e8500763b2c12f8ed91d4a165476b85f90a3507c601d891b1d9500ee0f8803b1db205bc05141f180763b649858012807700ec1cf81f08077083c1cf8e991dae3954765803b04c907c67428e550b7e3b2a035c661259a1fbc03541efa5ea1edc16741b383661fb20f5caeb15da07ac985948b15e107aeaab8aec83c72bb49af8ae883b7049424a41d389b2081426b41c3896e2be2059c30301660ee20d9c04707c506c60478d2e833305544034083803e020a0c5c08f08510606256852682fb06e40f8416f88b6004a0b3c08f23f5055696e8012828755f44a94141802648c2086c01312d103a619c81408097012c0d840b186b20ec2054c47b16190246328809080c30b8c0dd802b05da4b8c1ff80b1021e140c27c844d00c203a405481c320360cda074c06103c602c2030c02b05da32e40dd80b109f24b8c1ff844d0a06043c08581c900260c0c03085f3003632641f0886304da1d3c29e853f0b02252ca3e918901d20434221818106460f1a086c1ad2312372c3cb947b03b2154c0c3810908be3d2a074cb0b17c2372c071c6610f2d0186058850303921c2c0dd80b109f200ac97183ff089a140c1768cb9021a043c08583e107c60eac20183ad0922050c1e18061193253cc13d831b0d29037e29f894a8167555c0094053805604ba00cca13011a0da2009c01901661734029801307920fc40118487011e037c44e85ef085a10140748517003e38ec27e80e3118a11a2071c01901d22e4206fc0190166014c2e280e90b9a004c1e483f107961bf42688023090e007c27e842128ca109c57283a30916123c07186b30c2e0e1c06f81b302aa005cab24013803202cc2e6801f09fa014c0479383113a1bf40b3801305d2062a0b3c01f003202cc04780532706227407183070dfa2b9471485c50b9a123c01186a30ad20e1c20c9255051e13d40aa850d095e0064059808f113a03a42e6801f03de4cc44a440e980a6023c23f40b380a6023c23f80a28033007c00c8053016603a43a3821081d305f400cc0e90046076c092948900a606640b786a30d5217342e2801f09fa006404781eb113a13bc05a85ef02ce074c22483811c2608bc4368469161508be00f81cf10da36746fe890283d709a40298199004605bc00f84fd03b62b9420683f906fa049400c81eb084a035c0aa850e83d7171407485cd0d461aa4224801f0332014c011816f03b6522471241db80a603a4011819902de0ca42e6801f09fa0064047874703b60e1c1be82f302561134369810b021a1a1427484a70092083c13481750a01076e02980e90332173400f80230e8e059c28c84fd11124a0c25b816f0d461aa42e2808f113a0d6c2f788c908920e04342887d04ae05d4585416f811e0f5c0b74199803e06620bac17512ae0a6c7f88fd3271239b20bac2a70566374475a9389215903a60ba80e9004505d62e685c5003e13ba074c4b9011e1142070c42b01c102063798bfc803300640ba81db010203a41fa840c81d3007c94f80e9042d020600c808102ea0f740edc08f19d610142b293731f8905d60408019011e008c02983f502ea48bca3283d7099d020600f8081033317142e684ef0972008a040c019011e33ac040859f0b423f12040c08f0032007c2e78567042e4b54040828a81c314942204019833200649aa80e0834b3fc41438fd881c313dc0704199833213dc0478ceb24e25574203801f250605f423a419989ee02ca0bec56701c105866008bfd06aa0e82070c0b30046028c04780e108a20584029801f042e557421681a10931058601180a300a6023c0ba801f01c211441eb80b319d636b423c83f5080e012426181610daa490c18b81a502e23894134884b0511058601180a300a6023c0ba83d71b5a02cc02484c3003e085c371840707820ef467581611c4a06841f5843706c5058613482010529038601184b7014502ce0518023096e008c051808f08a202cc029817519d64eb4a4483d7082e007c015840d07ea108c0b0850f276606645858cfd086a30aa059c053011e028c0ba8ceb00464eb41eb801f02f2101c3c487c106c5028e029808f003e028c07093672aba101c497858f016503860518053011e007caae817d0e060bd42c795911202556c2d08de10b9d028e05180551721028e02985b101c2028c57f8af915d206e46c48af709ca558498c40e1804624bc25a862d174d014e04780e11282014c18540e1804612dc029808f01c2008c25984a081c3023c01184b3089d014e011808f00a6113c25981ea80a74c2c149808f1282173411782f90046014c351808f12820b7c2e285cd003e130407081db042e10e412b8e1a845f) (q (ReplayFast.packedGroup 6 0x30407891cd00ed01460478fa10e9e17cc7ae87931b31002e00880010aae1d3c003806f00ce09ec00d808f04da17cc05e800b181244c4478902100a21fcc3c993da80a3023c8bd88510f26090413091510a6e143a000c74f00de09b42f98051017a000439387d3087501c6527880880a3004404785f310e63cf4798839119f215cc0288925102a3c2c3da87a707763ccc23e87f31e4e32d430192770c0a3cd2037c06704f6001c00d80ca80cf001c25b874f00820b8c003801b003a09b400885f326be12b403a82f700ce154c13c8071058a0cfc03d8379018201ba03dc79f0f361e0c3ba807b0122061c0188033057902463cf878516420b24a8382cb031a2b2c198836080f7211411b8623168901d63a78007003600740bf808f04da00442f9935f096e12b402080670aa601d4171812702520bdc090807109aa07643a191cb0a2208641b9861d00f602dc37485911bb20dec67c85730f3a2074522876f283e1ca405e870f0066092203ac74f000e4d7c00e807506ca46440384075805605c4038cc771645019e003806716de00745bf862116f90106038801d011e010400184cd153629bc1a18a5080830074038808f008231cc54d8a870c5a2942020c01d06ba01d4038808f04da1fcc189841102f20104a3d8b0a8083023c03a826d0fe600741ae8313000e10440bc817702fe4b5c02083ab00e2006c0bf826d28f62c8ca4581c7031612ac289832680eb00740344071a6be001a034c365139e000a033c671038d0106008808f0be6019c0348e97008201c44148ea080e3001c1f1801b042101a6033800707ba006c00885f300d2253c13288871cfe15b407b4069802217cc0208caf0bba23e43d591bf0c4635e2033c08f1d12004477781091cb100762f9801d01d500f62a98b2918e61e4c331926e803b05fc0b3850309ee2f1433882d90bc24c2c37c8111011e09b400881bd06b600f413d8069025e12b4a1983ab0bbe01c400e82071ac601d4435806680eb2ca44e9862a80e3083414692f280d3470c0a7809529b900f628182d906ea1be401e81272386330408e942b07c204540d8403d8df24c2c5e2867109ee140c17180670426023c0088553037a17cc8c480e5039600f45f0876b146203bca3d8235017a0b4201ecbc5011e06f437c918904264c2c27184f70a060b8c03380e5039600f403489f103c61bcc06e872f163101a6071801080cf19b45378a8714a20884549403d84262f1404781bd0ce24c2c090812905e2039401cca99150e18a452840118e9e00e474a80112116014401e908f033e3cea01ec039011e1d3c8518dbb20a6224c79d4011800e004413d826d003616040318149253e537425683ad040604ba01cc08f007a3edc01c82a721ee15842494039811e00f47db803907ca004413d826d1e12019c03a807102fe01a40cf92d7003645f40a483d712fa04b203ac6f90222019c01e808f1e120044136827b1f6e00e416c817f178a01a40cf8375075e358ca6b83ab22fa0e8c00e828d029101c6033803d011e3c24008827304da09ec7db803905b2067c8be858127a601a400d83ad07560f5c0a4929f025a0244a5d89cf045206dc1054069802209ec047803d1e123edc01c819f22fa160403383e525f2015c0d48737033601cc0954067811e00e41f2840e807b17cc01c85930022013c10588390aba3e0413980691e4230143ac920b0b6e1a5c1b2855d0be600e441c80111f0201a47908c050eba1cfc01e859300ce07a412f804f041609b44a383e502ae4b5c3e594351f5225f47b940698be600e42c9806703d207840478011009e082c12f883904e601a4104826d128e15741f280710d2e00ac2db835b104220ac18287810ebe03549268fa909923432038c36502f24b6c96b884b1f6501a601594a680cf17cc0088039056220e47c0404f8b26090c38e81e9055200ea01cc08f007245fc6dd90f71f6e01d404780bd1e1100e62f9804f1b7600e412f806701761654415851b0ebe4d147cd40679b76019a01ccdbb0be6100c12f80690b2a43cc7b280391b3501a613681e10be6146c144406799624392027c04f048a3e8a027c5f31f46357428d875d0b22165439a90ed155a01c49128efc8023004404792f1009e019c0348011011e1044033804f011e09b43f98213054e02f4049855d092635bc8544093a1ee01d62b093e680d3023c12f82451b7645fa033c04f03c2019c7d1826d05121fcc12f40678022023c978404f840a013c48d8f3a809f013c3a78e94809f1d3c008808f214609b420882130fe640fc829804f11250046008808f040a1d3c1398f3b1d2a02f4201908f00ea084c81f804f018e019c20d8d9105b209b412f82930412164c1c9802f000e01a400d83ad0e4607ec0f38fcc80cf013c05e802f00ce4f02008c0c7040a1d3c20180111cc60a1c0c18efc8023024c063855d040a09cc109808f0e9e0b6413684030066033412f824505263e8c7a882090726164c027801127be1d540fd81d71e4213247d44011802201c4115830502d90336063855d040a1d3c13684030be60a5438e8183017a124c2c8865b034e43b2049c0c70aba0814139874f080617cc10583c5052a33640c1875d0eb23bf439a920b017a024c2dd8349076d031e2f980eb011e0814201917f1e123edc10990c7009e01d41c9874f2146074405e941104e6) (ReplayFast.packedGroup 6 0xe1c1c483830096003402d805d00c6080c25e857f1221018e02e80130096010c02284b7095e4b54020405d8092015c009800d0706012c031805d0026080c8fa851d09720eac107856a80b7005402d846a80c7012402b8387041e018c0678911002a11aa031c0570096004c2bd819480af0124009800d0196097402b812508d60176022840e80af084c337804b0026083c0b98149025a084c024800d010e09fc43a8185107a011409f404980960122004c0091f09012e109820f0096023c12b820f0426004c0258055232201cc552404b84ae032c35d831303160e244a383af0a6e0ed4009800d081e001c02b83d723d10126009820f0e65001e12b8101128e14dc065818b01be0e2400386c2807b05c402a400d841e00f4006801f00264c2c203840526ce023c096804906ca070421b400d807a1b8c0b982e318e618ac39980d525062cc402e8793009609f409987c9001a02a2025c58100c60b8c20183d70e2e0f4c025881b038a062c08d88c480bb195c2b987270e5619cc39887b3103e1d5c8e0873d029a09f482a8f3d0806056402e40d58dc600f45298172808309f45988c7323821ecc395878b0e1e1e4a01ec02b0dc6010406a801302e60b8c39980f9070e053c06b8b3101fe00b401e84210329053e06a80130dc601045988173082e108c3c98c7328a21ed440a86da81f31b8c06a80130e6600ac07c804107f2035400986e302e6032c0158c732706053c1fb83f5050200b4022852f04fa04cc1d287b30f5e1eac3af882d237e004c13e8b310e6614142b586970d4a1aac33188e9089635ec42d40d58dc603540d993570e664c2c29441b38372035698580a30dc605cc17180d524464b5206ac6e302e601049c180cb26ce100c5988663036501060db80dd26160104aab80d5023b188408e41c780264c2c05141b9880e176a0dbc1b7045d06563998383071205cc02a819501b601920dbc6e3080a0eb40b9820305c6019402a419582e60b8c399805505aa01920b9c213165105467fb8ff11fa615dc73640cf80b6033a04ccd43056e05ca047c88d00a901ee1a68055811e0264047930b0caa015403d948b013d04c60e28301025504160aa84fa811f015404740f7836a065202ac0f715f2015424b876a81ef015404cd5570ed5015602a809926160f443b083e681330f1c02ac65500aa2be407b809907ea228c5858105075a0544187948b1645041600983d901ed026602a8099020a07ac0c08af8820b015407b8af9013255b41bb80ca8133015458c80f715f210c432a8b1301320ddc2218b0b087e041452880cb270610b41d983e5090213143f589f10f4a05546538b22820b10fc31d87fb0ffa1f9c3bd8483073212040c883b32706202c48a8aa8813307ac02a8b131632004c3788655161610fca458b230dfa4dd42d389f115c6139c1cd85d10bea17dc303918480ab1954985892f038e07240db8d8901324c2c218865500aa0414a458b1c820b4c2c0dc86f10caa1d8446b89f5162e18ec21f849d0262503c3cf87a30c3618943f388410f32120c24086690c2a04142c2867d0f7904c61bb930b065e04c20dbd30b086206da0e3d35703d5026698584310caa02640dbcb070c422c0204cd573013106ce3c587931662191413e4083842a0a12033c067011a020a0ccc05501cd059e15d901e82ab4dd42818155042a03ea0aac0cb0362059c96e815503320eac0d9805d01ee039c238862921e203341eb81d283674b7407241b18a064dfc9304167819617bc0b3811500a60f5c0cc41a981ce06a4066411b8402046a0d5d30b055506a631480f6834f08f4051403f807e06864979557174d067e12880ca800300040ff4161800205820a3c001028d02060008080833700040d94029800200a204fc001013d062e00081a080b3000402c4187800206aa0c1c0010f8d05fe000871082ef000440b416d8002247a0b3c0010bd1053e000850a8293000411941458002239a096c00109d9047600084be822b000426f41118002131a086c001094903de000844e81e3000422340e7800210f2072c0010289038e000841c81bf000413140dd8002250206ac00107f9033600083f28197000444e40c780021c2a060c001179102ee0008bf0816f000451740ab80020caa049c001061102460008a06811f000458f408b80022dea041c001053d01ee0008b2680ef000449f4075800224ea037c00117f9019e0008a3480a300045c0404f80022ffa023c0011805010600084a2806b2a8451b82dc803b00ac0ed401b84de29cc0468a0a80230004023400b8542000a004c2971e5d00061398000800f098427f82d713510006003935f0e9e001c00083e30082007416c800b071e102c1b289cf0e9e004404785f3011603440198009030e3d1410984c9025d002e3a7800700020f841f18041003600740bf82d90022023c94f827b24fa002c01a82ed01ce30b408580de806b273c1b2808b01a2020c00482311e89002e003801b00020f8494f826d182a0b6493e80010e9e001c1f1801b003a09b400580e7015604344e785050069002e3a7800104f60074030836480031d3c02080110be600042ab8033001633e41c5881c8017002c00880010aae001c037806704f6006c047826d0be63dec6418fa100a21fcc1308f9f009e3e1c20885370a1e138c78c82af029a343c4788755009a)))) (q (q (ReplayFast.packedGroup 6 0x27c023804d01cd014625882e0809b032c0038d6d04321f8429640478ee21e849608b6e807f18ec055827707de0fb4960879f0fce040c01f851f007500fe40880a7009a121201ac0cb001e00d427084b70066119a01ac0cb0966003a017c259008604946c7401b84a200b4003820b000600d4017801b113e430200dc20b000600d400d80b3007e17e4033403f8cc6082a01ac251005a001c7c98f450aa217e49df401b84a200b4003891b00d20d94265820b00363e4c7a280f31f09006e01f83650996082c034891b00aa003c12880470b66006c17584970069011e0168007083d00fe1b284cb041601a402a800f008e00fc0498051011a0242028c251005a001c7c98f450b6a4efa01fc20b001e094400382eb007d011e02882eb092e011a01fc523102a46cca298f45092e019a019c62900a900a615682b3012d00660168ff91f7a0914788400f84d2003c00c834703420cb4014930b16a2140c9bf4029868e0684985826a803307dc0078087069e38845b0400f801e033c0be803f010e01040148b61085a4c2c1fa8e2109121d02007c0cf007e010432a80bf01d6001c454879d0ede003c0d0930b01ba35b400c815e801f00fc0438251005a001c00780d7218a00cc6b98f0481af003c3308040801f00fc07580410caa02fc06788a90f3a1dbc0ea87a1106209440168007043a175430c861f00661d548d985d3001e07f486340338082187c31180cf01d6195405f88a90f3a1dbc3d187390e9200fc0be80870de2001c01980d7043235b406e8e210219035e126885d049500ce0468c0f03da15c401991a4819f01041b4930b0342188407a403f807e033c00cd30b000e035c00c937f01c6037200cd30b0031035e98585030031033e01f930b01ba033c0038d6d085a4b24075803f261606c402086f1173a09ac509813b2692139c5c840cf83ee00fa043c0410caa02fc24d80cf010e035c014408781d617e406780872616068408e804081af03ac02080dd261600fc0d0834701bd033e00380d71ad9021e003808701ba35b405a80cf01c60c642314087800e021c0208655017e0864067852d0652078412587710f4232b45b040df8de20dec3cf8841106a270206bc0410caa09a405f80cf01ae06ac02a804101be188c0d040df8082195413480bf01d61bc41948b6106f61e6c3c780550652029417b8357036213ec59b8b51250a2e7206bc007042e0ca410c81ab03c2010407586f10caa2d841bd879d0ede092409a8018819f010432a80cf04d202fa067c25904a2033c10a8463024e052c02a829d01ab00b400384cd2312227c48385c0819f09a4128802d007601541e68c35224a033c985803e819f001c10590b51eee284c0468d06816300b48888f6d048a416a056cd9d0c123682012c383004902a608f8054801300b414b8009048e4222052c0cb04b22364231407b82c228c202bc02d01923e14122914a808303ac020930b0342015c03d95570e1202946278b5304d22aec3e18192814b0104aab82e5261606840758a17112e10c45cf8d89171101ee020930b2abe001c02b821700824c2c01f802d00f6000c10590c100b6155424f914a80f7001c02b821703c203ac020930b03421bb401f80a500f60b945b2817d017a4af203dc07b0081029601d80bf00f74c2c129405780824c2c0d0805700f60724034407b870601ec001405780ae0bf417280412616068401f80eb16ca05f41a3817f08621e745c4876f022a086405e824c80af0104985803f05fe032c10a825100aa558402b80a903ca0a9405240a980820bfc9858215007e00b400390412146364402d40a5805a001c05194ab0412016c85940a3805a001c598805b02b501065d283030081019615880ac80832e9402083a90096009202ec2af012d00f601e87470da501065d2802d00ba08540208065014609a42d3893881472e9402e8065005a0854020891b1c0616a432086f72b2219bc05980070196236412c86870a1e2e4422a8fdb0c86016ca954065800e019406580879ada0372032c215008200b448d8e030dee564405982830fae22b400385a727860194021887707b6044c0d7801900d738bc7a487c90a2a3de2032c269042a010448d802d0b4e16a4320866f000e044c098810b10263f6c3d686432a5615dc05882fb043611b2031c065165101765d280071185016e06582510aea354202bc02d000e02cc1058003007e41fc8608b350d72514a025c21500810126395881f1c71010606e81e1000e01040658d6d043203ac0d086ed007e2d841b483470d224762020c0410092127c0a040498fee00ac4a440418082246c0a0404186520d4c134891b01d600b420783f502b900b60b781c6804b001c10b400d84360934074876c800f00b49858007034e12cc0514007842600b400682570092032c91f804b11fa001a006c213041e00b4985800d0e6631cc02080cb04ba2cc4012805721e201ac275827c80af00b425980568083015c01684b30081015e052802c809700b412b80cb0e12073491f89470a6e0cbc2864049805a095c024923f01950126016930b06261aeca554041a45a00b61078055005a012c0098173056618aa016c04b0026015c1bb805b041e05cc8788049005a011413e82692a622cc402083a50cce4f4c3d982bf0f1a0bba024c05b0092015c025800d07060daa02dc04900ae) (ReplayFast.packedGroup 6 0x5b40c084971c8a4d5c00981df001a2a3c01e93c3041e00d433680550e8e018c1b7817501de190c7ed805f0f75018e095810b0e8e19b402a80130dba1b5c6ad84f7089a185c0ba8af501de190c7ed805faa5615dc0d2403d807a015400e926900bd00d602a891b042e500402f801d0079003602a805105fa0714001812f152249a436c8062800b125c17e8005030e000c0299357016e0bf4002818700064d5c055806f011a0952002c2fd26ae00340408005146609d46008a9b011a000c12a400581020bf40e2801300d6001c00185b3025e47a4390807706a2021403d84670d263e0c7c98fb11ea6399406683fb000a12341fa806d010600d405840858b66000c00982b880ef004c15c8a3080d702043368a9903020bf4547805500a2297c173802701de2a1a006c06726ae01ac8f4800d058901ae0c082fd002601dc0358a6716ae000c2d982b880d701dc042806b14be2d145a1808680d701ac54c8621150d01ae001821b010e014c035863d1461021603b83a1118e000c284823880ef09d45fa8b4716b22a6c04d8107164a000c3be805301ee28ca035d239160a4c82033c06701964d5c03580672aae0104521406780ee019c52040818056183203cc007021e06240954077959a01ae02a86290fe9019e32a84970081009e013801d12ad0146179801d23d1013600e808e808701543a18185013100060188000807315848c9401d80aa00ac093812500720134021891b2662522404286d9041e46bc299854f0a6a4a3c0d192a100a2019c00e800f04d22974535831f19561f745324067816a032c08b928f09361054207814109c60fd446692730652051c0358629008204f425781f480a31184a70404da6c6001c01c8a7700aa1fe400384b514f900e625984b7000600e2023ca870c522a6201ac0450992100c25d4031801e032a017c0cb001e29f2010c2b716c5000e00680cb000600c401080850086049401a8047007e00bc23581a31955011e0018021010a00c40068329008e27e201ac031001a00d2023c3cf01a500fe10a80cb00363dda010c00d000600c410a84b301c212b402a891b00f200fc01a806700421eb422c8050807f3a0402a4021805a001c01d8f811e8600842ac8f82806300340018215096612dc023802b03760f34720803e8043032c128805b113e00c4010403f842a00b402a891b1c0621b404094ab00ed000e25984b7001a032c128802d000e022c04880c7007e00ac0dd805506ba0cec057820b0e8628f40018031113e096c2a4403f81220034065808b009a12cc3a8803f01e1024600680cb01160134259804700aa01e4078408b800e085c25984b7001a032c090812901160fa405a81a88117003402a84b300f203c402a81270196001c6b680b5014a118c18e874280f30d2c01f4077800e255c6e8847b02e9014602a82e3000e05c4159891b05360542027c02d0c560acc5944033805a018a006c4b3092e01dc0068269095a00cc19c813900a22b3c5fa8275009e300431d808d036a026c59280e90ef21d143f3816902862f8a028c077006604e419c8269004a015403c8acd081201442338be101d203bc62a407984d21bf402a807700660ce401686870c52027c3fa82e100f22f5a019c08b16ae00cc5aa408b801a0bf44668cbc80ef00340128a3300ee07744fe4077804a02dc160826913c62c943bb87910436003451986fd005a01dc0e18687066628b203bc025016e003451984ad145609a44f182c1164a1dec2ec836d0dfa00b451886f10c761b2434086871459003600684b3004a0bf403b40878bb20db437686790efe2c9203bc0b705821a5c0038431143a115c0a0400d8966003424b806f0c460152006c077001a1884170400d80ee10c42d9808d06a209a4256800705fa00349db824e801b16cc44b808d06a21db43ba86210fea2f5c5d9809b001a48e41fa8b5504322a2c3e04077892e1a5c0128007019a050417e83ab075a3062028c1b5096e0e82012c269004a00b40288733037e00ac0bd4051804a08541e6402586a6014401282691271014602a8329005a01444af82b3005618aa028c02d1236380c02a838302ae001c028817900ee021c956803b1736255c3f4868b1ed1021e01682b305363c447ef823f1ff102060168007255a00ec4298b9a80ef01440bc835305e64f0a028c38301f5011e0b6800f005a011a026c0072989011e0aa80a0807f038401a80cb000e00fc026809f008e01446b682190492049c052805500eb0aec04b404d807e032c007804d096e00cc5be404d8196003c070804d05c6094424d83790f3e1f9c3c28033096e12b417b806f17e62d1421881ee809b12dc01983a0807f038401a80cb001e126c0338075009a09dc25b84ad0dea0dfc1d083670f3e1e8c31d87e70e92050c13b837f0f461d241d0934902d604dc076803e809b00d407080670196003c03b84ad16ee0444216804d07ca1dcc3cc84c525922de203bc075006a038403380cb001e126c21886f506fe1e7c3d1879d0fce1d243b7804d096e12b45e58bbd0c7601dc0c7819117821f7c0b240778c76244c48b80e106fe1e8c3a4879f0fce021a03ac03501c2019c065800f093601dc055808b00ea12dc2568183010201bc05d879f0f461e7431d87e70e921dbc02680c1013a021e061814302062f040b5818d026e03b410f848480cf)) (q (ReplayFast.packedGroup 6 0x5c01580490d3d00060068053249e000c0cf8055042e002400381490336296c00089e724ca0312014c0130062000c026891b095a002c02a801d005100c60058a7c805300a45438dd5015100ae8a582711f09009e86090bb045a3d12007c00f00cd001612880048037006c033402184a2077a000c00120cd007e00090708033000482240179f1a45141169164802b000410580c920fe08b479640119eee082c892822d2235000e00680150022083c00b8003003a246c00c80cb11321d1c148886b03764a3c97094a72651006600e80550936009c001930b095a1d1c54380ef0cda041438a952c802f1d34008c00d0196085c0038201030e004402a8017096e296a00bc001001a259a008c00d042e001c06582010cde21ac2968010802b125c00a8003059900563a68055001a085c12980010196001c1008187001a296c4b34011800200ec8379071208a3cac396855100e1003617e800d005e4c2c08c400d85fa085400a801d2312000c006801507ae004400b938302ed005e25b81c903510036109800c802b0184008400d8266003400a401180aa004400184b3096e011a008c2fd07c6005c0228203042a006400b8055000203440918011003e1b840d192750189007e00080d108de282448680bd1ae1006600b801900e60f8a00cc3e3002e011409180ff074e036465982590195005e1f18177000208546c8918b04260154128801701a20d0401089cf01aa4c2c537401780024624128836506b61a5c1828019294e005a00cc00124a632ac6b68185035a066200bcdcb0f2e51ec44f8fb910b240d2006c133001a005c0008f3b1d2a1fa481f401580023cf474b80152081005e2fc80fc802b1fa4844400d80023a2481c9087033a3cba004c52d00cd000602a8009003e07840048217001a09a402a80190002008c015400180aa007442a8017000e000400288bd11fa005200cc01900a900ae00081e1039e01942df80ac803f0004158890a801b00240068055000207848c8400d83c20024000800d003a032c296827e8033078400080b9039e0424032401785320a8c4ab401580023fcc15790fc801b0024036400b800600c2004c213003e015400081e1056e00241c1800b0e360cd400682b70002091402e400d8ac208c2004c055003e0024006801d002a0f8c01840158012084c2b080550002022465882310641003600082bb03c207644a682a50b7e3c42004c055056e007c2b0821300020784004800d003a08ec005871b00c62b5a006c2130012032c00e80450002048c015836506b6089c01e95808013015400082bb03c251ec6e582a51fa6006426d400180120784000801700020154004801f00e607840064001800209a40f0838707120514028831480030004004807300aa0adc03a400d856e0c3410581091479000600a801f0012084c0658001008a036c04a807d0dce1b3c01587648003005410980cb04a2000417b81e12312007c2b08055030a00fc03580390eaa472400682bb1e4240c41118fe8801b07848c4801f0ac201ac01c8757237e1d548d991c9003e01540f082bb006e003411194551c31000600a82f7002a00fc08a8001000612cc0724001802a000401fc3130ca500de15d8fdd08a640aa006cfd11fce136c006401780e6023a00ac055001201cc02f400d9cd60e547564009801a094400a8017042600dc00f81e10012106c2668d75120d00de01b8185002a00fc02a81e10086007415b8224807f00dc02a8017003e084c0068269002a00fc93491a70056150c309935305860c7413381bd1546273c03f403785ee005e00a81e1042e001c02a8017003a357c01b8473154500fe551805a801b05dc00640098012015a006c015019648fc0f08217000e003201bc2b71c6900360068a7c802f015401f8957056a07846cb4015806e036c03782d3003a008c1098077234e49a40c2853f0a860c4c02c8d6d0406005400b807b02f2339c200841280f70e0c00e8055296e34fc92b83d507be00c4412407785ee01ba02cc05900df00dc00e83e3006e078410b8153003a080c00a806f23d22442037c037003a078410b800700de01dc0c288c5114229da03bc1e10292085a037c037003a19ba000c115000100de03b83e300ee01bc01b407780da0e0c0188cb1006f01b41c1805500ee078401b8167042601ec0658251113d01ee15d8fd880ef0aec739406f800632c2036c05500bf0ac40f8405d854a443a02dc1e1058d00fe154805c8067001c019821702ae00fc019808d05fa0d940098873019609440038787099a106c9df85f919ba3e4a019c03300061d3201fc03300061d3401f805f0066000c0468157000e004c439806b00aa529c2198a4700da01bc486805b1e4901be02a80070cc20a9402d8f4080db3cec152820880d731cc8788b310cc2028a01fc15700260234019805f0166000c0358215007e09541a28b7c80d7001c26687870f7e21cc20d80638cc2016a02fc033009f09a4002403d832e068c3709252806b09a40334033806a0104018803d1c8a004c01880dd0b4e003c0fc800707060154019805f01b6013a02fc6fd088a0a3c36e927c807b085432a81571c8a0e1ca8c801d010500d60208163034100360658005a6ae004c00281c502da0bf40c084971c8a233402881df001a2a3c01e8035003a0a1201ac00505fa233402886fd038a) (q (ReplayFast.packedGroup 3 0x1d1c369839707620056001863f00a9004e00080030082001402a82e7038a233403c83968023000c01686970b660024005c04b003d002600080030082001402a82e700a20e5a002c005000f013c00040058002045c00080030066009450940038006555c98582cc8007000401a800514f9000600081c926160d940018023001a002410780068013015400081c92616279c1b280030046003400a400380aa00040e4930b13ce0d9400e800b0966025c33680ef14ed0006009800d0052067c02a802f0006493c029812f0002083c48d8497000e209c93e8c6924ea0314008801b14b5001e02a891b13ce01a41058011004e) (ReplayFast.packedGroup 2 0x5a003400380eb0002004491680010006010432a800f000a002400981c505b623340108079072e0ec410d801527860062004c1a10012000c01685b3001500460088117000100460008003003a010432a800f000a00440d08013038a32ec466802100f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33320 : (runProg 6 (evenMask 217) (s33320,get4 s33320 0) p33320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h40 h48 h58 h68 h70 h76 h84 h86 h88 h90 h102 h104 h106 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,Z7112,(R u1 Z3 1)⟩,⟨(R u84 Z948 84),(R Z5138 u36 36),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1923,(R Z5871 u48 48),Z1923,Z1923⟩,⟨(R (R Z2906 u104 104) u116 116),Z6608,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z4038,Z7251,(R u65 Z237 65)⟩,⟨Z1247,(R (R Z5380 u36 36) u86 86),Z1247,Z1247⟩,⟨Z2210,(R Z6064 u70 70),Z2210,Z2210⟩,⟨(R u63 Z3140 63),(R Z6749 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4546,Z7574,Z512⟩,⟨(R u76 Z1439 76),(R (R Z5559 u90 90) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2390,Z6203,Z2390,Z2390⟩,⟨(R u127 Z3296 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4834 u48 48),Z7833,(R Z721 u70 70)⟩,⟨(R Z1631 u24 24),Z5751,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),Z6436,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,(R (R Z6979 u70 70) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3810,Z7143,(R u65 Z26 65)⟩,⟨Z1039,(R Z5173 u106 106),Z1039,Z1039⟩,⟨Z2015,(R Z5970 u68 68),Z2015,Z2015⟩,⟨(R u58 Z2977 58),(R Z6662 u116 116),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4263 u86 86),Z7288,(R u15 Z317 15)⟩,⟨(R u58 Z1295 58),(R Z5417 u86 86),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R Z6091 u70 70) u116 116),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3211,(R Z6777 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z601 76),(R Z4654 u106 106),Z7639,(R u76 Z601 76)⟩,⟨Z1495,(R (R Z5582 u48 48) u90 90),Z1495,Z1495⟩,⟨(R Z2505 u104 104),Z6234,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3328,(R (R Z6898 u70 70) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z747 79),(R Z4876 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5782 u36 36),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2732 113),Z6488,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3617,(R Z7007 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z7186,(R u1 Z45 1)⟩,⟨Z1093,(R (R Z5323 u48 48) u86 86),Z1093,Z1093⟩,⟨Z2087,(R Z6010 u68 68),Z2087,Z2087⟩,⟨(R u127 Z3045 127),(R Z6692 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4354 u48 48),Z7351,(R u40 Z371 40)⟩,⟨Z1343,(R Z5488 u106 106),Z1343,Z1343⟩,⟨Z2304,Z6136,Z2304,Z2304⟩,⟨(R u63 Z3238 63),(R Z6813 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4714 u48 48),(R Z7685 u116 116),(R u15 Z634 15)⟩,⟨Z1512,(R Z5637 u106 106),Z1512,Z1512⟩,⟨(R u113 Z2533 113),Z6278,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R Z6919 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z788 79),Z4896,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1798,Z5827,Z1798,Z1798⟩,⟨Z2781,Z6534,Z2781,Z2781⟩,⟨Z3661,Z7042,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3911 u86 86),Z7223,(R u65 Z129 65)⟩,⟨Z1167,(R Z5350 u86 86),Z1167,Z1167⟩,⟨Z2140,(R Z6035 u70 70),Z2140,Z2140⟩,⟨(R u58 Z3085 58),(R (R Z6727 u68 68) u70 70),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,Z7442,(R u65 Z447 65)⟩,⟨Z1393,(R (R Z5525 u90 90) u106 106),Z1393,Z1393⟩,⟨Z2347,Z6172,Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z6833 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z690,(R Z4788 u86 86),Z7723,Z690⟩,⟨(R Z1550 u86 86),(R (R Z5713 u36 36) u48 48),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6330,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3498,(R Z6941 u70 70),Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z5095 u106 106),Z864,Z864⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z5848 u48 48) u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2837 127),Z6562,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3703,Z7070,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7116,(R u1 Z7 1)⟩,⟨(R u84 Z952 84),Z5146,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1967 102),Z5918,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2929 49),Z6615,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z255,(R Z4134 u90 90),Z7255,Z255⟩,⟨Z1260,(R (R Z5400 u86 86) u106 106),Z1260,Z1260⟩,⟨Z2223,(R Z6068 u70 70),Z2223,Z2223⟩,⟨(R u127 Z3154 127),(R Z6754 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4576 u36 36) u48 48),Z7583,(R Z536 u12 12)⟩,⟨Z1468,(R (R Z5567 u90 90) u106 106),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6214,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3300 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4849 u36 36),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1647 88),(R Z5766 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6444,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3581,(R Z6984 u70 70),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,Z7163,(R u65 Z31 65)⟩,⟨Z1069,(R Z5177 u106 106),Z1069,Z1069⟩,⟨(R Z2024 u104 104),(R Z5986 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u58 Z2981 58),Z6668,(R u58 Z2981 58),(R u58 Z2981 58)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4282 u86 86),(R Z7304 u116 116),(R u79 Z334 79)⟩,⟨Z1299,(R (R Z5427 u48 48) u90 90),Z1299,Z1299⟩,⟨(R u76 Z2275 76),(R Z6096 u70 70),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3218,(R Z6784 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u76 Z610 76),(R Z4662 u106 106),Z7647,(R u76 Z610 76)⟩,⟨Z1500,(R Z5586 u90 90),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6250,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R Z6904 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),Z4880,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1737 u38 38),(R Z5786 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2743 113),Z6499,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,(R (R Z7024 u70 70) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3868,Z7192,(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1097 u24 24),(R (R Z5329 u86 86) u90 90),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2107,(R Z6015 u68 68),Z2107,Z2107⟩,⟨(R u127 Z3056 127),(R Z6703 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4378 u90 90),Z7411,(R u1 Z408 1)⟩,⟨Z1362,(R Z5493 u106 106),Z1362,Z1362⟩,⟨Z2319,Z6148,Z2319,Z2319⟩,⟨(R u63 Z3247 63),(R Z6818 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4726,(R Z7694 u116 116),(R u79 Z648 79)⟩,⟨Z1516,Z5652,Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6286,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R Z6923 u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z792 79),(R Z4900 u48 48),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,(R Z5832 u48 48),Z1808,Z1808⟩,⟨(R u102 Z2791 102),Z6539,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3668,Z7048,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3986 u86 86),Z7228,(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5362 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u58 Z2144 58),(R Z6040 u70 70),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3096,(R Z6732 u68 68),Z3096,Z3096⟩⟩,⟨⟨Z455,Z4470,Z7457,Z455⟩,⟨Z1401,(R (R Z5532 u36 36) u90 90),Z1401,Z1401⟩,⟨Z2358,Z6182,Z2358,Z2358⟩,⟨Z3264,(R Z6837 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z695,(R Z4798 u86 86),Z7728,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5725 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),(R Z6338 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3517,(R Z6959 u70 70),Z3517,Z3517⟩⟩,⟨⟨(R Z886 u20 20),(R Z5104 u90 90),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1886,(R Z5852 u106 106),Z1886,Z1886⟩,⟨(R u127 Z2847 127),Z6572,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3722,(R Z7079 u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,Z7123,(R u1 Z12 1)⟩,⟨(R u84 Z998 84),(R Z5152 u36 36),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R Z5958 u68 68),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u113 Z2955 113),(R Z6620 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4162 u106 106),Z7270,(R Z270 u38 38)⟩,⟨(R Z1283 u90 90),(R Z5406 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2236,(R Z6079 u70 70),Z2236,Z2236⟩,⟨(R u127 Z3165 127),(R Z6759 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4622 u106 106),Z7595,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1473,(R (R Z5571 u90 90) u106 106),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6219,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,(R Z6888 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z735 15),Z4857,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5770 u36 36) u48 48) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,Z6456,Z2700,Z2700⟩,⟨Z3591,(R (R Z6989 u70 70) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R Z7170 u116 116),(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R Z5188 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2040 40),(R Z5994 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u58 Z2987 58),(R Z6678 u116 116),(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4298 u48 48) u86 86),Z7322,(R u79 Z343 79)⟩,⟨(R u58 Z1303 58),Z5432,(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2285,Z6108,Z2285,Z2285⟩,⟨(R Z3225 u122 122),(R (R Z6790 u68 68) u116 116),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z4670 u106 106),Z7658,(R u76 (R Z616 u68 68) 76)⟩,⟨Z1504,(R Z5604 u48 48),Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R Z6908 u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),(R Z4886 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1762 u106 106),(R Z5818 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2753,Z6514,Z2753,Z2753⟩,⟨Z3639,(R Z7029 u70 70),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,Z7198,(R u1 Z92 1)⟩,⟨Z1129,(R (R (R Z5336 u48 48) u86 86) u90 90),Z1129,Z1129⟩,⟨Z2125,(R (R Z6020 u68 68) u116 116),Z2125,Z2125⟩,⟨(R u127 Z3063 127),(R (R Z6716 u68 68) u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4406 u48 48) u90 90),Z7429,(R u1 Z421 1)⟩,⟨Z1370,(R Z5509 u90 90),Z1370,Z1370⟩,⟨Z2329,Z6155,Z2329,Z2329⟩,⟨(R u127 Z3251 127),(R Z6823 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4754 u90 90),Z7703,(R u79 Z659 79)⟩,⟨Z1520,(R (R Z5668 u36 36) u48 48),Z1520,Z1520⟩,⟨(R u49 Z2542 49),Z6308,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,(R (R Z6929 u70 70) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5076 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1814,(R (R Z5839 u48 48) u106 106),Z1814,Z1814⟩,⟨Z2806,Z6548,Z2806,Z2806⟩,⟨Z3690,Z7053,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,Z4006,Z7236,Z194⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5371 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u58 Z2148 58),(R Z6050 u70 70),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R Z3122 u116 116),(R Z6737 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z480 u12 12),Z4506,Z7481,(R Z480 u12 12)⟩,⟨(R u84 Z1425 84),(R Z5541 u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2372 u38 38) u48 48),Z6192,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u63 Z3269 63),(R Z6848 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z704,(R Z4815 u90 90),(R Z7756 u116 116),Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5735 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6402,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3531,(R Z6967 u70 70),Z3531,Z3531⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5111 u48 48) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1896 u38 38),(R Z5857 u48 48),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,Z6587,Z2855,Z2855⟩,⟨Z3727,Z7097,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,Z7131,(R u65 Z21 65)⟩,⟨Z1023,(R Z5156 u36 36),Z1023,Z1023⟩,⟨(R u40 Z1978 40),(R Z5963 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u58 Z2966 58),Z6655,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z300,Z4186,Z7281,Z300⟩,⟨Z1290,(R (R Z5413 u48 48) u86 86),Z1290,Z1290⟩,⟨Z2241,(R Z6084 u70 70),Z2241,Z2241⟩,⟨(R u58 Z3194 58),(R Z6767 u68 68),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4636 u48 48),(R Z7630 u116 116),(R u79 Z556 79)⟩,⟨Z1481,(R (R Z5577 u48 48) u90 90),Z1481,Z1481⟩,⟨(R Z2501 u104 104),(R Z6224 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3324,(R Z6892 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4864 u36 36) u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5774 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),Z6471,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3613,(R Z6997 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,Z7178,(R u1 Z41 1)⟩,⟨Z1083,(R (R Z5313 u86 86) u90 90),Z1083,Z1083⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),(R Z5999 u68 68),(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨(R u63 Z3023 63),Z6683,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,(R Z4308 u86 86),Z7341,Z353⟩,⟨(R u58 Z1307 58),(R (R Z5469 u36 36) u48 48),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨(R Z2289 u106 106),Z6124,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3229 u122 122),(R Z6808 u68 68),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u15 Z621 15),Z4706,Z7678,(R u15 Z621 15)⟩,⟨Z1508,(R Z5615 u36 36),Z1508,Z1508⟩,⟨(R u113 Z2528 113),Z6270,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z6913 u70 70),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),Z4891,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),(R Z5822 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2776 u38 38),(R Z6522 u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3645,Z7037,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,Z7216,(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),(R Z5340 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2133 u106 106),(R Z6030 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 Z3075 58),(R (R Z6721 u68 68) u70 70),(R u58 Z3075 58),(R u58 Z3075 58)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4418 u90 90),Z7436,(R u65 Z437 65)⟩,⟨Z1388,(R (R Z5517 u48 48) u90 90),Z1388,Z1388⟩,⟨Z2342,(R Z6160 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R Z6827 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z676,Z4763,Z7718,Z676⟩,⟨Z1542,(R Z5704 u48 48),Z1542,Z1542⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6314,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3491,(R Z6935 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5084 u48 48) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5844 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z2815 63),Z6556,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3696,Z7058,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4030,Z7243,(R u1 Z211 1)⟩,⟨Z1235,(R (R Z5376 u36 36) u86 86),Z1235,Z1235⟩,⟨(R u58 Z2155 58),(R Z6058 u70 70),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u63 Z3128 63),(R Z6742 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4526 u106 106),Z7567,(R Z485 u12 12)⟩,⟨(R u84 Z1429 84),(R (R (R Z5547 u36 36) u48 48) u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u102 Z2383 102),Z6198,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3292 127),(R Z6857 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z716,(R Z4824 u90 90),(R Z7766 u116 116),Z716⟩,⟨(R Z1627 u24 24),(R Z5743 u48 48),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),Z6416,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,(R Z6972 u70 70),Z3539,Z3539⟩⟩,⟨⟨Z936,Z5127,Z936,Z936⟩,⟨(R u102 Z1901 102),(R Z5864 u48 48),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u40 Z2871 40),Z6594,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3735,Z7105,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3746,Z7113,(R u1 Z4 1)⟩,⟨(R u84 Z949 84),(R Z5141 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1955 102),Z5872,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2912,Z6610,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z4042,Z7252,(R u65 Z238 65)⟩,⟨Z1248,(R (R Z5381 u36 36) u86 86),Z1248,Z1248⟩,⟨Z2212,(R Z6065 u70 70),Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R Z6751 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4550,(R Z7575 u116 116),(R u15 Z525 15)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5562 u48 48) u90 90),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u102 Z2394 102),Z6204,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3297 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4836,Z7835,(R Z722 u70 70)⟩,⟨(R u88 Z1643 88),Z5752,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2645 u116 116),(R Z6438 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3566,(R Z6980 u70 70),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3811,Z7158,(R u65 Z28 65)⟩,⟨Z1046,(R (R Z5174 u48 48) u106 106),Z1046,Z1046⟩,⟨Z2016,(R Z5972 u68 68),Z2016,Z2016⟩,⟨(R u58 Z2978 58),(R Z6663 u116 116),(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4266 u86 86),(R Z7290 u116 116),(R u15 Z320 15)⟩,⟨Z1296,(R Z5420 u90 90),Z1296,Z1296⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R Z6092 u70 70) u116 116),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3212,(R Z6780 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4658 u48 48) u106 106),(R Z7640 u116 116),(R u76 Z603 76)⟩,⟨Z1496,(R (R Z5583 u48 48) u90 90),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6242,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R Z6899 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),Z4877,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5783 u36 36) u48 48),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2733 113),Z6494,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3618,(R (R Z7013 u70 70) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7189,(R u65 Z69 65)⟩,⟨Z1094,(R Z5325 u86 86),Z1094,Z1094⟩,⟨Z2096,(R Z6011 u68 68),Z2096,Z2096⟩,⟨(R u127 Z3049 127),Z6695,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4366,Z7356,(R Z374 u24 24)⟩,⟨Z1344,(R (R Z5490 u48 48) u106 106),Z1344,Z1344⟩,⟨Z2312,Z6139,Z2312,Z2312⟩,⟨(R u63 Z3241 63),(R Z6814 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4716 u48 48),Z7691,(R u79 Z645 79)⟩,⟨Z1513,(R Z5639 u48 48),Z1513,Z1513⟩,⟨(R u113 Z2534 113),Z6280,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3425,(R Z6920 u70 70),Z3425,Z3425⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4897,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1799,(R Z5828 u48 48),Z1799,Z1799⟩,⟨(R u102 Z2782 102),Z6535,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3663,Z7043,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R Z7224 u116 116),(R u65 Z130 65)⟩,⟨Z1168,(R Z5352 u86 86),Z1168,Z1168⟩,⟨Z2141,(R Z6036 u70 70),Z2141,Z2141⟩,⟨(R u58 Z3086 58),(R (R (R Z6728 u68 68) u70 70) u116 116),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4454 u48 48),Z7447,(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5528 u48 48) u90 90),Z1394,Z1394⟩,⟨Z2348,Z6174,Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R Z6834 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z691,(R (R Z4789 u36 36) u86 86),(R Z7724 u116 116),Z691⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5714 u36 36),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2551 49),Z6331,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,(R Z6942 u70 70),Z3500,Z3500⟩⟩,⟨⟨Z881,(R Z5098 u48 48),Z881,Z881⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z5849 u48 48) u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2840 127),Z6563,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,Z7071,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7118,(R u1 Z8 1)⟩,⟨Z963,Z5147,Z963,Z963⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5954 u68 68) u70 70),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2932 49),Z6616,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z258,Z4142,(R Z7262 u116 116),Z258⟩,⟨Z1273,(R (R Z5401 u86 86) u106 106),Z1273,Z1273⟩,⟨Z2224,(R Z6070 u70 70),Z2224,Z2224⟩,⟨(R u127 Z3162 127),(R Z6755 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4578 u36 36),Z7584,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1469,(R (R (R Z5568 u48 48) u90 90) u106 106),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6215,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3316,(R Z6884 u70 70),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z730 15),(R Z4852 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u88 Z1650 88),(R Z5767 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6452,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3586,(R Z6986 u70 70),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,Z7165,(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R Z5179 u48 48),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2025 u104 104),(R Z5990 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u58 Z2983 58),Z6674,(R u58 Z2983 58),(R u58 Z2983 58)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4286 u86 86) u106 106),Z7305,(R u79 Z335 79)⟩,⟨Z1300,(R Z5429 u90 90),Z1300,Z1300⟩,⟨Z2276,Z6103,Z2276,Z2276⟩,⟨Z3219,(R Z6785 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4665 u106 106),Z7648,(R u76 (R Z612 u68 68) 76)⟩,⟨Z1501,Z5596,Z1501,Z1501⟩,⟨(R u49 Z2518 49),Z6252,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,(R Z6905 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),(R Z4883 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1750 102),(R Z5787 u36 36),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2744 113),Z6500,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R Z7025 u70 70),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,Z7193,(R u1 Z89 1)⟩,⟨(R Z1098 u24 24),(R (R (R Z5330 u36 36) u86 86) u90 90),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2108,(R Z6016 u68 68),Z2108,Z2108⟩,⟨(R u127 Z3057 127),(R Z6704 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4381 u36 36) u90 90),Z7412,(R u1 Z411 1)⟩,⟨Z1363,Z5497,Z1363,Z1363⟩,⟨Z2326,Z6150,Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z6819 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4730,Z7695,(R u79 Z656 79)⟩,⟨Z1517,(R Z5653 u36 36),Z1517,Z1517⟩,⟨(R u113 Z2538 113),Z6288,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,(R Z6926 u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z793 79),Z4901,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1809,(R Z5833 u48 48),Z1809,Z1809⟩,⟨(R u102 Z2793 102),Z6540,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3670,Z7049,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z3994 u90 90),Z7233,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5363 u36 36) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2145,(R Z6042 u70 70),Z2145,Z2145⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6733 u68 68),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z459,(R Z4486 u106 106),Z7459,Z459⟩,⟨Z1407,(R (R Z5535 u90 90) u106 106),Z1407,Z1407⟩,⟨Z2367,Z6184,Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z6842 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z696,(R Z4803 u36 36),(R Z7730 u116 116),Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5728 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u116 116) u122 122),(R Z6340 u116 116),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3524,(R Z6960 u70 70),Z3524,Z3524⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5105 u36 36) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1892 u38 38),(R Z5853 u48 48),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),Z6580,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3724,Z7080,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,Z7124,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5153 u36 36) u48 48),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z5959 u68 68),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u113 Z2956 113),Z6623,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4170,Z7278,(R Z271 u38 38)⟩,⟨(R Z1285 u90 90),(R (R Z5408 u48 48) u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2237,(R Z6080 u70 70),Z2237,Z2237⟩,⟨(R u127 Z3166 127),(R Z6760 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4633 u48 48),Z7610,(R u79 Z550 79)⟩,⟨Z1478,(R (R Z5573 u48 48) u90 90),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6220,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,(R Z6889 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z738 15),Z4858,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5771 u36 36) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z6459,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,(R Z6990 u70 70),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7173,(R u1 Z38 1)⟩,⟨Z1075,(R Z5189 u48 48),Z1075,Z1075⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5995 u68 68),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u58 Z2989 58),(R Z6679 u116 116),(R u58 Z2989 58),(R u58 Z2989 58)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4300 u48 48) u86 86),Z7330,(R u79 Z344 79)⟩,⟨(R u58 Z1304 58),Z5442,(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨(R u76 Z2286 76),Z6111,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R Z3226 u122 122),(R Z6791 u68 68),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R Z4672 u106 106),Z7662,(R u76 (R Z617 u68 68) 76)⟩,⟨Z1505,Z5607,Z1505,Z1505⟩,⟨(R u113 Z2525 113),Z6258,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3376,(R Z6909 u70 70),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z757 79),(R Z4887 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R (R Z5819 u48 48) u106 106),Z1765,Z1765⟩,⟨Z2768,Z6515,Z2768,Z2768⟩,⟨Z3641,(R (R Z7031 u70 70) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R Z7199 u116 116),(R u1 Z101 1)⟩,⟨(R Z1153 u24 24),(R (R Z5337 u86 86) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2128,(R Z6022 u68 68),Z2128,Z2128⟩,⟨Z3068,(R (R Z6718 u68 68) u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z423 1),(R Z4410 u90 90),(R Z7431 u116 116),(R u1 Z423 1)⟩,⟨Z1371,(R Z5510 u90 90),Z1371,Z1371⟩,⟨Z2330,Z6156,Z2330,Z2330⟩,⟨(R u127 Z3252 127),(R Z6824 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4757,Z7708,(R u79 Z660 79)⟩,⟨Z1529,(R Z5670 u36 36),Z1529,Z1529⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6310,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3465,(R Z6930 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5077 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,(R Z5841 u106 106),Z1815,Z1815⟩,⟨(R u63 Z2808 63),Z6551,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3691,Z7055,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4018,Z7238,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5372 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u58 Z2150 58),(R Z6051 u70 70),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6738 u68 68),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z481 u12 12),Z4510,(R Z7483 u116 116),(R Z481 u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z5543 u36 36) u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2376 102),Z6194,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3271 63),(R Z6850 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z709,(R (R Z4816 u36 36) u90 90),Z7757,Z709⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5736 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6404,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3533,(R (R Z6968 u70 70) u116 116),Z3533,Z3533⟩⟩,⟨⟨Z917,(R Z5113 u90 90),Z917,Z917⟩,⟨Z1897,(R Z5858 u48 48),Z1897,Z1897⟩,⟨Z2859,Z6588,Z2859,Z2859⟩,⟨Z3729,Z7098,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3797,Z7132,(R u65 Z22 65)⟩,⟨Z1025,(R Z5165 u106 106),Z1025,Z1025⟩,⟨(R u40 Z1980 40),(R Z5964 u68 68),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u58 Z2968 58),Z6656,(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4258 u86 86) u90 90),Z7283,(R u15 Z308 15)⟩,⟨(R u58 Z1292 58),(R (R Z5414 u48 48) u86 86),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2242,(R Z6087 u70 70),Z2242,Z2242⟩,⟨(R u58 Z3195 58),(R Z6768 u68 68),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z557 79),Z4637,Z7633,(R u79 Z557 79)⟩,⟨Z1482,(R Z5579 u90 90),Z1482,Z1482⟩,⟨(R Z2502 u104 104),Z6226,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3325,(R Z6895 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),(R Z4865 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5775 u36 36) u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6472,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R (R Z6998 u70 70) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,Z7182,(R u1 Z42 1)⟩,⟨Z1084,(R Z5314 u86 86),Z1084,Z1084⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z6000 u68 68),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u63 Z3024 63),Z6684,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4310 u86 86),Z7343,(R u40 Z357 40)⟩,⟨(R u58 Z1308 58),(R Z5471 u36 36),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z6809 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4709 u48 48),(R Z7679 u116 116),(R u15 Z622 15)⟩,⟨Z1509,Z5631,Z1509,Z1509⟩,⟨(R u113 Z2529 113),Z6272,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,(R (R Z6914 u70 70) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4892,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1789 u36 36),Z5823,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2777 u38 38),(R Z6524 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3647,Z7038,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,Z7217,(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),(R Z5341 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2134 u106 106),(R Z6031 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3080,(R (R Z6722 u68 68) u70 70),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z440 65),(R Z4419 u90 90),Z7439,(R u65 Z440 65)⟩,⟨Z1389,(R Z5520 u90 90),Z1389,Z1389⟩,⟨Z2343,Z6163,Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R Z6829 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z682,(R Z4764 u48 48),Z7719,Z682⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5709 u36 36),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z6316,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,(R Z6936 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5086 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5845 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u63 Z2821 63),(R Z6558 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3697,Z7062,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4033 u48 48),Z7244,(R u1 Z213 1)⟩,⟨Z1236,(R (R Z5377 u36 36) u86 86),Z1236,Z1236⟩,⟨(R u58 Z2156 58),(R Z6060 u70 70),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u63 Z3137 63),(R Z6744 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4534,Z7568,(R u76 Z486 76)⟩,⟨(R u76 Z1430 76),(R (R Z5548 u36 36) u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2384,Z6199,Z2384,Z2384⟩,⟨(R u127 Z3293 127),(R Z6859 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4825 u90 90),Z7774,(R Z718 u70 70)⟩,⟨(R Z1628 u24 24),(R Z5747 u48 48),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),Z6420,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R Z6973 u70 70),Z3540,Z3540⟩⟩,⟨⟨Z937,(R Z5128 u36 36),Z937,Z937⟩,⟨(R u102 Z1906 102),(R Z5865 u48 48),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2881 u24 24),Z6595,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3737,Z7107,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,Z7114,(R u1 Z5 1)⟩,⟨(R u84 Z950 84),(R Z5144 u48 48),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1956 102),Z5882,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6611,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u65 Z239 65),Z4046,Z7253,(R u65 Z239 65)⟩,⟨Z1254,(R (R Z5393 u48 48) u86 86),Z1254,Z1254⟩,⟨Z2214,(R Z6066 u70 70),Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R Z6752 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4562 u36 36) u106 106),Z7576,(R u15 Z530 15)⟩,⟨Z1447,(R Z5564 u90 90),Z1447,Z1447⟩,⟨(R Z2397 u106 106),Z6211,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3298 127),(R Z6876 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z723 u70 70),(R Z4839 u36 36),(R Z7840 u116 116),(R Z723 u70 70)⟩,⟨Z1645,(R (R Z5761 u36 36) u106 106),Z1645,Z1645⟩,⟨Z2652,(R Z6440 u116 116),Z2652,Z2652⟩,⟨Z3575,(R Z6982 u70 70),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,Z7159,(R u65 Z29 65)⟩,⟨Z1048,(R Z5175 u106 106),Z1048,Z1048⟩,⟨Z2019,(R Z5978 u68 68),Z2019,Z2019⟩,⟨(R u58 Z2979 58),(R Z6664 u116 116),(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4267 u86 86),Z7295,(R u79 Z328 79)⟩,⟨(R u58 Z1297 58),(R (R Z5421 u36 36) u90 90),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨Z2273,(R Z6094 u70 70),Z2273,Z2273⟩,⟨Z3213,(R Z6781 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4660 u48 48) u106 106),Z7641,(R u76 Z604 76)⟩,⟨Z1497,(R Z5584 u90 90),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6244,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,(R Z6901 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),Z4878,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5784 u36 36) u48 48),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2738 113),Z6495,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,(R Z7022 u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,Z7190,(R u65 Z70 65)⟩,⟨Z1095,(R (R Z5327 u86 86) u90 90),Z1095,Z1095⟩,⟨Z2102,(R Z6013 u68 68),Z2102,Z2102⟩,⟨(R u127 Z3050 127),Z6696,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R Z4370 u90 90),Z7390,(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1355,(R Z5491 u106 106),Z1355,Z1355⟩,⟨Z2317,Z6140,Z2317,Z2317⟩,⟨(R u63 Z3242 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4718 u48 48),Z7692,(R u79 Z646 79)⟩,⟨Z1514,(R Z5648 u48 48),Z1514,Z1514⟩,⟨(R u113 Z2535 113),(R Z6282 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R Z6921 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4898 u48 48),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1800,Z5830,Z1800,Z1800⟩,⟨(R u102 Z2787 102),Z6536,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3665,Z7044,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z3959 u48 48),Z7225,(R Z139 u68 68)⟩,⟨Z1171,(R (R Z5353 u36 36) u86 86),Z1171,Z1171⟩,⟨(R u58 Z2142 58),(R Z6038 u70 70),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u58 Z3087 58),(R (R Z6729 u68 68) u70 70),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u65 Z450 65),Z4462,(R Z7450 u116 116),(R u65 Z450 65)⟩,⟨Z1395,(R Z5530 u90 90),Z1395,Z1395⟩,⟨Z2354,Z6175,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z6835 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z692,(R (R Z4795 u48 48) u86 86),Z7725,Z692⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5715 u36 36),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2573 113),Z6332,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3505,(R (R Z6943 u70 70) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z882,(R Z5102 u90 90),Z882,Z882⟩,⟨Z1871,(R Z5850 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2841 127),Z6564,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3718,Z7072,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3765,Z7119,(R u1 Z9 1)⟩,⟨Z969,(R Z5149 u36 36),Z969,Z969⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R Z5955 u68 68) u70 70),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u113 Z2952 113),(R Z6618 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z261,Z4146,Z7263,Z261⟩,⟨Z1274,(R (R Z5402 u86 86) u106 106),Z1274,Z1274⟩,⟨Z2229,(R Z6071 u70 70),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R Z6756 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4586 u36 36),(R Z7585 u116 116),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1470,(R (R Z5569 u90 90) u106 106),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6216,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z6885 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),(R Z4855 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1655,(R (R Z5768 u36 36) u106 106),Z1655,Z1655⟩,⟨(R (R Z2672 u20 20) u36 36),Z6454,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3587,(R Z6987 u70 70),Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7167 u116 116),Z35⟩,⟨(R Z1071 u86 86),(R Z5183 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2027 u104 104),(R Z5991 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u58 Z2984 58),Z6675,(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4290 u86 86),Z7320,(R u79 Z340 79)⟩,⟨(R u58 Z1301 58),(R Z5430 u90 90),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨(R u76 Z2277 76),Z6104,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3223,(R Z6787 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4666 u106 106),Z7650,(R u76 (R Z613 u68 68) 76)⟩,⟨Z1502,(R Z5598 u36 36),Z1502,Z1502⟩,⟨(R u49 Z2519 49),Z6254,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3372,(R Z6906 u70 70),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),(R Z4884 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1751 102),(R Z5788 u36 36),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2745 113),Z6511,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,(R Z7027 u70 70),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,Z7196,(R u1 Z90 1)⟩,⟨(R Z1100 u24 24),(R (R (R Z5333 u86 86) u90 90) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2121,(R (R Z6018 u68 68) u116 116),Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R (R Z6713 u68 68) u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4396 u90 90) u106 106),Z7423,(R u1 Z414 1)⟩,⟨Z1364,(R Z5504 u48 48),Z1364,Z1364⟩,⟨Z2327,Z6151,Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R Z6820 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4732,Z7701,(R u79 Z657 79)⟩,⟨Z1518,Z5662,Z1518,Z1518⟩,⟨(R u113 Z2540 113),Z6304,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R Z6927 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z794 79),Z4903,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1812,(R Z5834 u48 48),Z1812,Z1812⟩,⟨(R u102 Z2796 102),Z6546,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3686,(R Z7050 u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3998,Z7234,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5366 u86 86) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u58 Z2146 58),(R Z6043 u70 70),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6735 u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z477,Z4494,(R Z7465 u116 116),Z477⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5538 u48 48) u90 90),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6188,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3266 63),(R Z6844 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z697,(R Z4806 u106 106),Z7754,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6342,Z2594,Z2594⟩,⟨Z3527,(R Z6961 u70 70),Z3527,Z3527⟩⟩,⟨⟨(R Z888 u20 20),(R Z5107 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1893 u38 38),Z5855,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),Z6583,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3725,Z7095,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R Z7125 u116 116),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5154 u36 36),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R Z5960 u68 68),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u113 Z2958 113),Z6624,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4174 u48 48),Z7279,(R Z272 u38 38)⟩,⟨(R Z1286 u90 90),(R Z5410 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2238,(R Z6082 u70 70),Z2238,Z2238⟩,⟨Z3175,(R (R Z6761 u68 68) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),(R Z4634 u48 48),Z7623,(R u79 Z551 79)⟩,⟨Z1479,(R Z5575 u90 90),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6222 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R Z6890 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4861 u36 36) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5772 u36 36) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),Z6460,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3594,(R Z6995 u70 70),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,Z7175,(R u1 Z39 1)⟩,⟨Z1081,Z5190,Z1081,Z1081⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z5996 u68 68),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u58 Z2990 58),(R Z6680 u116 116),(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4302 u86 86),Z7332,(R u79 Z346 79)⟩,⟨Z1305,(R Z5457 u106 106),Z1305,Z1305⟩,⟨(R u76 Z2287 76),Z6112,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3227,(R Z6806 u68 68),Z3227,Z3227⟩⟩,⟨⟨Z618,(R Z4678 u48 48),Z7673,Z618⟩,⟨Z1506,(R (R Z5610 u36 36) u106 106),Z1506,Z1506⟩,⟨(R u113 Z2526 113),Z6260,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R Z6911 u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),(R Z4888 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1785,(R Z5820 u106 106),Z1785,Z1785⟩,⟨Z2771,Z6516,Z2771,Z2771⟩,⟨Z3642,(R Z7032 u70 70),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,Z7200,(R u1 Z102 1)⟩,⟨(R Z1154 u24 24),(R (R Z5338 u86 86) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R Z6023 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,(R (R Z6719 u68 68) u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),(R Z4416 u90 90),Z7432,(R u1 Z426 1)⟩,⟨Z1382,(R (R Z5511 u36 36) u90 90),Z1382,Z1382⟩,⟨Z2338,(R Z6158 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R Z6825 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z669,(R Z4758 u36 36),(R Z7709 u116 116),Z669⟩,⟨Z1530,(R (R Z5689 u48 48) u106 106),Z1530,Z1530⟩,⟨(R u49 Z2544 49),Z6311,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,(R Z6933 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5078 u36 36) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R Z5842 u106 106),Z1817,Z1817⟩,⟨(R u63 Z2811 63),Z6552,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3692,Z7056,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4022 u106 106),Z7239,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5374 u36 36) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u58 Z2152 58),(R Z6052 u70 70),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3124,(R Z6739 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R Z483 u12 12),(R Z4514 u36 36),Z7484,(R Z483 u12 12)⟩,⟨Z1427,(R (R (R Z5544 u36 36) u90 90) u106 106),Z1427,Z1427⟩,⟨Z2377,Z6195,Z2377,Z2377⟩,⟨(R u63 Z3273 63),(R Z6852 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z710,(R (R Z4819 u90 90) u106 106),Z7759,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5737 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6410,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z6969 u70 70),Z3536,Z3536⟩⟩,⟨⟨Z934,(R Z5114 u90 90),Z934,Z934⟩,⟨(R u102 Z1899 102),(R Z5859 u48 48),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u40 Z2862 40),(R Z6590 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3732,Z7102,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,Z7133,(R u65 Z24 65)⟩,⟨Z1033,(R Z5168 u48 48),Z1033,Z1033⟩,⟨(R u40 Z1981 40),(R Z5966 u68 68),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u58 Z2972 58),Z6659,(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4259 u86 86) u90 90),(R Z7284 u116 116),(R u15 Z309 15)⟩,⟨Z1293,(R Z5415 u86 86),Z1293,Z1293⟩,⟨Z2245,(R Z6088 u70 70),Z2245,Z2245⟩,⟨(R u58 Z3196 58),(R Z6773 u68 68),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u76 Z594 76),Z4642,Z7635,(R u76 Z594 76)⟩,⟨Z1490,(R Z5580 u90 90),Z1490,Z1490⟩,⟨Z2503,Z6227,Z2503,Z2503⟩,⟨Z3326,(R Z6896 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),(R Z4866 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5779 u36 36) u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z6475,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3615,(R Z6999 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,Z7183,(R u1 Z43 1)⟩,⟨Z1085,(R Z5315 u86 86),Z1085,Z1085⟩,⟨Z2083,(R Z6006 u68 68),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R Z6690 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4314 u90 90),Z7349,(R u40 Z366 40)⟩,⟨Z1309,(R Z5472 u36 36),Z1309,Z1309⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨(R u63 Z3234 63),(R Z6810 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4710 u48 48),Z7680,(R u15 Z630 15)⟩,⟨Z1510,(R (R Z5634 u48 48) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2530 113),Z6274,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R Z6915 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z786 79),(R Z4894 u48 48),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1796,(R Z5824 u48 48),Z1796,Z1796⟩,⟨(R Z2778 u38 38),Z6526,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3649,Z7040,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,Z7218,(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),(R (R Z5342 u36 36) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,(R Z6032 u70 70),Z2135,Z2135⟩,⟨(R u58 Z3082 58),(R (R Z6723 u68 68) u70 70),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4420 u90 90),Z7440,(R u65 Z441 65)⟩,⟨Z1390,(R Z5521 u90 90),Z1390,Z1390⟩,⟨Z2344,Z6164,Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z6830 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,Z4767,(R Z7720 u116 116),Z688⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5710 u36 36) u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2548 49),Z6318,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R Z6937 u70 70),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5087 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5846 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2826 63),(R Z6559 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,Z7066,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4034 u48 48),(R Z7245 u116 116),(R u65 Z232 65)⟩,⟨Z1238,(R (R (R Z5378 u36 36) u48 48) u86 86),Z1238,Z1238⟩,⟨Z2189,(R Z6062 u70 70),Z2189,Z2189⟩,⟨(R u63 Z3138 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4538 u48 48),Z7569,(R u76 Z496 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5549 u36 36) u90 90),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u102 Z2388 102),Z6200,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3294 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4827,(R Z7794 u116 116),(R Z719 u70 70)⟩,⟨Z1629,(R Z5748 u48 48),Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6428,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,(R Z6974 u70 70),Z3542,Z3542⟩⟩,⟨⟨(R Z940 u20 20),(R Z5134 u48 48),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,(R Z5869 u48 48),Z1911,Z1911⟩,⟨(R u88 Z2889 88),Z6596,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3738,Z7108,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,(R Z7115 u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z951 84),Z5145,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1958 102),Z5890,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6612,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4126 u86 86),(R Z7254 u116 116),(R Z244 u70 70)⟩,⟨Z1259,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1259,Z1259⟩,⟨Z2217,(R Z6067 u70 70),Z2217,Z2217⟩,⟨(R u127 Z3153 127),(R Z6753 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4574 u36 36) u48 48),Z7578,(R u15 Z531 15)⟩,⟨Z1452,(R Z5565 u90 90),Z1452,Z1452⟩,⟨Z2401,Z6212,Z2401,Z2401⟩,⟨(R u127 Z3299 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4847,(R Z7846 u116 116),(R u15 Z726 15)⟩,⟨(R u88 Z1646 88),(R (R Z5764 u36 36) u48 48),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2668 u36 36),Z6443,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3578,(R Z6983 u70 70),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3814,(R Z7160 u116 116),(R u65 Z30 65)⟩,⟨Z1063,(R Z5176 u106 106),Z1063,Z1063⟩,⟨Z2022,(R Z5982 u68 68),Z2022,Z2022⟩,⟨(R u58 Z2980 58),Z6667,(R u58 Z2980 58),(R u58 Z2980 58)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4270 u86 86),Z7296,(R u79 Z331 79)⟩,⟨(R u58 Z1298 58),(R (R Z5424 u90 90) u106 106),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2274,(R Z6095 u70 70),Z2274,Z2274⟩,⟨Z3217,(R Z6782 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u76 Z607 76),(R Z4661 u106 106),Z7646,(R u76 Z607 76)⟩,⟨Z1499,(R Z5585 u90 90),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z6248,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,(R Z6902 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z750 79),(R Z4879 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1736 u36 36),(R (R Z5785 u36 36) u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2739 113),Z6496,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,(R Z7023 u70 70),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7191,(R u65 Z71 65)⟩,⟨Z1096,(R (R Z5328 u86 86) u90 90),Z1096,Z1096⟩,⟨Z2104,(R Z6014 u68 68),Z2104,Z2104⟩,⟨(R u127 Z3051 127),(R Z6702 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,(R Z4374 u90 90),(R Z7395 u116 116),Z406⟩,⟨Z1361,(R Z5492 u106 106),Z1361,Z1361⟩,⟨Z2318,Z6146,Z2318,Z2318⟩,⟨(R u63 Z3244 63),(R Z6816 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4722,Z7693,(R u79 Z647 79)⟩,⟨Z1515,(R Z5649 u48 48),Z1515,Z1515⟩,⟨(R u113 Z2536 113),(R Z6284 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,(R Z6922 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4899 u48 48),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1801,Z5831,Z1801,Z1801⟩,⟨Z2790,Z6538,Z2790,Z2790⟩,⟨Z3666,Z7047,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3978,Z7227,(R (R Z163 u12 12) u36 36)⟩,⟨Z1181,(R (R Z5359 u48 48) u86 86),Z1181,Z1181⟩,⟨Z2143,(R Z6039 u70 70),Z2143,Z2143⟩,⟨Z3091,(R Z6731 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z452 65),Z4466,Z7451,(R u65 Z452 65)⟩,⟨Z1398,(R Z5531 u90 90),Z1398,Z1398⟩,⟨Z2355,Z6176,Z2355,Z2355⟩,⟨(R u127 Z3263 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z694,(R Z4797 u86 86),(R Z7727 u116 116),Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5716 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),Z6336,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3506,(R Z6944 u70 70),Z3506,Z3506⟩⟩,⟨⟨(R Z885 u20 20),(R Z5103 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1885,(R Z5851 u106 106),Z1885,Z1885⟩,⟨(R u127 Z2846 127),Z6571,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3719,Z7077,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3767,Z7120,(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5150 u36 36) u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R Z5956 u68 68) u70 70),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u113 Z2953 113),(R Z6619 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4158,(R Z7269 u116 116),(R Z269 u38 38)⟩,⟨(R Z1282 u90 90),(R (R Z5404 u48 48) u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2235,(R Z6072 u70 70),Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R Z6758 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4621 u106 106),Z7586,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1471,(R (R Z5570 u90 90) u106 106),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6218,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z6886 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),Z4856,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5769 u36 36) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6455,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3589,(R Z6988 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,Z7168,(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R Z5187 u48 48),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2028 u104 104),(R Z5992 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u58 Z2986 58),Z6676,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4294 u86 86),Z7321,(R u79 Z341 79)⟩,⟨Z1302,Z5431,Z1302,Z1302⟩,⟨(R u76 Z2278 76),Z6106,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3224 u122 122),(R Z6789 u68 68),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R Z4668 u106 106),Z7655,(R u76 (R Z615 u68 68) 76)⟩,⟨Z1503,(R Z5601 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2520 49),Z6255,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3373,(R Z6907 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4885 u48 48) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1757 102),(R Z5817 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2750,Z6512,Z2750,Z2750⟩,⟨Z3637,(R (R Z7028 u70 70) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z7197,(R u1 Z91 1)⟩,⟨(R Z1102 u24 24),(R (R Z5334 u86 86) u90 90),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2122,(R (R Z6019 u68 68) u116 116),Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R (R Z6714 u68 68) u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4402 u90 90),Z7424,(R u1 Z415 1)⟩,⟨Z1366,(R Z5505 u48 48),Z1366,Z1366⟩,⟨Z2328,Z6152,Z2328,Z2328⟩,⟨(R u127 Z3250 127),(R Z6821 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4752 u86 86),(R Z7702 u116 116),(R u79 Z658 79)⟩,⟨Z1519,(R (R Z5665 u36 36) u106 106),Z1519,Z1519⟩,⟨Z2541,Z6306,Z2541,Z2541⟩,⟨Z3462,(R Z6928 u70 70),Z3462,Z3462⟩⟩,⟨⟨Z811,(R (R Z5074 u86 86) u90 90),Z811,Z811⟩,⟨Z1813,(R Z5838 u106 106),Z1813,Z1813⟩,⟨(R Z2801 u86 86),Z6547,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3689,Z7051,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z4002,(R Z7235 u116 116),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u88 Z1217 88),(R (R Z5369 u48 48) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2147,(R Z6044 u70 70),Z2147,Z2147⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6736 u68 68),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z478,(R Z4498 u48 48),Z7479,Z478⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5540 u90 90),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6190,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3268 63),(R Z6846 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z703,(R Z4813 u90 90),Z7755,Z703⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5734 u48 48) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2595 49),Z6344,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3528,(R Z6966 u70 70),Z3528,Z3528⟩⟩,⟨⟨Z889,(R (R Z5108 u90 90) u106 106),Z889,Z889⟩,⟨(R Z1894 u38 38),Z5856,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),Z6584,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3726,Z7096,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,Z7126,(R u65 Z20 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5155 u36 36),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1977,(R Z5962 u68 68),Z1977,Z1977⟩,⟨(R Z2961 u122 122),Z6654,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R Z273 u38 38),Z4178,(R Z7280 u116 116),(R Z273 u38 38)⟩,⟨Z1287,(R (R Z5412 u48 48) u86 86),Z1287,Z1287⟩,⟨Z2240,(R Z6083 u70 70),Z2240,Z2240⟩,⟨Z3177,(R Z6762 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R Z4635 u48 48),Z7625,(R u79 Z555 79)⟩,⟨Z1480,(R Z5576 u90 90),Z1480,Z1480⟩,⟨Z2492,(R Z6223 u116 116),Z2492,Z2492⟩,⟨Z3322,(R Z6891 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z742 79),(R Z4863 u36 36),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5773 u36 36) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2712 49),Z6464,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3595,(R Z6996 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,Z7177,(R u1 Z40 1)⟩,⟨Z1082,Z5192,Z1082,Z1082⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5998 u68 68),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3018,Z6682,Z3018,Z3018⟩⟩,⟨⟨Z349,(R Z4306 u86 86),Z7338,Z349⟩,⟨(R u58 Z1306 58),(R (R Z5466 u36 36) u106 106),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨(R u76 Z2288 76),Z6120,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R Z3228 u122 122),(R Z6807 u68 68),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4694 u48 48),Z7674,(R u15 Z620 15)⟩,⟨Z1507,(R (R Z5613 u36 36) u48 48),Z1507,Z1507⟩,⟨(R u113 Z2527 113),Z6264,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R Z6912 u70 70),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R Z4890 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z5821 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2774 u38 38),Z6520,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3644,(R (R Z7034 u70 70) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3882,Z7215,(R u1 Z103 1)⟩,⟨(R u88 Z1156 88),(R (R Z5339 u86 86) u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2131 u106 106),(R Z6024 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u58 Z3073 58),(R (R Z6720 u68 68) u70 70),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4417 u90 90),Z7434,(R u65 Z434 65)⟩,⟨Z1387,(R (R Z5514 u90 90) u106 106),Z1387,Z1387⟩,⟨Z2339,(R Z6159 u116 116),Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z671,(R Z4761 u106 106),Z7710,Z671⟩,⟨Z1536,(R Z5703 u48 48),Z1536,Z1536⟩,⟨(R u49 Z2545 49),Z6312,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,(R Z6934 u70 70),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5081 u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1846,(R (R Z5843 u48 48) u106 106),Z1846,Z1846⟩,⟨(R u63 Z2814 63),Z6555,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3694,Z7057,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4023 u106 106),Z7240,(R u1 Z207 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u58 Z2153 58),(R Z6056 u70 70),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u63 Z3127 63),(R Z6740 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z484,Z4522,(R Z7486 u116 116),Z484⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5546 u36 36) u90 90),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u102 Z2382 102),Z6196,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3291 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z713,(R (R Z4822 u48 48) u90 90),Z7761,Z713⟩,⟨Z1606,(R Z5739 u48 48),Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z6412,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,(R Z6971 u70 70),Z3538,Z3538⟩⟩,⟨⟨Z935,(R Z5120 u106 106),Z935,Z935⟩,⟨(R u102 Z1900 102),(R Z5863 u48 48),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u40 Z2865 40),(R Z6592 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3733,(R Z7104 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7134 u116 116),(R u65 Z25 65)⟩,⟨Z1038,(R Z5172 u106 106),Z1038,Z1038⟩,⟨Z2003,(R Z5968 u68 68),Z2003,Z2003⟩,⟨(R u58 Z2976 58),Z6660,(R u58 Z2976 58),(R u58 Z2976 58)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4262 u86 86),Z7285,(R u15 Z314 15)⟩,⟨Z1294,(R Z5416 u86 86),Z1294,Z1294⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z6090 u70 70) u116 116),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3201,(R Z6775 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u76 Z595 76),Z4646,Z7638,(R u76 Z595 76)⟩,⟨Z1494,(R (R Z5581 u48 48) u90 90),Z1494,Z1494⟩,⟨(R Z2504 u104 104),Z6228,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3327,(R Z6897 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),(R Z4867 u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,(R Z5781 u36 36),Z1712,Z1712⟩,⟨(R u113 Z2731 113),(R Z6484 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3616,(R Z7001 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7185 u116 116),(R u1 Z44 1)⟩,⟨Z1086,(R (R Z5317 u36 36) u86 86),Z1086,Z1086⟩,⟨Z2084,(R Z6008 u68 68),Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R Z6691 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4342 u106 106),(R Z7350 u116 116),(R u40 Z368 40)⟩,⟨Z1341,(R Z5481 u106 106),Z1341,Z1341⟩,⟨Z2303,Z6132,Z2303,Z2303⟩,⟨(R u63 Z3235 63),(R Z6812 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4711 u48 48),Z7683,(R u15 Z632 15)⟩,⟨Z1511,(R Z5636 u106 106),Z1511,Z1511⟩,⟨(R u113 Z2531 113),Z6276,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R Z6917 u70 70),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z787 79),Z4895,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1797,Z5826,Z1797,Z1797⟩,⟨(R Z2779 u38 38),Z6528,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3651,Z7041,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,Z7222,(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),(R (R Z5348 u48 48) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u58 Z2139 58),(R Z6034 u70 70),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u58 Z3084 58),(R (R Z6725 u68 68) u70 70),(R u58 Z3084 58),(R u58 Z3084 58)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R Z7441 u116 116),(R u65 Z446 65)⟩,⟨Z1392,(R (R Z5522 u36 36) u90 90),Z1392,Z1392⟩,⟨Z2345,Z6170,Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R Z6831 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z689,(R Z4786 u86 86),Z7721,Z689⟩,⟨(R Z1549 u90 90),(R Z5712 u36 36),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6328,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3496,(R Z6940 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5092 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z5847 u48 48) u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6560 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3701,Z7069,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4035 u48 48),Z7246,(R u65 Z233 65)⟩,⟨Z1241,(R (R Z5379 u36 36) u86 86),Z1241,Z1241⟩,⟨Z2191,(R Z6063 u70 70),Z2191,Z2191⟩,⟨(R u63 Z3139 63),(R Z6748 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4542,Z7573,(R (R Z510 u90 90) u106 106)⟩,⟨(R u84 Z1438 84),(R (R Z5550 u36 36) u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u102 Z2389 102),Z6202,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3295 127),(R Z6870 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z720,(R Z4828 u36 36),(R Z7815 u116 116),Z720⟩,⟨(R Z1630 u24 24),(R Z5749 u48 48),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z6430,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3543,(R Z6977 u70 70),Z3543,Z3543⟩⟩,⟨⟨(R Z941 u20 20),Z5137,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1917,(R Z5870 u48 48),Z1917,Z1917⟩,⟨(R u88 Z2900 88),Z6607,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3739,Z7109,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33320 ok33320)
