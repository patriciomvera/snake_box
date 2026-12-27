import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s25978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12483584058) (lf 57349) (lf 57349)) (node (lf 7046897703) (lf 16912449612) (lf 7046897703) (lf 7046897703)) (node (lf 8929206034056095482002) (lf 91268860657676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577650871)) (node (node (lf 9597722763) (lf 1008885487811264528) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 1117024657037197396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810525) (lf 9002893894868871446548) (lf 1810525) (lf 1810525)) (lf 2105535)) (node (node (lf 10134659219) (lf 95667980976156) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 1564732) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 14764834908) (lf 1990819) (lf 1990819)) (lf 3309867)) (node (node (lf 85837127537679366701088780) (lf 9150593961442522431532) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 43435877294091) (lf 1004423676470984774) (lf 43435877294091) (lf 43435877294091)) (lf 16175194319) (lf 3211625))) (node (node (node (lf 1204363) (lf 15033720928) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 138552827412566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7852433429) (lf 7453313345080875483148) (lf 7852433429) (lf 7852433429)) (lf 9445854497302812360888)) (node (node (lf 42334217805837) (lf 11543085080) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 891787499385962504) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057693) (lf 111061815083046) (lf 68725987057693) (lf 68725987057693)) (lf 8658034785)) (node (node (lf 83418980732527781374738436) (lf 85767544733724) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570810925) (lf 14967079004) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449927751) (lf 7748515317645549535288) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 990878240020267148) (lf 6863008549512073887796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 51132458688581) (lf 1099000918718709842) (lf 51132458688581) (lf 51132458688581)) (lf 16175194345) (lf 3228021))) (node (node (node (lf 13221601413) (lf 138549404860500) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 117653516222540) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272597) (lf 909804097791148044) (lf 6510272597) (lf 6510272597)) (lf 16846250171)) (node (node (lf 3154255887) (lf 12214255640) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 122604942622732) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 12348522552) (lf 794719) (lf 794719)) (lf 3326217)) (node (node (lf 14429642899) (lf 98967589650476) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 1004413778718703654) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 1098986069003108412) (lf 136905372803303) (lf 136905372803303)) (lf 3293515)) (node (node (lf 1564827) (lf 963869282075836468) (lf 1564827) (lf 1564827)) (node (lf 13893197967) (lf 93467615510536) (lf 13893197967) (lf 13893197967)) (lf 16846315731) (lf 837759150552727568))) (node (node (node (lf 13356032135) (lf 774698306382430224) (lf 13356032135) (lf 13356032135)) (node (lf 131953073684624) (lf 8043744299713359953998) (lf 131953073684624) (lf 131953073684624)) (node (lf 104576584825608357357961242) (lf 765693304540315668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609606975708)) (node (node (lf 1224996691971784716) (lf 136347495530520) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3825639449) (lf 990873288258060308) (lf 3825639449) (lf 3825639449)) (node (lf 942183) (lf 16375513148) (lf 942183) (lf 942183)) (lf 3473689)) (node (node (lf 6107389979) (lf 1008900880974053420) (lf 6107389979) (lf 6107389979)) (node (lf 13893165191) (lf 120952655151164) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 990899677409542212) (lf 15772246187) (lf 15772246187)) (lf 3211609)) (node (node (lf 319523) (lf 12482871354) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 990866690986704904) (lf 1728595) (lf 1728595)) (lf 139104664461493) (lf 1008892084880695324)))) (node (node (node (node (lf 155655) (lf 1597516) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 131955220676686) (lf 1400875) (lf 1400875)) (node (lf 5704933397) (lf 107761535320076) (lf 5704933397) (lf 5704933397)) (lf 8121131113)) (node (node (lf 11476787339) (lf 8265123208911926280208) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579221) (lf 9150593986731289870426) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555816989) (lf 8117513229723985657876) (lf 53332555816989) (lf 53332555816989)) (lf 2056383)) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 14966882372) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 7231952430489609371686) (lf 7852597349) (lf 7852597349)) (lf 3457327)) (node (node (lf 85837127663781805736230924) (lf 102266258800686) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291179273090748661770) (lf 945866978798223434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040911055) (lf 3309933))) (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 138553095848026) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 882782497342455820) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410180968632)) (node (node (lf 81000834017453136398098436) (lf 963864884028997656) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1098979476296319124) (lf 990866691188293640) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718491165) (lf 11140956198) (lf 68725718491165) (lf 68725718491165)) (lf 17249050849)) (node (node (lf 99516339626117) (lf 1134992876326453276) (lf 99516339626117) (lf 99516339626117)) (node (lf 516155) (lf 1564780) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 8117477220718175928376) (lf 16577798375) (lf 16577798375)) (lf 3227973)) (node (node (lf 778273) (lf 12080218164) (lf 778273) (lf 778273)) (node (lf 51132458688525) (lf 1099000919389798492) (lf 51132458688525) (lf 51132458688525)) (lf 2105585) (lf 3449251))) (node (node (node (lf 2617319431) (lf 702640708586242064) (lf 2617319431) (lf 2617319431)) (node (lf 11745419407) (lf 136347495596108) (lf 11745419407) (lf 11745419407)) (node (lf 6510272537) (lf 990868891083964428) (lf 6510272537) (lf 6510272537)) (lf 68727732084845)) (node (node (lf 9731956871) (lf 688152) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 747678908379611156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 115461069619256) (lf 1843423) (lf 1843423)) (lf 3375377)) (node (node (lf 963870385950048390) (lf 102266124582956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953868503918561476612) (lf 1004423674323501094) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175145189) (lf 1044956066809086012) (lf 16175145189) (lf 16175145189)) (lf 3490125)) (node (node (lf 1826967) (lf 8265105214304626065460) (lf 1826967) (lf 1826967)) (node (lf 131405532717255) (lf 107761266884616) (lf 131405532717255) (lf 131405532717255)) (lf 68727597867109) (lf 927831143100301328))) (node (node (node (lf 1677795335) (lf 100065222246416) (lf 1677795335) (lf 1677795335)) (node (lf 32439284441139) (lf 9298167932724164952142) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439131) (lf 7231952420594004721684) (lf 121510733439131) (lf 121510733439131)) (lf 1056891)) (node (node (lf 1187983) (lf 123151745450008) (lf 1187983) (lf 1187983)) (node (lf 136901614297269) (lf 1099000914557960212) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892581) (lf 127556503011396) (lf 1892581) (lf 1892581)) (lf 3473693)) (node (node (lf 14698127515) (lf 8043708252224643252268) (lf 14698127515) (lf 14698127515)) (node (lf 127008023044231) (lf 945863680263340100) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930637) (lf 990902975944425546) (lf 68727060930637) (lf 68727060930637)) (lf 3473755)) (node (node (lf 1400995) (lf 123157785346106) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222141603906) (lf 8117477194329896861704) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1117027414004498612) (lf 94568939356204)))) (node (node (node (node (lf 1138821) (lf 1335380) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 14630469716) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158341) (lf 120955675049996) (lf 64327135158341) (lf 64327135158341)) (lf 136905775554793)) (node (node (lf 13624500363) (lf 10469212184) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 666607518017028104) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605901) (lf 9003001981259928535060) (lf 68725718605901) (lf 68725718605901)) (lf 1958111)) (node (node (lf 14161436819) (lf 10469670940) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 13557555274) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 1098976173398392882) (lf 7852564549) (lf 7852564549)) (lf 3309875)) (node (node (lf 88521223348365) (lf 117659421818926) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416439435) (lf 1044946171204460618) (lf 120410416439435) (lf 120410416439435)) (lf 1974385) (lf 3408241))) (node (node (node (lf 4630585349) (lf 5637767203) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 136355548954736) (lf 59926403964941) (lf 59926403964941)) (node (lf 118211661586583) (lf 7453367388276404027404) (lf 118211661586583) (lf 118211661586583)) (lf 8255135803)) (node (node (lf 95118293082253) (lf 1135001672419213336) (lf 95118293082253) (lf 95118293082253)) (node (lf 93694038668630720082395158) (lf 1099000913752653832) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766813) (lf 107763548586026) (lf 139103053766813) (lf 139103053766813)) (lf 1157563659344281824)) (node (node (lf 98966046916740) (lf 1008892084881096732) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564855) (lf 16375513183) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 990893080339775544) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 86441664369572614215221262) (lf 123157382692916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551661581) (lf 6789032397843495747592) (lf 59928551661581) (lf 59928551661581)) (lf 7986896947) (lf 3416479))) (node (node (node (lf 9597689991) (lf 79170474541072) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 1117010363385823308) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120868889) (lf 101165002326036) (lf 8120868889) (lf 8120868889)) (lf 114852675792889672658419804)) (node (node (lf 13892706443) (lf 16107044888) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 122605479100436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 134152767569976) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 1677893641) (lf 117659287601196) (lf 1677893641) (lf 1677893641)) (node (lf 125357547602052) (lf 882803389875388466) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925227) (lf 1099005860212703292) (lf 1925227) (lf 1925227)) (lf 3490127)) (node (node (lf 2214830097) (lf 12214435894) (lf 2214830097) (lf 2214830097)) (node (lf 1695889) (lf 127552476479496) (lf 1695889) (lf 1695889)) (lf 112434528969722038816768052) (lf 1134996725959720976))) (node (node (node (lf 9739988966106397196292) (lf 9664364560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617462112403) (lf 1117010363385823316) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 882786895388966932) (lf 120410684874907) (lf 120410684874907)) (lf 1007727)) (node (node (lf 10805715085) (lf 1008923970718318616) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475188) (lf 12819185706) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876131) (lf 13288439878) (lf 1876131) (lf 1876131)) (lf 3440927)) (node (node (lf 14698111115) (lf 1080958476085788716) (lf 14698111115) (lf 14698111115)) (node (lf 1630345) (lf 1044942872669577284) (lf 1630345) (lf 1630345)) (node (lf 110016382146554406048989228) (lf 1098993765584830546) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3375457)) (node (node (lf 100617059360903) (lf 927843783054819386) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222074355730) (lf 6272559594774731063308) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712130803) (lf 1008900885470511148)))) (node (node (node (node (lf 1138823) (lf 14362894422) (lf 1138823) (lf 1138823)) (node (lf 129205167038635) (lf 16912449620) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852499029) (lf 8560036924712169029644) (lf 7852499029) (lf 7852499029)) (lf 141303956283577)) (node (node (lf 42332338626571) (lf 981870486713761816) (lf 42332338626571) (lf 42332338626571)) (node (lf 64325524299797) (lf 1004393985495842824) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057749) (lf 101166210285606) (lf 68725987057749) (lf 68725987057749)) (lf 8658067577)) (node (node (lf 29139004497941) (lf 131951865233436) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064438813) (lf 14093639762) (lf 33539064438813) (lf 33539064438813)) (node (lf 134155989721284) (lf 1044936275599523896) (lf 134155989721284) (lf 134155989721284)) (lf 3359035)) (node (node (lf 720662262378037388) (lf 138550143057966) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 981897982089117834) (lf 1004423677276291154) (lf 981897982089117834) (lf 981897982089117834)) (lf 1657395039200723052) (lf 3506545))) (node (node (node (lf 9463472261) (lf 1008919577168183374) (lf 9463472261) (lf 9463472261)) (node (lf 11611226252) (lf 963883575726948428) (lf 11611226252) (lf 11611226252)) (node (lf 999917328870719638) (lf 882782500026875916) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980598971)) (node (node (lf 774698310208405636) (lf 98961147199512) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802102669491) (lf 1004393985764278284) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 101167015591986) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260675)) (node (node (lf 3691192343) (lf 8265105201110486532124) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 122606687060006) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 909834881834975292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293511)) (node (node (lf 1564833) (lf 98961684267060) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339945998) (lf 630578721870413832) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16443662547) (lf 3383707))) (node (node (node (lf 11208351879) (lf 702640712344371216) (lf 11208351879) (lf 11208351879)) (node (lf 16174669969) (lf 1117015860944044108) (lf 16174669969) (lf 16174669969)) (node (lf 1549304248285167640) (lf 115458653700116) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 139105067245789)) (node (node (lf 7600842263877932630150) (lf 5637767192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136309) (lf 909808494965243924) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101304993) (lf 14093533244) (lf 15101304993) (lf 15101304993)) (lf 3293461)) (node (node (lf 84626873552489231146975240) (lf 138550008840236) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12027664488512300269574) (lf 909828286174543928) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 9002920942854914785348) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 6509830161) (lf 136351656640566) (lf 6509830161) (lf 6509830161)) (node (lf 1843345) (lf 8117369107938839773192) (lf 1843345) (lf 1843345)) (lf 139104664576181) (lf 1597464))) (node (node (node (lf 1812045835) (lf 131951059927056) (lf 1812045835) (lf 1812045835)) (node (lf 133603213631667) (lf 1135026961187029076) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 7453367392674450538516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105595)) (node (node (lf 1204243) (lf 1117015860944044056) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 12348547128) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 127557442535506) (lf 1990891) (lf 1990891)) (lf 3375401)) (node (node (lf 33537050976269) (lf 8855401020266358947884) (lf 33537050976269) (lf 33537050976269)) (node (lf 1908873) (lf 909835982755938374) (lf 1908873) (lf 1908873)) (lf 7584210991) (lf 3514795)) (node (node (lf 1035923583015338118) (lf 14630469708) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089990970954113218) (lf 7453151215494289850380) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16577880279) (lf 13087653934))))) (node (node (node (node (node (lf 90117) (lf 13087752250) (lf 90117) (lf 90117)) (node (lf 7046750217) (lf 13825114190) (lf 7046750217) (lf 7046750217)) (node (lf 6241820755) (lf 93467883945996) (lf 6241820755) (lf 6241820755)) (lf 9150697582724241866934)) (node (node (lf 10403029131) (lf 7896134284241535614992) (lf 10403029131) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 1135043453861691476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 7748542319452104507412) (lf 53332555817045) (lf 53332555817045)) (lf 2056439)) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 1826876) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 15570141288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391789)) (node (node (lf 85837127663781805736280084) (lf 9298167914032467279916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829979639883) (lf 1044943972181205062) (lf 58829979639883) (lf 58829979639883)) (lf 16175194287) (lf 3309929))) (node (node (node (lf 1335435) (lf 15033172035) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810658) (lf 123159932829786) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045637) (lf 8117396131735627300876) (lf 64327672045637) (lf 64327672045637)) (lf 1153058410315284664)) (node (node (lf 81000834017446539126980612) (lf 94563100622872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101167217918100) (lf 909801897895477256) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725718556749) (lf 115459861659686) (lf 68725718556749) (lf 68725718556749)) (lf 8657969249)) (node (node (lf 83418980840614172431630340) (lf 963856087936237596) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570810909) (lf 15570821224) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986798663) (lf 8117450199120411656248) (lf 7986798663) (lf 7986798663)) (lf 3547567)) (node (node (lf 990879889489035404) (lf 100067638165556) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 59928551710789) (lf 1044956066809110620) (lf 59928551710789) (lf 59928551710789)) (lf 1974511) (lf 3277173))) (node (node (node (lf 13221666949) (lf 1008926174237950042) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 119852807913548) (lf 11745452199) (lf 11745452199)) (node (lf 8120885333) (lf 9002920912068589207564) (lf 8120885333) (lf 8120885333)) (lf 16846119099)) (node (node (lf 5301739535) (lf 12482723864) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 12819005460) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 107764488110136) (lf 778331) (lf 778331)) (lf 3178765)) (node (node (lf 12282159239) (lf 7896017206044386557996) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 945847187588923430) (lf 1728707) (lf 1728707)) (node (lf 16175145191) (lf 990902974870536252) (lf 16175145191) (lf 16175145191)) (lf 3375437)) (node (node (lf 1826971) (lf 981883680853753908) (lf 1826971) (lf 1826971)) (node (lf 16040714439) (lf 97865662087176) (lf 16040714439) (lf 16040714439)) (lf 16846315699) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 8264916043329066860560) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16107552912) (lf 8265105228598277226574) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357895706) (lf 6789203541226405904404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 140754468946140)) (node (node (lf 1224996691971784712) (lf 138546787221528) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8120639541) (lf 1004423673115541524) (lf 8120639541) (lf 8120639541)) (node (lf 942187) (lf 111063828348996) (lf 942187) (lf 942187)) (lf 3375389)) (node (node (lf 10537361555) (lf 1116987273641558060) (lf 10537361555) (lf 10537361555)) (node (lf 15503909063) (lf 7248535612) (lf 15503909063) (lf 15503909063)) (node (lf 1126030764498567338) (lf 9003002007648207601732) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277145)) (node (node (lf 352291) (lf 113262180548666) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 74774038937608) (lf 50033618231379) (lf 50033618231379)) (lf 1135043461982863588) (lf 837764099630121004)))) (node (node (node (node (lf 155659) (lf 13825761358) (lf 155659) (lf 155659)) (node (lf 32438747504683) (lf 136353267253326) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 108861046964236) (lf 51132995625029) (lf 51132995625029)) (lf 8121131065)) (node (node (lf 13624270987) (lf 8855446040869469945872) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864371) (lf 9298167939321234718810) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294605) (lf 945837292856688660) (lf 51133398294605) (lf 51133398294605)) (lf 2023663)) (node (node (lf 14161207443) (lf 102265050841116) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078634) (lf 13289119814) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 990883183661121574) (lf 7047258181) (lf 7047258181)) (lf 3506479)) (node (node (lf 86322065875085) (lf 11677564974) (lf 86322065875085) (lf 86322065875085)) (node (lf 99740291233316286277107722) (lf 1004418179181199434) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16040911023) (lf 3342701))) (node (node (node (lf 7158066364012550996100) (lf 16644595832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 909804095509331980) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 86321394720907) (lf 1008900880973791256) (lf 86321394720907) (lf 86321394720907)) (node (lf 134152566751380) (lf 1004423672310235144) (lf 134152566751380) (lf 134152566751380)) (node (lf 105181121531399715726983244) (lf 134151559610406) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 17249018097)) (node (node (lf 810733704834072708) (lf 7896134290838605381660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 884831) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 909828287046959160) (lf 15638257863) (lf 15638257863)) (lf 3260741)) (node (node (lf 221199) (lf 113261777895476) (lf 221199) (lf 221199)) (node (lf 59928551710733) (lf 127550597431391) (lf 59928551710733) (lf 59928551710733)) (lf 1990771) (lf 3187075))) (node (node (node (lf 4764803079) (lf 810727101253746704) (lf 4764803079) (lf 4764803079)) (node (lf 16040452263) (lf 138546787287116) (lf 16040452263) (lf 16040452263)) (node (lf 8120885273) (lf 1044912086612508684) (lf 8120885273) (lf 8120885273)) (lf 68727329366109)) (node (node (lf 11745239183) (lf 14362001432) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 1004396185324437524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 120958627840056) (lf 1827035) (lf 1827035)) (lf 3408145)) (node (node (lf 1677910037) (lf 11543347244) (lf 1677910037) (lf 1677910037)) (node (lf 11953940561512599404548) (lf 122606687453222) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016101) (lf 120953527566396) (lf 16712016101) (lf 16712016101)) (lf 3359055)) (node (node (lf 1564815) (lf 8265123228703135580212) (lf 1564815) (lf 1564815)) (node (lf 8781650092016033906830) (lf 111059801817096) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867093) (lf 89619862028304))) (node (node (node (lf 1140924421) (lf 102264245534736) (lf 1140924421) (lf 1140924421)) (node (lf 92487031301390908245950482) (lf 981902372551442516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 7748461254658811691028) (lf 138003542139083) (lf 138003542139083)) (lf 1056879)) (node (node (lf 9731940489) (lf 131948912214040) (lf 9731940489) (lf 9731940489)) (node (lf 12416630964) (lf 12819152934) (lf 12416630964) (lf 12416630964)) (node (lf 1925349) (lf 13154222148) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 12550627475) (lf 9150512896649229615148) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 1004418178778546244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 1098989367538319434) (lf 68727060930605) (lf 68727060930605)) (lf 3490139)) (node (node (lf 1466531) (lf 131953878499386) (lf 1466531) (lf 1466531)) (node (lf 102157552558725185994768402) (lf 909801898767892488) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1135041812513980596) (lf 927836092177694764)))) (node (node (node (node (lf 1204357) (lf 688195) (lf 1204357) (lf 1204357)) (node (lf 96218878664843) (lf 15033172052) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734814781461) (lf 127552744914956) (lf 46734814781461) (lf 46734814781461)) (lf 136905775554745)) (node (node (lf 7453250302387237781643) (lf 85767007469592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286613) (lf 12818907144) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398229021) (lf 1098959680724369428) (lf 51133398229021) (lf 51133398229021)) (lf 1958079)) (node (node (lf 7748434236364146507923) (lf 117658213859356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064504365) (lf 13556768842) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443580645) (lf 882806686598266936) (lf 16443580645) (lf 16443580645)) (lf 3326259)) (node (node (lf 121506840682645) (lf 123156980039726) (lf 121506840682645) (lf 121506840682645)) (node (lf 129206509461643) (lf 111057922941002) (lf 129206509461643) (lf 129206509461643)) (lf 13577380161132323242088) (lf 3441009))) (node (node (node (lf 1409392645) (lf 123156241842252) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723149) (lf 138554572243056) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116164759) (lf 7748515293456293724172) (lf 135804116164759) (lf 135804116164759)) (lf 16980599027)) (node (node (lf 95118293049477) (lf 11677319192) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407757334) (lf 12818939916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 120957688315946) (lf 139103322218653) (lf 139103322218653)) (lf 3162371)) (node (node (lf 810733704834072708) (lf 1116978477548601372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564847) (lf 16376389748) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 9003002001051137835064) (lf 16577781959) (lf 16577781959)) (lf 3211591)) (node (node (lf 1319067) (lf 131953475846196) (lf 1319067) (lf 1319067)) (node (lf 59929625468941) (lf 7231754255613330292744) (lf 59929625468941) (lf 59929625468941)) (lf 7718199347) (lf 3506557))) (node (node (node (lf 10134560903) (lf 963849490866044944) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 1008926169741606988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120967193) (lf 9932603412) (lf 8120967193) (lf 8120967193)) (lf 114852675792889672658288700)) (node (node (lf 11745222791) (lf 16643981336) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 882786897200971796) (lf 1515577) (lf 1515577)) (node (lf 8657838173) (lf 13153894460) (lf 8657838173) (lf 8657838173)) (lf 3522833)) (node (node (lf 3825410069) (lf 119858310889516) (lf 3825410069) (lf 3825410069)) (node (lf 1630279) (lf 97863783407666) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 7748542345840383574084) (lf 7315742795) (lf 7315742795)) (lf 3539279)) (node (node (lf 6509830173) (lf 12214501430) (lf 6509830173) (lf 6509830173)) (node (lf 15101190289) (lf 9127690248) (lf 15101190289) (lf 15101190289)) (lf 112434676543674628493180980) (lf 94568939094040))) (node (node (node (lf 9731907719) (lf 117657408552976) (lf 9731907719) (lf 9731907719)) (node (lf 133602945179827) (lf 1135024762163740756) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407855771) (lf 945837291111677972) (lf 138003407855771) (lf 138003407855771)) (lf 1007711)) (node (node (lf 1187981) (lf 1117010363385823256) (lf 1187981) (lf 1187981)) (node (lf 16644513974) (lf 14966669354) (lf 16644513974) (lf 16644513974)) (node (lf 1925351) (lf 120959835799626) (lf 1925351) (lf 1925351)) (lf 3473695)) (node (node (lf 14698373275) (lf 1116987273641623596) (lf 14698373275) (lf 14698373275)) (node (lf 15637995657) (lf 107759388057668) (lf 15637995657) (lf 15637995657)) (node (lf 110016824868412175078228012) (lf 1098999263142969436) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3408225)) (node (node (lf 127005875364007) (lf 13825065036) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 6789068428839538032652) (lf 133605361377491) (lf 133605361377491)) (lf 16712130791) (lf 1080958479508570156)))) (node (node (node (node (lf 1204359) (lf 14631067738) (lf 1204359) (lf 1204359)) (node (lf 129204227498123) (lf 123159664394326) (lf 129204227498123) (lf 129204227498123)) (node (lf 6241820693) (lf 765688906493804556) (lf 6241820693) (lf 6241820693)) (lf 136905641238713)) (node (node (lf 24740957921293) (lf 1008892084880637976) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740181) (lf 860288693024784392) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555767837) (lf 11140562982) (lf 53332555767837) (lf 53332555767837)) (lf 8658067569)) (node (node (lf 46731190542357) (lf 136349911810076) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860077) (lf 14966997074) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 101162318004280) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 8117288054694580748428) (lf 1008901980485681198) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1053955576127045770) (lf 1044950569250971730) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1657395039200723048) (lf 3539313))) (node (node (node (lf 10000343173) (lf 1080977171206242382) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 981897974504865868) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951382) (lf 9002893890470824935436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846315739)) (node (node (lf 774704907479523466) (lf 98961684070424) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101717107859607) (lf 1004410478438940684) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520860) (lf 11945869362) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3285391)) (node (node (lf 5838675991) (lf 8265123215508996046876) (lf 5838675991) (lf 5838675991)) (node (lf 680003) (lf 882796792805621798) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 945863679390810172) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 1826977) (lf 981883680853688372) (lf 1826977) (lf 1826977)) (node (lf 12322920488879339913230) (lf 81372987424776) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16443662515) (lf 3539327))) (node (node (node (lf 13355835527) (lf 8264843985735028801552) (lf 13355835527) (lf 13355835527)) (node (lf 16174653585) (lf 1135030259721961548) (lf 16174653585) (lf 16174653585)) (node (lf 1794139) (lf 127553281785876) (lf 1794139) (lf 1794139)) (lf 141304224719069)) (node (node (lf 1187857) (lf 117653516156952) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 1004413777510744084) (lf 3825655833) (lf 3825655833)) (node (lf 1153045214564941984) (lf 14764703804) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326229)) (node (node (lf 1946378251) (lf 927836086473424940) (lf 1946378251) (lf 1946378251)) (node (lf 12027736546106338197510) (lf 945857083193573432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 8117513256112264724548) (lf 16040943787) (lf 16040943787)) (lf 3293523)) (node (node (lf 10805813393) (lf 138550679928886) (lf 10805813393) (lf 10805813393)) (node (lf 1974417) (lf 828737102253850632) (lf 1974417) (lf 1974417)) (lf 139104933028069) (lf 774708756574732316))) (node (node (node (lf 2885787659) (lf 136349106503696) (lf 2885787659) (lf 2885787659)) (node (lf 6863008549520194945170) (lf 1080987063388209236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029675162) (lf 7748515297854340235284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105591)) (node (node (lf 3422724115) (lf 1117024657037197336) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 12819300408) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 14093746258) (lf 1925315) (lf 1925315)) (lf 3424553)) (node (node (lf 51129237020685) (lf 9150548925446248644652) (lf 51129237020685) (lf 51129237020685)) (node (lf 127556637982856) (lf 1004413780866187334) (lf 127556637982856) (lf 127556637982856)) (lf 7449731119) (lf 3539297)) (node (node (lf 1035927981061849222) (lf 15033172044) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981902380672499858) (lf 7748299120674179547148) (lf 981902380672499858) (lf 981902380672499858)) (lf 16577880247) (lf 12080930868))))) (node (node (node (node (node (lf 155653) (lf 102265520750650) (lf 155653) (lf 155653)) (node (lf 7046897673) (lf 119860592590926) (lf 7046897673) (lf 7046897673)) (node (lf 5704933445) (lf 101164465455116) (lf 5704933445) (lf 5704933445)) (lf 2039929)) (node (node (lf 11476770955) (lf 1008885487811330064) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 8265123247394833252438) (lf 1482805) (lf 1482805)) (node (lf 53332555817037) (lf 8117477200926966628372) (lf 53332555817037) (lf 53332555817037)) (lf 2056431)) (node (node (lf 12013707411) (lf 810733699934355484) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109979) (lf 13154902084) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 134155988795496) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 85837127663781805736280076) (lf 6862999539014284247086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385855918146) (lf 108858899685446) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16040943823) (lf 3244397))) (node (node (node (lf 1597579) (lf 15033983072) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 131956025983066) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995510293) (lf 8560117989505461846028) (lf 51132995510293) (lf 51132995510293)) (lf 1121531563521933496)) (node (node (lf 81000834017453136398098442) (lf 927836086473162776) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134152768102578) (lf 945830694914506760) (lf 134152768102578) (lf 134152768102578)) (node (lf 51132995575837) (lf 120957419880486) (lf 51132995575837) (lf 51132995575837)) (lf 17249050873)) (node (node (lf 83418980840616371454885892) (lf 981870486714155036) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570745373) (lf 15570108511) (lf 68723570745373) (lf 68723570745373)) (node (lf 6912794663) (lf 882806689282687032) (lf 6912794663) (lf 6912794663)) (lf 3178821)) (node (node (lf 270363) (lf 102266661453876) (lf 270363) (lf 270363)) (node (lf 42336231399437) (lf 120953527591004) (lf 42336231399437) (lf 42336231399437)) (lf 17248952553) (lf 3309941))) (node (node (node (lf 882786900221427845) (lf 1080983768276009050) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11745452175) (lf 123151745450060) (lf 11745452175) (lf 11745452175)) (node (lf 5839167513) (lf 8117513225325939146764) (lf 5839167513) (lf 5839167513)) (lf 9298289549712696230074)) (node (node (lf 5301985295) (lf 622616) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418967) (lf 9932890132) (lf 135801968418967) (lf 135801968418967)) (node (lf 778327) (lf 108863999754296) (lf 778327) (lf 778327)) (lf 3293453)) (node (node (lf 14429642887) (lf 8264952087519248678956) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 1004418176765280294) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 111057922768956) (lf 16712016103) (lf 16712016103)) (lf 3391821)) (node (node (lf 1237135) (lf 1008905279020630068) (lf 1237135) (lf 1237135)) (node (lf 13893165199) (lf 101164197019656) (lf 13893165199) (lf 13893165199)) (lf 16309182643) (lf 13087408144))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (node (lf 16107536528) (lf 8265123242996786741326) (lf 16107536528) (lf 16107536528)) (node (lf 121510733439179) (lf 801722101559345172) (lf 121510733439179) (lf 121510733439179)) (lf 139105000128732)) (node (node (lf 1224996691971768328) (lf 117653516222488) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279119897) (lf 1044916484390510612) (lf 66524279119897) (lf 66524279119897)) (node (lf 942115) (lf 115461874925636) (lf 942115) (lf 942115)) (lf 3391773)) (node (node (lf 10537361547) (lf 1135001672419475500) (lf 10537361547) (lf 10537361547)) (node (lf 14430036103) (lf 909834883244310596) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930661) (lf 1044942872938086468) (lf 68727060930661) (lf 68727060930661)) (lf 3359067)) (node (node (lf 417827) (lf 12482936890) (lf 417827) (lf 417827)) (node (lf 63228026216531) (lf 7453367386077380771848) (lf 63228026216531) (lf 63228026216531)) (lf 9298276040563618513076) (lf 11544059948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13826023502) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 138552290541646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045651) (lf 111060070252556) (lf 64327672045651) (lf 64327672045651)) (lf 8658034793)) (node (node (lf 11476885643) (lf 9150593946049359642640) (lf 11476885643) (lf 11476885643)) (node (lf 33538661834773) (lf 9150666047623862812768) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605909) (lf 9002956945263654748180) (lf 68725718605909) (lf 68725718605909)) (lf 2023647)) (node (node (lf 12013756563) (lf 10469605404) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 13288333382) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 828760191998033970) (lf 7852630117) (lf 7852630117)) (lf 3162419)) (node (node (lf 121506572230805) (lf 113261375242286) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291233317385788735498) (lf 990902975072010314) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040714415) (lf 3285391))) (node (node (node (lf 872488965) (lf 16912769148) (lf 872488965) (lf 872488965)) (node (lf 33538124898317) (lf 136354475212896) (lf 33538124898317) (lf 33538124898317)) (node (lf 5839151175) (lf 990868890009960460) (lf 5839151175) (lf 5839151175)) (lf 8389615707)) (node (node (lf 95118293049483) (lf 1080958476085461016) (lf 95118293049483) (lf 95118293049483)) (node (lf 134152768102548) (lf 1044909887320743944) (lf 134152768102548) (lf 134152768102548)) (node (lf 139103322218715) (lf 101166478721066) (lf 139103322218715) (lf 139103322218715)) (lf 17249018081)) (node (node (lf 85771907383428) (lf 8265069172313467502620) (lf 85771907383428) (lf 85771907383428)) (node (lf 516143) (lf 1826924) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 8117513249515194957880) (lf 15638257831) (lf 15638257831)) (lf 3293509)) (node (node (lf 778267) (lf 12080283700) (lf 778267) (lf 778267)) (node (lf 59929625468997) (lf 76974940848136) (lf 59929625468997) (lf 59929625468997)) (lf 7852679251) (lf 3219847))) (node (node (node (lf 4764852231) (lf 9663873040) (lf 4764852231) (lf 4764852231)) (node (lf 16040452239) (lf 981902372551442508) (lf 16040452239) (lf 16040452239)) (node (lf 8120967253) (lf 1098955282677858316) (lf 8120967253) (lf 8120967253)) (lf 68727329366077)) (node (node (lf 13892722831) (lf 14630469656) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 801722103908155412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827031) (lf 127555697705016) (lf 1827031) (lf 1827031)) (lf 3440913)) (node (node (lf 2214797333) (lf 113261241024556) (lf 2214797333) (lf 2214797333)) (node (lf 11953940565910645915652) (lf 1099000915765919782) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081641) (lf 1098999263142838332) (lf 16712081641) (lf 16712081641)) (lf 3408207)) (node (node (lf 8191210140627507527822) (lf 9298167918430513791028) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1843407) (lf 115457848393736) (lf 1843407) (lf 1843407)) (lf 68727597867061) (lf 981874338628845584))) (node (node (node (lf 1677795333) (lf 9664299024) (lf 1677795333) (lf 1677795333)) (node (lf 92487031319405306755432466) (lf 1008923970718318676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733373595) (lf 8117396136133673811988) (lf 121510733373595) (lf 121510733373595)) (lf 1056863)) (node (node (lf 9731940489) (lf 136347495596056) (lf 9731940489) (lf 9731940489)) (node (lf 136351858475188) (lf 11140849702) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990885) (lf 134153572876356) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 14698111123) (lf 963864884029325356) (lf 14698111123) (lf 14698111123)) (node (lf 1630405) (lf 990899676537126980) (lf 1630405) (lf 1630405)) (node (lf 62129722466349) (lf 990907373990936658) (lf 62129722466349) (lf 62129722466349)) (lf 3277149)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 8117513223126915891208) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1135043461982748852) (lf 94568939421740)))) (node (node (node (node (lf 1335429) (lf 1597524) (lf 1335429) (lf 1335429)) (node (lf 129204361732267) (lf 16107044948) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158293) (lf 9396125708) (lf 64327135158293) (lf 64327135158293)) (lf 136905775456441)) (node (node (lf 1155085) (lf 85767544340504) (lf 1155085) (lf 1155085)) (node (lf 64325524332597) (lf 9127583752) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605853) (lf 93469628776486) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 1220629) (lf 119857237147676) (lf 1220629) (lf 1220629)) (node (lf 33539064504349) (lf 14966931530) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241477) (lf 945857082320977976) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 121506840682637) (lf 131953073193006) (lf 121506840682637) (lf 121506840682637)) (node (lf 129207314768011) (lf 1099000918181838922) (lf 129207314768011) (lf 129207314768011)) (lf 13577380161132323242088) (lf 3457393))) (node (node (node (lf 4630618117) (lf 131952334995532) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 138555109113976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804116066455) (lf 8117450174931155845132) (lf 135804116066455) (lf 135804116066455)) (lf 16980599019)) (node (node (lf 6346382602072256233604) (lf 927837185984806936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107957927) (lf 9396019212) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553499295962) (lf 127554758180906) (lf 138553499295962) (lf 138553499295962)) (lf 3187075)) (node (node (lf 98966516703364) (lf 1134992876326518812) (lf 98966516703364) (lf 98966516703364)) (node (lf 565315) (lf 1004396186532397094) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 1044936275868319800) (lf 16577781927) (lf 16577781927)) (lf 3227975)) (node (node (lf 1319063) (lf 136351522422836) (lf 1319063) (lf 1319063)) (node (lf 12249052438445024641036) (lf 7453115184498247565320) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16577896691) (lf 3539325))) (node (node (node (lf 11208302727) (lf 6641530507245635469328) (lf 11208302727) (lf 11208302727)) (node (lf 11745468561) (lf 1135026961187029068) (lf 11745468561) (lf 11745468561)) (node (lf 1549304248956272724) (lf 107762072190996) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 114852675792889672121417788)) (node (node (lf 13892706439) (lf 16912449560) (lf 13892706439) (lf 13892706439)) (node (lf 3825655861) (lf 1004410478975811604) (lf 3825655861) (lf 3825655861)) (node (lf 12987084341976450695200) (lf 13288128572) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178773)) (node (node (lf 3825475609) (lf 123156845821996) (lf 3825475609) (lf 3825475609)) (node (lf 47834057990151) (lf 1099000916571226162) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 8117477227315245695044) (lf 7315742763) (lf 7315742763)) (lf 3162451)) (node (node (lf 2214797329) (lf 123157516910646) (lf 2214797329) (lf 2214797329)) (node (lf 16174932113) (lf 134149546344456) (lf 16174932113) (lf 16174932113)) (lf 139104933028083) (lf 107213926793240))) (node (node (node (lf 79174032212100) (lf 119856431841296) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213615283) (lf 1008926169741606996) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003407790235) (lf 81371108704276) (lf 138003407790235) (lf 138003407790235)) (lf 909407)) (node (node (lf 1187977) (lf 1008926169741606936) (lf 1187977) (lf 1187977)) (node (lf 16644513972) (lf 12819251250) (lf 16644513972) (lf 16644513972)) (node (lf 1990887) (lf 127556905664586) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 8043618171440365453450) (lf 1135001672419541036) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1908933) (lf 122608700719172) (lf 1908933) (lf 1908933)) (node (lf 7584211051) (lf 1099005860212736104) (lf 7584211051) (lf 7584211051)) (lf 3473761)) (node (node (lf 819750800901554310) (lf 688204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410953375891) (lf 666609714691473420) (lf 120410953375891) (lf 120410953375891)) (lf 16712130775) (lf 1135001675037114412)))) (node (node (node (node (lf 1335431) (lf 14631329882) (lf 1335431) (lf 1335431)) (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852433477) (lf 828739301277106188) (lf 7852433477) (lf 7852433477)) (lf 141303956185273)) (node (node (lf 42333143965709) (lf 1116978477548142616) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702591025331) (lf 828737104602660872) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057741) (lf 107763280150566) (lf 68725987057741) (lf 68725987057741)) (lf 8658067553)) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860061) (lf 14765514844) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1098979471933276216) (lf 7047274567) (lf 7047274567)) (lf 3522875)) (node (node (lf 990879889489084564) (lf 1080959575597350958) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1053962173196812426) (lf 115455969452114) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1657395039200706664) (lf 3178869))) (node (node (node (lf 13221568645) (lf 119857706909780) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852390) (lf 1008919572671742028) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553853078) (lf 7748542315054057996300) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846315707)) (node (node (lf 774704907479523460) (lf 963869282075574296) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135802102669479) (lf 1004418175020449804) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944732) (lf 127555295051826) (lf 138553297944732) (lf 138553297944732)) (lf 3318163)) (node (node (lf 5838921751) (lf 9298167905236374257692) (lf 5838921751) (lf 5838921751)) (node (lf 1614019) (lf 1004410480183771174) (lf 1614019) (lf 1614019)) (node (lf 8121098345) (lf 990899676335603772) (lf 8121098345) (lf 8121098345)) (lf 3162443)) (node (node (lf 1269911) (lf 1008905279020564532) (lf 1269911) (lf 1269911)) (node (lf 13893198023) (lf 666607515668217864) (lf 13893198023) (lf 13893198023)) (lf 16577880275) (lf 734172510832263184))) (node (node (node (lf 11208417415) (lf 94567664025616) (lf 11208417415) (lf 11208417415)) (node (lf 11678351504) (lf 1117024657037197388) (lf 11678351504) (lf 11678351504)) (node (lf 51133398278219) (lf 9932996628) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606975708)) (node (node (lf 10035172900632860393480) (lf 123151745384472) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8120639543) (lf 945837291984273428) (lf 8120639543) (lf 8120639543)) (node (lf 843877) (lf 15570108476) (lf 843877) (lf 843877)) (lf 3408153)) (node (node (lf 3959660571) (lf 94563637755948) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504384708614) (lf 990893079467360312) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 945863681135755332) (lf 16846250187) (lf 16846250187)) (lf 3342675)) (node (node (lf 15100813469) (lf 1008906378532192310) (lf 15100813469) (lf 15100813469)) (node (lf 16175079569) (lf 7231952413996934955016) (lf 16175079569) (lf 16175079569)) (lf 139104933028021) (lf 10940022812))) (node (node (node (lf 5033271307) (lf 138548129792016) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 1117015860944044116) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029609626) (lf 8117450179329202356244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105583)) (node (node (lf 5570207763) (lf 1135039055815114776) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 12348809272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 134154512400466) (lf 1925283) (lf 1925283)) (lf 3162411)) (node (node (lf 51131384569877) (lf 9298122878036193493036) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663051) (lf 945864779774967878) (lf 1663051) (lf 1663051)) (lf 16175194347) (lf 3162467)) (node (node (lf 8486322024707295297670) (lf 16107044940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089988771729391762) (lf 8117234002149041668108) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16577781975) (lf 13087703092))))) (node (node (node (node (node (lf 90119) (lf 1335372) (lf 90119) (lf 90119)) (node (lf 162734700691494) (lf 123159127523406) (lf 162734700691494) (lf 162734700691494)) (node (lf 7852433491) (lf 9395732492) (lf 7852433491) (lf 7852433491)) (lf 8658034805)) (node (node (lf 13624254603) (lf 1116971880478834704) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286643) (lf 9150593984532266614870) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057755) (lf 909808495837659156) (lf 68725987057755) (lf 68725987057755)) (lf 2056415)) (node (node (lf 14161191059) (lf 8264952078723155656732) (lf 14161191059) (lf 14161191059)) (node (lf 138001260044443) (lf 13154115652) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 16375513196) (lf 7315726437) (lf 7315726437)) (lf 3440943)) (node (node (lf 85837127663780156267462668) (lf 100067235512366) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 99739700883462732043010058) (lf 1099000917913403462) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16040943791) (lf 3260781))) (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 136354072559706) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045589) (lf 828739304498331660) (lf 64327672045589) (lf 64327672045589)) (lf 1153058410315186360)) (node (node (lf 81000834017453136196747268) (lf 94563637493784) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1098979476296319124) (lf 1004418174752014344) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718556701) (lf 127554489745446) (lf 68725718556701) (lf 68725718556701)) (lf 17249050865)) (node (node (lf 99516339626131) (lf 1008892084881031196) (lf 99516339626131) (lf 99516339626131)) (node (lf 11658900734477227950124) (lf 15571083368) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16040927463) (lf 9002893914660080746552) (lf 16040927463) (lf 16040927463)) (lf 3195205)) (node (node (lf 270351) (lf 837768491838160948) (lf 270351) (lf 270351)) (node (lf 59929625469003) (lf 122610311331932) (lf 59929625469003) (lf 59929625469003)) (lf 1974505) (lf 3252619))) (node (node (node (lf 1105927) (lf 1135039058432458864) (lf 1105927) (lf 1105927)) (node (lf 16040452267) (lf 131948912214092) (lf 16040452267) (lf 16040452267)) (node (lf 8120967255) (lf 9002956940865608237068) (lf 8120967255) (lf 8120967255)) (lf 2072701)) (node (node (lf 9731956875) (lf 13825064984) (lf 9731956875) (lf 9731956875)) (node (lf 135801968320663) (lf 14966489108) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 111063023042616) (lf 778319) (lf 778319)) (lf 3326221)) (node (node (lf 14429905047) (lf 100067101294636) (lf 14429905047) (lf 14429905047)) (node (lf 11953940565911115702338) (lf 990883183862710310) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 136905372803301) (lf 1098993765584617532) (lf 136905372803301) (lf 136905372803301)) (lf 3457357)) (node (node (lf 1564823) (lf 1135006070466052148) (lf 1564823) (lf 1564823)) (node (lf 16040714383) (lf 9127297032) (lf 16040714383) (lf 16040714383)) (lf 2007157) (lf 89619861962768))) (node (node (node (lf 1140924423) (lf 810727103401459728) (lf 1140924423) (lf 1140924423)) (node (lf 1466419) (lf 9298140911126400680014) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 828743699323617300) (lf 138003542139091) (lf 138003542139091)) (lf 140754468896988)) (node (node (lf 9731956877) (lf 119852807913496) (lf 9731956877) (lf 9731956877)) (node (lf 8120639513) (lf 81371108990996) (lf 8120639513) (lf 8120639513)) (node (lf 106994141370981130044981282) (lf 120959433146436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440925)) (node (node (lf 12550643867) (lf 927836086876094508) (lf 12550643867) (lf 12550643867)) (node (lf 118211393151111) (lf 1004413780731969604) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722662989) (lf 1098986069003436100) (lf 62129722662989) (lf 62129722662989)) (lf 3391835)) (node (node (lf 1368227) (lf 117660227125306) (lf 1368227) (lf 1368227)) (node (lf 50033618214931) (lf 882780301003620360) (lf 50033618214931) (lf 50033618214931)) (lf 1135043461982863540) (lf 13087637548)))) (node (node (node (node (lf 1106053) (lf 688163) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 14362001492) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995624981) (lf 115458116829196) (lf 51132995624981) (lf 51132995624981)) (lf 8121032761)) (node (node (lf 13624369291) (lf 9298167898639304491024) (lf 13624369291) (lf 13624369291)) (node (lf 64325524299827) (lf 9298240000213807661152) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398294557) (lf 990873289130475540) (lf 51133398294557) (lf 51133398294557)) (lf 2023615)) (node (node (lf 14161240211) (lf 113260167282716) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 14966898758) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693637) (lf 9002839868166017318962) (lf 7315693637) (lf 7315693637)) (lf 3227955)) (node (node (lf 121506572230797) (lf 11677630510) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314800843) (lf 1004423676739420234) (lf 129207314800843) (lf 129207314800843)) (lf 8855513644349823500462) (lf 3375473))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723179) (lf 138553498501216) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804116164807) (lf 76973062193164) (lf 135804116164807) (lf 135804116164807)) (lf 8389615675)) (node (node (lf 86321394720901) (lf 1116987273641295896) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772796967) (lf 74774039224328) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 11408998442) (lf 123709890977949) (lf 123709890977949)) (lf 17248952545)) (node (node (lf 98966516703378) (lf 981870486714220572) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564859) (lf 16376127604) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 9002956965054864048184) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 188431) (lf 117659824472116) (lf 188431) (lf 188431)) (node (lf 51132458639373) (lf 6124949611188743929864) (lf 51132458639373) (lf 51132458639373)) (lf 7852679219) (lf 3391869))) (node (node (node (lf 4765048839) (lf 79169937670160) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 1008923970718318668) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510256153) (lf 97866467393556) (lf 6510256153) (lf 6510256153)) (lf 68726792364093)) (node (node (lf 11745222795) (lf 15033171992) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 828743701672427540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827023) (lf 12348915768) (lf 1827023) (lf 1827023)) (lf 3457297)) (node (node (lf 31337759285257) (lf 11543412780) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115943859833552900) (lf 882798991828877354) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1117024664621465828) (lf 127550597431356) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457359)) (node (node (lf 2214830105) (lf 102266795671606) (lf 2214830105) (lf 2214830105)) (node (lf 1974479) (lf 120955406614536) (lf 1974479) (lf 1974479)) (lf 68727329169461) (lf 1080953530431176720))) (node (node (node (lf 1677860873) (lf 113259361976336) (lf 1677860873) (lf 1677860873)) (node (lf 102816619602099) (lf 1080981565829988436) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855819) (lf 9002839851673342902292) (lf 138003407855819) (lf 138003407855819)) (lf 1056831)) (node (node (lf 10805715085) (lf 138546787287064) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475188) (lf 14966636582) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876163) (lf 127556637229126) (lf 1876163) (lf 1876163)) (lf 3408159)) (node (node (lf 12550627467) (lf 1008900880974118956) (lf 12550627467) (lf 12550627467)) (node (lf 1908935) (lf 1004423676336767044) (lf 1908935) (lf 1908935)) (node (lf 68726792233005) (lf 9003002015344788996178) (lf 68726792233005) (lf 68726792233005)) (lf 3318163)) (node (node (lf 3691372583) (lf 138550948364346) (lf 3691372583) (lf 3691372583)) (node (lf 102158438020455122562727954) (lf 81373255860236) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 7986667575) (lf 981879287706239020)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (node (lf 102815948431499) (lf 16643981396) (lf 102815948431499) (lf 102815948431499)) (node (lf 6241820741) (lf 6789149493632830849036) (lf 6241820741) (lf 6241820741)) (lf 141303956283625)) (node (node (lf 15944059559947) (lf 963856087935844376) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864341) (lf 14966390792) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555767885) (lf 97867675353126) (lf 53332555767885) (lf 53332555767885)) (lf 2105473)) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (node (lf 68723570860085) (lf 14094426194) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 990893079265771576) (lf 16443547845) (lf 16443547845)) (lf 3522871)) (node (node (lf 121506572181645) (lf 136351119769646) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173398212802) (lf 990907373118521426) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1657386792662171752) (lf 3482023))) (node (node (node (lf 4630683653) (lf 113260637093966) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 113255335444556) (lf 11611234445) (lf 11611234445)) (node (lf 1108007568553951430) (lf 8560172032700990390284) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599003)) (node (node (lf 702640716170477700) (lf 12080021528) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957911) (lf 14966423564) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160135155868) (lf 11409391658) (lf 123160135155868) (lf 123160135155868)) (lf 3219847)) (node (node (lf 1237015) (lf 8043744272225569259548) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 1004400584578973734) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1098979471933669432) (lf 15503777959) (lf 15503777959)) (lf 3260743)) (node (node (lf 1319055) (lf 138550545711156) (lf 1319055) (lf 1319055)) (node (lf 12249124504285601103884) (lf 8559919828922833928200) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16846332147) (lf 3359103))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (node (lf 16174669997) (lf 1080987063388209228) (lf 16174669997) (lf 16174669997)) (node (lf 1549291054145634328) (lf 111060607123476) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 114852675792886373586534460)) (node (node (lf 13892968591) (lf 113254932774936) (lf 13892968591) (lf 13892968591)) (node (lf 31339772813337) (lf 891794096455729172) (lf 31339772813337) (lf 31339772813337)) (node (lf 17248821469) (lf 13556596796) (lf 17248821469) (lf 17248821469)) (lf 3277077)) (node (node (lf 3825410057) (lf 136350985551916) (lf 3825410057) (lf 3825410057)) (node (lf 12027736550504854511682) (lf 882806688410271800) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 909834884116725828) (lf 7181262891) (lf 7181262891)) (lf 3195219)) (node (node (lf 6509830169) (lf 131953610063926) (lf 6509830169) (lf 6509830169)) (node (lf 1974497) (lf 8117333079141820743688) (lf 1974497) (lf 1974497)) (lf 136905641320629) (lf 1335320))) (node (node (node (lf 1006739467) (lf 123154966773776) (lf 1006739467) (lf 1006739467)) (node (lf 102816619585683) (lf 1117012562409111636) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675210) (lf 1098959680723976212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 115457138689183988937637950)) (node (node (lf 1319057) (lf 1080987063388209176) (lf 1319057) (lf 1319057)) (node (lf 1531963) (lf 14966734898) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 13556875338) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 1286173) (lf 8265105209906579554348) (lf 1286173) (lf 1286173)) (node (lf 1613961) (lf 1099000917779185732) (lf 1613961) (lf 1613961)) (lf 7584211023) (lf 3490145)) (node (node (lf 1035927981531652258) (lf 14362001484) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 133605092909203) (lf 7231790286609372577804) (lf 133605092909203) (lf 133605092909203)) (lf 16712130743) (lf 11678277678)))) (node (node (node (node (lf 1597575) (lf 15033172003) (lf 1597575) (lf 1597575)) (node (lf 129204361715851) (lf 136353804124246) (lf 129204361715851) (lf 129204361715851)) (node (lf 5704818709) (lf 7231952416195958210572) (lf 5704818709) (lf 5704818709)) (lf 1153058410315284712)) (node (node (lf 42334217707533) (lf 1134992876326060056) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 882780300131205128) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555702301) (lf 108862791794726) (lf 53332555702301) (lf 53332555702301)) (lf 8658034801)) (node (node (lf 46732801187861) (lf 927827290380402716) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661785629) (lf 14764728412) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274535) (lf 7453367412465659838520) (lf 7047274535) (lf 7047274535)) (lf 3326269)) (node (node (lf 990879889489084556) (lf 9298167915131978907694) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8634058124478159274122) (lf 1098993770618060882) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194345) (lf 3195253))) (node (node (node (lf 10000375941) (lf 131952334995540) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 1135020364117164108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 8117477196528920117260) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250203)) (node (node (lf 1140973579) (lf 1008905279020367896) (lf 1140973579) (lf 1140973579)) (node (lf 135802102669463) (lf 1004423672578670604) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553499295900) (lf 134152364916786) (lf 138553499295900) (lf 138553499295900)) (lf 3326211)) (node (node (lf 12282159251) (lf 95669054717996) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 909818390569893926) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860044900) (lf 107759387836476) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244363)) (node (node (lf 1269903) (lf 1135006070465986612) (lf 1269903) (lf 1269903)) (node (lf 16040714443) (lf 91268592222216) (lf 16040714443) (lf 16040714443)) (lf 16577880243) (lf 774708755769425936))) (node (node (node (lf 13355901063) (lf 774698305845559312) (lf 13355901063) (lf 13355901063)) (node (lf 16107552940) (lf 1008919572671791182) (lf 16107552940) (lf 16107552940)) (node (lf 104576584825608357357961290) (lf 134150351650836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 140754468946164)) (node (node (lf 1224988445433233416) (lf 131948912148504) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136281) (lf 1004418175557320724) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 884796) (lf 942181) (lf 942181)) (lf 3424537)) (node (node (lf 6107144219) (lf 963864884029259820) (lf 6107144219) (lf 6107144219)) (node (lf 14430101703) (lf 1044940129259290680) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 9002956971651933814852) (lf 16846250155) (lf 16846250155)) (lf 3178841)) (node (node (lf 123156108116112) (lf 9298167919530025418806) (lf 123156108116112) (lf 123156108116112)) (node (lf 131956429406352) (lf 828737105475076104) (lf 131956429406352) (lf 131956429406352)) (lf 136905641205941) (lf 13087506460))) (node (node (node (lf 5033517067) (lf 963849490866470928) (lf 5033517067) (lf 5033517067)) (node (lf 8929043885775664726162) (lf 1135030259721961556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956382669815962) (lf 882786898073387028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105567)) (node (node (lf 5570453523) (lf 94568469331996) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124557991190806554) (lf 14966784056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990851) (lf 127558113624156) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 51131384569869) (lf 8855446056262632734764) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033081294923) (lf 990900776048754758) (lf 50033081294923) (lf 50033081294923)) (lf 16175194343) (lf 3309923)) (node (node (lf 3825524745) (lf 16643981388) (lf 3825524745) (lf 3825524745)) (node (lf 1089990970752647314) (lf 666609717912698892) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16577781943) (lf 12215148598))))))
set_option maxRecDepth 524288 in
private def p25978 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7d60f381f4887f133421f443d899a10f221dc4cd08750b2619882c8859b0cc4166428383d60a0a13ec1eb04f90a060f58280845307a4114436b867e0daa1cdc34107350e761a0839c87ff0d0c1ff4437899a10da21cc4cd0871136e26484da88ff132c23f447b899611ea23cc4cb08f111f6265847c9b170d046c54e91867e3a4272bc3431cad1b0e0f486c29b7b13346de41a383d6068a6e1c3311b8536e60f38db88f53010c3a046df8f521b7a751cd9903f614b41bd46ef8dde06c2750c03706993a7e0928e319c620d3237dc7a90df51c563d487149d3b08441844e9b82ce066274cc5d11d2f0d3439687a49d2b091404482249d271b643d242518d2a09440e64e9180c214dc1b54e8f83d618e431982829d1b034c067802a869b0cd41a64d8582de3612745c4070842107463d43fd86860ff2744c15d03053a1e20a8d5a8ddb1c8c3764e858c720c2a741c21d061523c6228844d088623c2740c57f0afa140a73fc2e705ba230273ec0b1034139ee50a8a1d07c6289273cc52d0a9d39de02a803b00e9310e1d183b1188539d664084091abd39ce6488d63082635ba738c335006e048c718834c87fb17141fe49d993b2234a729ce53123539be0b280ad033139b6353865e9cd713342fe836308790ff608883fc910f23b403788869cd31a9c6ef8e550a05399e1a085610a05394e72989569b7708dc6dd488d91f201bc446430d865e0c324ecc2db13b1399608383fe9cc7005c00f80749cc3395472c4e5f807604b472ec01b00e9396e0b7830e9cb301540fd4e57899613341fc4e558a6a14c434a426b83ca09aa729c31913d939461a1810707f9393e31c830c9bbf1a9c6ef4e4d86860ff26d7c1e70a5a07da382cdaf0e09392e0608240861f0cbc1874e49865e18e41874e4582ce067a361c5610122089a107c6c3041d38de2c585870a050d2619a8348841f078c03d820e98730dec1e1836a986b08c471b4c31986230e461a83a3189130e66188e45074230e2723c50b069939161d38c30987f0efc1cf4c31988230fc1d68c308d871e0436142d985b239144d182df1369391616c88b69c871a0c33c86269c831a6c3294e3f865e16dc2dd83109b4f0ce42ab8da71c7535861d483a51ac138f601a8e389c77078c03f820e9c73143c1a74e378762143c2aa833503c601ec01a820f0dfa0d3a396c76f0e591b663b786d89c6b16942d086949c670b9c2e84e318e5e1b6e39086da9b3314dc6cc4e2f823e060a716c6890d0a1a0c0f982d1038a094a715c69b0c5a15a424886551c531664713c7af0f621e42712c4c10d461352333c0b1015a199c02c802a9c47143432685729c4316bc21080fb024609ac38686d49c3f37dc35286949c3b0cfc26784cd06d5386e30a861d0d2938660a884210245385e129808b01ae0e6a70ac07f04191c363d5870c9c27384c2b5856d14b5384e4b085691305384666181ff1939383e675850d19d9383608884009c1700c41a54e09867e016c06b836a9c0f110422488ee9c0b021c1cc4e0382d205941cc4e018f721c126ffc4c109aa06046fec7730dcb1ec43724dfb8b3637e66d7874a9bef18d43198502817b15642c740bb8176004405e41f983ce07e26fac087073536660f38d989be715741cd8397004618ec2814df18a26186c2a74def835603826f6c6370962198a6f5c15f08c537a62bc859a9bcf15e40f782409bcb021c1ce4de3896219923bbc7790eed378619786411bbf15f434a4ddd89960cbc321869483471714088827e834306840d981a29bb70b6c4e84dd98a4a013c1ae4dd7807203b405b4dd581e602e2314c6390d291896314867b0c49374e32583b30ae5374635a87249b9f154c2b84dc78072371a6e6c0f500e9372e07680749b9302d40c581910399371e07680b89b8b0d2c2b98dc18e521e163d387848dfb370437e4dc38c02051c166473d8e7a37063d587249b7f065c0964dbd8c02051c21d46d78f1a1b5a09ac6110c2e1a52097c135002604ba6ddc085016936d61a08db49b7314b415d805d03f536de6d8812a9b6b1584048839a9b67140c2c785b70d2936c60818101039935f6267858d079532ce1178cb28ccf062c0c880ad039a04046be46658cca19e43334d7d83ce02dc015818b032235f26c8c1eb053e364239cc76f0e7136be3dc878e8e631eac39e46b58d6a1cc26d6c10502611d1e3cb87468f031eac37e4759845e334a35dc6bb0eb11ade35b87809b57041c0964da9804204b2399c6b70e650d4619e83509b4f0e2435e87009b4b1a6c2cd4741867a145c1a8470f820a04ca35ec6bd0e811bfe38787a70dfd368e0728da18eea1b3e3cb86ce9b3f05040a2802a9b3b050c09f802a9b3718dc0b4847a9b3301840fd4d978112091411445ed8536041413f45e78bda13b42f342d99b2e0b9416c88c09b2f276416b88d291e7113c226844111e5365618989e49b27100c20b8d209b2304142dd827e9b1f06d40de819e9b1b238452c844914a1362e0b28169073936266c48d2b0762347a6c4c3ab074a34926c3c3b11a71360e340867f031a064c0e64d81836e06fc0cf4c2d985a30bc1d78d4a985b0ec41d68c2c9aff35fc6c08d8319c136163408679042e0c3a6bfcd7f052a0a1c65f4d83851632ea6c0ccc11aff33441478cb89afb01740e64d7b80820d426bcc03f026535de20284171911) (q (ReplayFast.packedGroup 6 0xb6c16e81231d2617424edc9db05b623527b0c5bb04f91e2e3c580a69af3065c6bc4f5f810a08827aec51d00960d727a9cf5305d93d6e28a8ea89eb3169c1314f578b7239927aac33105d53d4e34083310d1e0bac3104f5186620ccc7a7c05503e93d362bc85988b870fdc21f45bf8b8616fa32ac62f0ca93d2e04e81d103093b6e0628eda9e9305cc321847a9e8f1ab431140c7818e03240154f458d5a3d0217dc15d0c5e0bea7a1c5ff05a13d060ee84da9e7f076477e4f3d8bde04f41594f3b8942061279cc4a90f6b0c743da4e139b3a00ac13882cc9aeb15dc2cc4a8f951e384c4bf4a8f9c262a3c2b78a569a6b3ce469a860b1ae93ce6304860f1a6d3cde225845114d93a6629e8e989e6b051c21f4f338c5a391a798c1630331355661887af1aaa0ec46b44f2f88a63632085c10f02160732458c8b10ad222b247ec56d11f905960cf8e4502ca089a796c49d093e125c49a4f2b82ce0c3a794c1671c9d3c9e0e8869b013a3b326f7c1d10da21bac6f74da19b420382792c211061d3c8e01c80b48d7f1afc36f81589d93074c764471b8e36060a3a7c74f0ee93c86082827a8e2f051c21e46778e2e19da723c69d1c8d3c7e1a1834108f13c7673f80e29cc3038c73081828e371bac38d47b582ba18bc3da81849e37057c2304ed787760ee428e8ed707153c660518f178d8e1cba78ac6710ca93c4e34486629e23190410c830e9c7b00ec71e802a9e1f00ec786ce3d00e93c2e0b484af033d3c2627584f90bd13bee10b8efa9e0f3b2c1dc4f0584120c3a781c5130bd13c060ea8eff80de038a77ec0c301c13b362b48ecc9df709dc01542fd82ba0bf277cc5791bce1c142cc4ef782c6059401542fd863a0bf277ac5b91ca13bce0e682c104a53bc60f682ce9ddf1d9c3a64eed82ce3922775c67b0d06198a3c5c6c70f153ba631a8ee7845208e2772c6a91dc718e43314ee1820e04c276fc5f90d293b761bf8edb8af60ee22dfc5bf0d293b662bd823e9daf1af437a4ed5806a029a769c55f04513b46320830e9d9f18dc25686629d9b03042bc8e389d9739fc0704ec989421a741ab4ec78eea1e3436787711c0203042bc8de90f2e080c07142fd8c5e0bf2762c11502b13b0e70086c88c6318c41bf84629d8308542b14ebf9b3a0b3a75ec64308fd3a8e2bb8ea29d7700fc05b47b58caa1bb637687b49d7305842314eb780aa07e2723ce4706ad3ad629681f89d6705a423e4eb18aee0ee2757c62d08c53ab60b9864308f93aae08d81828b3b1a2c21e45978b3a19ac2cb4ea381860ee274ec15d03091b7637286dc9d3315dc2cd4e8386ae1dde3bb87989cff1d2c3644e758af60902734c0e30f36166a730c6cf0dd1392e35d872a9c8f19543bf87729c7b014402981cc9bdf37bc0c24da39b463a9a71cc0e10b321e6e369879a9c43006403a4e198a223a6270bc35f0879385631687229c17030c071471d8e3a1dea6ffc1110b8a0a026f9c1e71cd1199e01f866684a30ccc1284dc9807e372261fc341187d371619a8dc49bd7079c7514ddf83ce39826e9c1e51c41369e0e98dfe9ac30d0470b49d99d1639d23ddc02f1c311ee62868dd28f6f0cbc74e47b186663a0a3d7c3ab1ac11eb61d88e3c8f5700c472347a78c6a377a3d1c07f1b4d1e5e1968e4a8f2b39fc4ec4779866a38e23b7c3351c151dae2ab8e148e47130c6f544d5868237ca11fc32d047d08360f1820c871b0ce41c643578982135219bc33706ad0d7619b835c85670cac1594241865a09021c4c33907110ac619582b0847b0cb411e426d83ca09b21a5c33506950d1e19a8346869f0cd41a743ed86760fb21acc33706b10d6e19b835a87d30cec1f443f186760fc21f5c33b07d5118e26184628773131c1dc445f8986117a378c7230de11c76391871c8e2f1c8c38b46d38e461b4a0d8c77903611bae3bc86ea8e931de43a447518ef21d42390c7790ed51b463bc86d0801b1c84006471f8e421c7a363c7210d8d1b0639086c08e271c8438946c58ede1b123adc76f0eb51e363cb87948e9f1e5c3a747098f2e1c223bfc7b10f5d1d9e3d887668e8b1ec43a247038f621c0a37bc7b90ded1d963dc87648e971ee43a547198f721c623bec78d0f451db63c6876c8ec71e343b1473f8f4e1cfa3b0c7ad0ec1139e3d584e68d671eac35947558f561d5233bc7bb0ced1bde3db867689cf1df427346f58efe139a0d8c6f503611bce37981b08de31bdc0d846bf8de206c2006c6bf00191ae635c800c8d671acc0064ea980860d4217fc32905fd0bee19482fa85fb0ca417e4461898611821ddc4c707750e1e19c838687170ce41c5438586720e121f7c33b07dd35de20f8d769d2b07a474a4e85865e3a1272cc1e71cb135ee19e8d7a9ccf07a47334e4f865e393a732c3431cc93a9e0ec8e249c77155c71d4e038682380a702c3411c0938362e28e0c9bcb0d046f24df5868237d26ecc3371bb1366e2588d9a84a70ccc12943cb899e0f2a110c1e9044108960f48224844707a41114ea5868235ea23bc4cb08ed0e7e1a0839e87330d041cc439786820e5a2f6c1eb0bd90b2e19882ca859f0cc416742d186620b421fcc34307f10c46197831086170cbc1854309865e0c220fdc1e703f507de0f381f683fb079c0fe422783d2089a6cbc1e91b2d09ee0f5827a84ff07ac13f4401868610021fdc34307f5) (ReplayFast.packedGroup 6 0x2d347488b8687cf0f9c5ca84171f26132c5d0845d14ed146e26684cb09c616ac5948fa317410f9e343867f0992132c2118a7714fa121c3308a8286ab011c1aa43e58b220f7a1aacb8f1f262e645d383ab17522c9c33f868d0c3e101c3048a48808f2b6c3d48b8115be2dbc1d28035164e142c7c88b9900fa0ce426684cb099e2c745208a43146e20c41a783e507ce0e0c39286b309ce011c1aa851a963b3e442028b9895bf2e0458e84170752025456f4b1d87523e4404a8687099206ec0e184cb16d6117458e8a530936067c4924b819f2202545c58b8f16ce0ebc2058adf899206ec0e184cb14862914244819f12412b6e7c880950376070c2658ae315b6066c56f845d1702100c4974b8197022b8a568c64f15a12e060bf8ad08a37146c70e8b809f8f16ec082829f05013f1626584cf1c093e2635a875507da0fac270837f066d3cde26484cd1e6d0d6e7b384c90376070c26587a91f11013e027852506b51ae635d86b89e6f114c79b4fc38d0e19fc26484cb0cbe12d23dcc2310f713f0626584cf012215841cf4fbf8b760a0225cc64709713ef626484cb09693eee26584cf07320e5c00884eb06a13ee6335835691cf132426588e69f6f13342658f5e9f6b0ebc1a7489991362264242889291cf239c474848911293ece2dd85ea9db3031476c4fb183a63eb67d683569f5f115c3b087269f5b1ddc2cd4fa780aa00ec6e64fa3820e10027cdc44b13913e4e26684cb1f093e462dc8e569f13066425b4f85820e0fea7afc3431c193cd635484b31e813c863218173061d3a5e18e88c29c6313741a645718a1e15c26dfc6ab0c4d18a63538628973f14b44d04b2980fa0ea47cd4b1d87c2120423b845d0752290a58bc8d908a62912588c56107392bd612181f895e312d40b484be958712d425f8ab382d211fa1c4c07d0aa60e224d0c2b503f5261631c865e87130eac1c4478787620d2a3adc6830cf61c4e2f0865e8e1b180479a46d7842e05bc18443ef8b7211947324269804202e20f0c0f30175053e07f85b307dd04ce20f834c824b053c57a8b051566078409281331586107c580828d160a2bac1978331066609a457882f9130a07bc4d0426996020a3407d875a8267053c5828ab303c2049457a83310dae04cc386826913a51c36582870d026700fc2028417162e2c74083819702651b5e1978b01029e2bd45828ab303c204947d18af105f20cc44d08aeb066607bc4c2412596022bec57a8285024a2b0c1508b2f0a2216bc36b871315e23e143888f89162208ac59485510746193471185d30efa1e1a389cafb05422cbc36b8b0105f21c3619789e48daf00fc2088423162e2c740838dbe824b0a145808af50e2605dc01b80fb083e049436a86d70e1a1cac3ad8af105f209b4585c4df06991d6e388822b173d1c4e20f8b01065e1c4c3888af105f22792389c0fb050a1c4c27184df0b5616cc58b8b29160208ac3ad83ad07462c7458880f308ca3ea41ff471396020a1407d822b173e2bc417c803704da1c4c5854b9f9f0a3e245888b290aa20e8c287875a96171cbc594850f06991e861d68778855f0ef40438465073107865598af515d60abc5808fa315e20be40f046f589d613e42f141e1865e0cc44e7414f865e0cc47af8fad160a2acc58b86f5050a0784597829f0b763e9c5618283173e104c009802115862bec01b8e31024a048c0bb814f016e03b4549475b806e0cbc1a7872f0e521b6c3c281250ae61cb618e89e483c33d7c7d68ab30dea0a1458281e11f262b0c58b84110b5a1cb47c885d08e5b00dc2088e9683c32ca427c8f8915e23d7c58b84110b5a15543ad80050e5a07823adc4f91f122bc42aa8f5f162e10442d682851602193411785d303c21e843ad878507de3ec471146f5865e0cc4790827d0b763eba0f0c33515d6078437a85250a3e2c2c1b78b229f63116c1d18de516213ebe5978ac316023ec47d78b289f631a24340865e9f5f0a6432689b69f5b2c142878b289f57006405c4fa98026008405b4571869e37042b84b9f81f22e7a7d3c32f066216ec14e827c8e5b1cb41a64f89865e0ccc7c44fa58ad238e27d1c2370e213e8600980211f3f03cc05b4f9d8666098a3dcc5550f713e6e22e838a9f330cc41794f918c0a3e42797c5b91c992bae5758f791e5d3e5e27c8228973f03f419783311ebe0a0c2dd8b9e9f2b2bd47af8b169ef70b7c4a34f2f95d63cbc7bd4f93865e0cc408282829f230cc43ca82f315f53e3e340868f0c4d3dee7bd8f5106f53e3627c85e49f17003c00d81309ea70cc47a941fd803607f27c4c0850451028e03d80a29f0f03cc1314f85865e0ccc7bec561012208a2797caeb06620ccc7be84e903ed36366c68a4f1e5e236a7c1c3310f293e0600983509b1b10ac6c68447089623727becf7d15d53dae07d82910a123a4e74987ba8a1314241488f6a9eff0d7427083ec8363131c06281b09ed716bc7b54f7d86620ccc1a8800f03e93dee19883330a6e01840fe4f7986620ccc6d74f778a9a187a7bac019016d29c62168a709ee7147419b4f7188ca37927b7c61b05e53db60cd817b12613dae30484210ba13da600882289ecf145c6bd4f65930e0b7c4594f638b72178a7afc32f066238ce08885c505051e7651882df13ad1c4619783331ebd09ae2d780fb1ec609ac388870d0db21e7471981229ec7))) (q (q (ReplayFast.packedGroup 6 0x14a434a4a6b8b760a742f44a4d8a5a2bd249bc2111e4124ce010801301e2065405b492382d211ea47cc559073d23ce02d81cc91cf0ba40fb489d8b7e0a02066c4cf019a073244cc1e7067e14dc6fb4897912e0eb41d18d42912f34f41d38d3890a7227408e89328e4f1c9c42989ad02322322429c11f023622da393c8911206047448846b791e623e44798445150d18362b0809109620e722f2c5850a0516ae2b5869b0b310eee0618577077515ce2dd85e28a37023c236839c8a13021411344018d4a187a0ddc3fb09da3e02027c29115ed01360268f910802013c1ad8b98809f10041f3804f009a146c21684cd0376070c1ad87a9158e066c2b9850906ee2aac0a888968ae72b1c26683771556054446d4509957e00cc04e850906ee2aaa284c04b02a20d742b9807088030f9c027804d099213340dd81c309961204200842d0f52066c2d58509149e124c5424509899a132c28445ab899213342658923126e121449c44018902013c0268f910376070c29d8abd008e045456f819b06ee2a9c0a888e6809f3d9c026c53b009a0f9c023804f06a60dec56d8ab687070a7413f404d88020e0c0328b0915be0f9c2858037069a1cac3b1872f0db61c9435a80f5009a10b422ecf911635013656f83e70a361334265835d08b2115c004804d0c1a04840e9845d0a13127c2448a4c88bb13341ab87750d9e038c4294401809e0e0c26684cb08ba16e420080130b5511761c18b0915be142c01b834d0e4e1adc28d845d089614fc2c884c9099e03d41ef445d88ba2c2456f83e70a1600dc1a687270d6e053439286b50a360cdc1ae804d0a16146c26484cd09963cdc5358a6d0a7e1a8c2bb83570ee21d2c1dc837f148111761c18b0915be142c01b834d0e561d8c26684cb1e6e117422a8a6b090a290222ec48115be045402783e7099206ec0e18449085a2b6c7b68abc87070f9c1a9853b06f503b62dd85e4814f00041a6404f809e2cf428580a716820f9c26684cb07062ae40768b49082e0e841a3872b0efa14245a2842d08ba29aa284c4cd09960d0c7068f931f222cdc2848ac68707013c59e850b07ce14ec0538b41099a132c023803307060e9456f872b0efa22645a283431c1a3e4459b85098a122d3244cc42d148103b60278b3d0a160f9c1a9853b06f6146c26484cb099e03b41ef84b70b2205dc0cb8ac715be00dc1a6872f0e4e1b6c35b853f15c63cdc7c8812101fa2d12027c04f157222645a48a719ece3f0a44cc04f157201040538b4116960e9c33f868d0a760d4427685171cae187c5a68ae3168a101c524404f8376070c29d8095008e045456f804f1692066c1bb817b1532054444a404f8a76011c08a804e814f14ec0538b4b0a0e3eec7e08b35169615547e28ab90462011c0198a711679029e29d8fc51572011c5a48fc1166a2b7c44c8b3d0a1600dc1a68fc50e5e2ae436383af00f6029c59c4899822a2d2426481bb0386132c7e28ab9033605ec1bb8a9902a22262571c60916992b7e56f8ae3083e10845bb4ae388122b7c7c8841f16d52b7e57184ed1cae145c7e18ade95c713342658ae31f020fea571c40916352b7e56f8ba9082a2e6256fc427081e2e821f3c4cd099e0f9a56dc05515ab00e46e54ad1856a09fc00d89a095970a84558c197025d29f67c98ac694ef0a6c6d647b9807e04c228dc4cd099e146a2b9c6c10e7512e625c8f9b117d12e622384531179053e0ec8da2814f08b40bf80a6808f011c5938b2d029e15cc7e08acb0a0e3eec56a8035076212e41a54573964e2cb40a780471f822b2c57185731f762b522b9c3b30aaa08c4283803515a237120a7cb2d008e3f045938af314ee2c840a78fbb1611053e1d98555046201ec2838335006a1ee45998f931636102c3d68c350e4a1cbc39482f70eaa1b1c3c28fc7014e15cc57b8495029d29de7e08af30aaa08c42838fbb161200d4538c3b11b8a191c7de44b98aaa08c403d83b1006a12e23dcc33508461ee46e087ac8f130a1409846c5812a08e22d5c0551b990d3e1a78f17014d12e626484cb0971147e0e88e60808f011c26584c90a3e2cb458a83ab0b5601f42a98b270a0e29c432385730f121b140538177096d29c67de8046906303d4343c03b1cba04c225cc72f0e521b1c3c280a70ae605dc25c45ab805a00d45848377152d147e59682331605146e28f851d07cf2bbc7488b0e87070e941a543559e2e0d2a027c1bb038602540cc84c9099612da023c0950376070c023804f15c6066c5748b270cfe1324346861f0c1210641c18a7d091224ca027c04706aa013c1f3851b07523e4c33f868d0996187c2d5845d080629da2d5cba10832292228dc355008e013c1f38f9309921334265851b1742100c343451b8c122c9a1f3cb27172a146c30483e68a3719fc346861e87cf2e547c98b8b081a3e4c5c584cd06da29c45bd404f86aa011c593867f0d1a187c0278b6716ee182420c838308ba3e4c5b54383899629da027c68d008e19fc30f8355164e013c30483e6809f2c9c027851f0a3a16aa027cb27006a142c20b8fb50e4a1cc45ca851b0d6a0cd4346867f0c3e133426583e710622ac41a18e0d06a62d540f284e7009e2d347d3837a809f13242658dd9009e111c225838311e92ac659385ab170e0dc41018ab09063132426684cb17421a1e22e8a75088e29aa2d5c4cd099e) (ReplayFast.packedGroup 6 0x2f0264fcc9f17a50f0e29783c30b1d4146204841b1add32262108419080e3222827c1ff195541365d6822d1781412e60982031801412667f8203194933f62028cfca08f33d41018ca0993f32a41018d02809301240258c9ea08b31a4637841118d539c607e84131ce1408e1569023054940361bd83d12019410e15682b505552efe8218bd1177e08045e25043a08608140ff8ca6a08732641018ccca083143c2858d029a5f14c40fc4d278062386220ac4150852104c69744159a4e1054690503f882633f281ec03f1b5540ee212815111b140e66748c9d04062f2281bcbc719ba080c64d4e4f82e6393a7d6c6a31f5940d62ee8400996b092c12f4c95996a080c64a43c98cfa1a2c80d40bd879202f26b8cd711ace101c6ae4d71880a10746b85033806e10a470c4ffb853a197a2e2c5c51ff540c62878e0ea05740ac48b502f8ab6163a79bcf37114140b6342867d0cc51d3e3a78edaa05727a418c8954a05312245215021896e198a7f3c96308a6228a5cacb951f8b3f148104fd99fce3f62813c6930d22042c1fd50259912104463e5021a042233a3bbc7770b2d408e082812ca0431134464501f8d6e285c7e288c8a03b0544633501b8bba188a76ece851dba393a80cc33f067a0dea80bc2111e551186316815f092a118238ec6850cfa197c38985d91c6d0bf6764871d05f930362978c0ca02b12741ab4d558ab20efc1cb4c318d261a442ad82291fe202240e647af986235543d783b3075e355a809c31713c140461dc837d200d3aae2538eaaa01f06d426d500d8a5e163a805c48102c1402618a83171239401e2578eb2a00b00e405b4fc39f862802801c1cf10ad400624389149fff0c5c4f54ffd8efe19427fdc11107fd3fe6432887b05ca21326d9c55b1b653fde1b380629feb005401180b69eeb003c7ba4ff3824e066236bc26f0dad3fc60468fe29fdf245c4f4831d145d0ac609c82b09fdb0e9463f4feb8ad2391a6cdc5bb04fd214e6cd8852819303240314fe98ad227fa7f3c1d303ae22427f2c32314693f8e2ad82289fc300841404fdf8192050c0314fd789d23f5a687c28d1a1d34365198919063a27aa148cd1d18ce0a446864d9b9b36047c4764fdd923a12245144fdb8bb239b278bcf3b1e2d3f6646781cf122d30e661c852f06f53f5e275858e9fab12a424a8a529fa715641cd4fd1810602040e64fcf801e004406c4fcd8ab608927e5c08d0399226e44d811f117d3f261378e4f037a0b327e2c45308a2284a4ddc49d090e26ea111c55b04453f0e24a89f89f8307ac1684fbd820a35e27dac4f509f2163a6f9c15d036122be34986850d221a2c7408df303d207ac4574fa3859a0b2c0a181f89dbb05bc11249818d0a1a2c13c88af9f460b420c1c4a703051f563ea88af12e626023eacedd0faa25ba717c15d062a38ba7d1c1bd06213e6e1af84369f0309bc1864f7b83ce07ac1654f6d8d0a19f432f471b8a4e153a2f2c4a705f70bec18e815d0e3516262c485e496ab35145aa8d3e9917322c2028c7e9ea30c8c47f4f3d807e04b279dc343067e10da79bcf7b12ad1f5676e8973114d1f4e3e987d50a053cce1b5805f05a13c5e6cf843c9e17315462b83a318b93b76228844d11553a760b483fe9cc303640e64e57892e12644b24d6b887a35ac21b46ed811208920b0c1611dde18c20c1c6530dda060a70ec5cf1369383645082e51281379e2588eb28dbb1b740ac4ddf8042006c06c4dd384de370a6e2c14705a1370633e868b0c3d368e62d8d050cef0a4465e45ef865617bc33b8f3c9b37046442940cd83b603326b5c14107fd35861378e4e9a8709bc7278d39837a0b42671c1d306323a72626c47d08ee05b47264c3f8916288a61ac4ad08f930be22988a094df11245374c2b9b620522614c6930d221a2c1688301039925d64ba849d12b925ce227845312e530361af858e975304340e64ba79b12309c60f83a318411de61d18778970f05cc0b583fe834b051c1674189970e25ea0c3c187034a0622389c6850cfa1c4a000c00106952e8617388d0973301740fd4a8d9bfe0b42540cceb182a0e9467b48fb8ad62802475c8eb11f62a042278a8c972b234c516844f142d2e3e0b98310815302a467b8ceb074234025bdc06103f123de02e8b7a91d72e3c47b844d11d52e3e229845114f52e2e455844711512e1e229844b12ed25ee4578981089225ea5c0c3a30edd2dee15d81fa96ef252c2b48958815302a467383a719c502a61d183ad19e5029605480030149093e127858e96df252418b895896d730ac1d18c2896cf2d9c67183ab18112d9e1d883a318192d561d28c2e969b021405c4b4b9ace35ac1d28c4c969300e405c4b4583b606625a0c3bf1be92cf6150812e96730064112466783ce199a135c29704d52cde2ac8c3e954f17e45534b35806a1e1a594c4871e652c760e98f3a95eb3d446ef4af38522374a574c3331ac123c620e8ab88d6f23c435b4ae38a163a82314c32f0c512b7e1508f5483630cb40d84631818a3b720b0c1610c612afe1968de680f708c403d45c38bf2170a17dc31d05f51ec60ee8f0a8f5b19043d847ab866a1eb23b5c3350f55078e0f1876a957b132c6cd4555900220b418e87dc80f701ec2aa820c957314441a64aab88ca0e72553c50109fe367c015836508792a6601d81308e2f180438b4a878a4e)) (q (ReplayFast.packedGroup 6 0x12241ab50f98ada127c5db4e27889e26b22cac6511c4e16526e2c6011b89435e10c86410621423686b8e90801b1024006475d84a6098a39dc55d08d60e72360c30d1ef9139683f83fe89c3423439b433b81160f041cc409788d61522038c46d031a12da006c15101fa0cec019804b085a1d7427284e106ba1cec36d86c1001a048404b80708ebb054407e8033009610b41f690f90eb943ee28b85eaa1f31b6c3608121013a01c287bc5b9216711941ff4f1b87c619c478d46578646173432b418582ba0c740c2459f8d4a167c85950f589d613e42f550f39ece0662878c9032012242a76fc4cd1dbd3e962df8282834f1a6c7d240e5886a0daa06fc0df034e03922e4c5c90aca1942877c1bd06193c760618f1d077543b627484f50bd52ce60fb81f509e62ce23bbc7771d4d3f2e11080891f953b0e0f780c10af21e5c76180e2a1d7177431250458bee189a20ac415208943a627984f905023e8a873c2e105ce26d2872c5c50e19438e14d82f4a1c32024403802aa1bf23144e882d7135130ae61581cca1bb07a411c4c4784663012528c5c51eae0a92520c5e309ea153a470c405083a311a46dca4111b6294422288e091b7110c22888da94832364520844b1491436e27984eb0a9d436627b84f10a9d41960f49064a1af36f46cc50d58e2e2dec0d24ba9866204fc5d490d38bee0b32745ce8b19d5434618e89e09abb0cbc198829b04f5322e645841f08123572867c9211496128452250cd885a3d72865c0f504c1432602080b6a18f05a40ee84af03393c6e2478f1aa18b17d421b50c38666162c34a417183b602c40cf416d82e205b284cc03921314306045839aa17f370c2e28dbca17b04644e250b982e63af41fe90b8a17705cc85cc64306192dce5ce841316e5385e2fa8e16a16f13c428085e2a16b1084572416d82da00aa836d06d0a0542ce82d8694a16306fc23f50af8c6e11fa75ec1731d7942b677c8b88a15718ec31f8502a13b144484e50a9802a009c0964da9802236a2853c5290bf2140a852c4c70982297a849c25516f5000e26384c30005422e849909a8f3f00d4845873d06951d862e887610f3d0e3626384c300fe155c1c650a38d5642862fa861ea13f006c0964387973a3be457340038e6a1ad439f8725070e000c1a5508b898e130c84544ab89861304255509d88220d34725909b898613142d683e8a133021c01544ab8c9612aa84bc6b506b1425626284c102a2102422b908721271d543af50918ec61cda1c2c4c70986154c1c2508f82a2115a7b9c4c7098a3dca846c76308ad422e03e8386a11300dc20983491c96421e26184c501fa0faa842c04b06b10e2e2a9838a8af703142bd4b118baa176c2c446e9866217dc34a46e78ad6333a2a3c091162109a62a385410a0506be0098268830f005401180b881bb075408c809d030e1b9c37486df0d9e05640d780dca10717f421e5081991e31fc1d08c869c3b172c70e507f8b8216f434a507d8bf21a542e0843ea0f714b40fd45b58b6e16d434a5079824e04a47464e75818a39d283bc5f30be2140a83ac54d1b7d41c62a29070a0e718dc31986830802176c6b583631bed0e461c883caa0e3152c6fb465d8d4a1972837c577018639a2836c023073941ae2ea8400a0d317d421e50678a661a5282bc0c520ad41960f38252a0c70c5c4f250578af2166438282408af715ec76d9057048141862dc83f89b2b253c6ca89aca0bf06fc0ce4ff3836e06fc0588b451fe604a406345498aba0e5a2a1c5430a9237da546c1470e2e36f45bd8a8ca0bb0bd46e1505b8a8e15046fb50599db23b6c82bc7510e1540fe0268b269f631a8c7d8446386fe15dc34d8569092218b42c987990e421d44231903d83560ee280ccaf1168a12fa801c90f13c60c745064fdb8d461a745194133805e04ca59ac50f1669396e10b8e5a9df3065c81e4ef383aa400a61ac6371869379e3198fda91e300c44784ca58c6e379a0d2c60103492dee29b8b7a968315645a045c38282170a61cc32d1df12e2e1998ef292f7406461c42dd93fe0b744e8418992f606245c54a5d994a2972806c9ff05ce2312652ca5708a6237a4b7c201194925b66018cde914f229c4b7844912d922a6220844f11513a2e60482311961300e6018e8a9ed315641cb4c03846608bc6014e8ba0ae301a6d9c08d060204340ba45278a4e163a4ecc35f0e2d1c4e4ec8e8b0e251c76509891109122842127c0f5049d1c4e81f8c5e849f168c1274691a0922f3a1e4c1d70fb1093e1e487130d0a19f432f85dd0e3603cc1e8824f0d2209542988bbe8d231c4c342867d0cbe177438d90190bb21a2c7bd871d0d22050c6978bbe849f0f2438986850cfa197c2ee871b01e61a2c17982390ab60954127900d1a863da41a84abf818a2afa298c53103ed1a4634986910cfa1a2c7bd82cf0b1214c46d982389dbb231422489f694df113c5374e8393aa0b6c4674cb593ae0b6c4684bb78d463a0c2cc424f8a62093a5d7cbb704022eba1e4cedd196a0f245df87130e35415624086629ff7333c5e981ff19513b7676e86850cfa416482a8ffb0d1640d4829c3d90fa93fee0799053196a3fea82ac6850cfa416482a4edd848e3b7282cc5271be2197a76ec6850cfa3b7282bc231046632ba7fdcc950462412a76ec55b04463fec76e5055996a327a829cbad0462) (ReplayFast.packedGroup 6 0x7ac0f4864306211d1e23f84790c6e12fa3a1c6ab1eed1bfe2fb82ce8da72d2c6218d59075630ea350c8971a8a34fc1d08d4a8cd31d44390837f207a3aba318c31d1d1113fe7fe877289f71ab426d426d8b6609b2259c37f1879117e6a384051a810fc60ea806f1d850f561bf8e148387070c34a412b854204aa1e4c2a102610be62fb82ca84db03fc17c826d0dfe38ea1a1c16706110d0626284c307e10cfe13782cb05921a0c877433d8a1e2e020aacdd1069900a6352901a804b1a0c32f401f890a058200bc33d0052007c012801707a243841ea881d02aa20bc1a081bd102a0f24412833f0686110462043d5879220344128155105e1b4c3fc848506fe18c40b0874d0e96200c3b3877107aa1f7c776820920b10f56391866921f90f261ec833d8da6098c014801f004a005c870833d0e8d0d061a08343215d0cf63e283d7104a076419e848102aa20bc35386d30ff213fc01483d5103a18c41bf81610e9a1d2c40187670ee218e41ab865f0cd21a84391882b0fbe1774794881504fe17dc1e443d582aa20bc0ec848106820d0c75e8abd0c6e1f7c40a809d1e7e200c0aa882f0d961b94717844d0ffa20ac2ee8e6c867b45643e28025002e02dc40a834102aa20bc652881d012a1b4c3fc80c1067a12cc41281d90e8e122c318837f0e9a1d2c3a187670ee20ed41ab84050cd2117a19ec48b02aa20bc35386d30ff2198c31c8803079e0584406425b83b203820aac155067a20941ea87df0902121c8a94155867a209434e81550f8a07641ab87750d9e1b4c3fc80c12296038a0aac1550052007c012801704b620a42b490e084b70554404856f04b61f9a1e4c4411e7620620aac80902aa20a41ea87df0da61fe41e48f1f103a13ec3b8874b0c621d1e1e7880c87930cf432383c908b612d227dc33d104a127434e835703b20f6c3e244bb818207646d0835687930cf44128809093a1a741ea87df09760d041a1881d1d7a200c40a83c906ae391c3b9831b062e1dfc3f387fd0ca2171c2e5882b09f6065c8a644fb8da6009427d8ee687930cf41e4882482ab20243a384810da61fe42bc833d104a450440481550e8f0cf441283c9067a20941ea87df1e3e207424386d30ff213be2bc8bb6867b0cf432383d7079a0f643da433d87ae1d1c40488290ad2055640a83d50fbe191c27f84ef067a0d041a18c8b1ae2065c2f582a1174e05543ec474790120f5c414856907aa1f7c731881d09220d046b4837f079a203225dc341068618bc8aa43d599ee12ec3a38f2707aa20a23a3c82503a61a7440484a90da61fe41a08343101a0d5c3b887730e961b943bf86311db6207475e8803030a0eac3a944bb99ee20940e9869d101212a40bb8647004a0cf400b834106861f1405b87af06ae12ec3b98ebd0dca1d1c4014f2790121b4c3fc8f2707a21f1267bc80919ee0f5c4144cf78da61fe479383d90f891b4e36983d919ee1f7c8a8880d0da620940e9915b0fce202424f83db105215dc2b68bb6a2b709543694cf78da6095436982590fce456c417882922a220341a0834322ba3af440e88090ad60d0467b515d8fce20bc414869b0aee200c18d88090b5638ac3c8881d0efe3c7c2408654a2b71b4c3f39151101a09644148341194a2074404856d19ef0dfc67b5159867a0d043d788089cd31a7c06185770a7a39a28abc577176d3ee615e81fa8cab15ac32a464f993e1a4432790369ddf3ac477787228e8f02740c247438e861d1c3a587751f720ee2369c8090da6009419e80170682095c05c8a80a2a73c7c40e4d5784de0a92620c43910311ed6404880d10520cf41a0882f0d3615a43da8e6322ae20741bf8d568f6b20243e28025002e0d041a187df016e12a404e87b51882200c1bf9152a2af20a42b4869b0f8a20340618e63103a18b41bf84911d621d343bf8815083a1942731c4af1e3d1b4e8a8880d0f8a398c369914b105220bc34d833d068220242b48be717d635d41d287990da2037a3a9c31d0ca91b4e8a8834106861b4c40e863708ee12b41ef46d38f8a452c4149151101a030c8ab8eb10ea61b4c07181d50fb1455e014801f004a005c1bf90e0a2a316348a85155900618b48a9cebd1039454619f834101ae0f2a8a7c1bd036a06728a6c4ff00520ab415582e90505452e3e2806f0fb132ce66d8cb31a013c7e0b48f1ea2931abc7a04d7d81ae35f28a3c163024e06728a2c5c107f1450e2a690a2a28315a45db4a8196ce2a0289fc4a7124d44f617388d4a2770ba46e951398c6e0ffa65fccbf18be0a3c6274cbf851a0a6465f513784de0bd2497c485093e125c49751358942074c7234e619fa23982899c5b90bd544c615082f4a25f17dc896c6a50c4d44ae20082f4a253177c28c4fe79fce25827c6c4eb1f1929be4688a6f1455449e6e29125822236f2891c141221944862dc83fe811702240458562a23f1a2c33e8626a0834104675850719d144762ea85db0a05446e46a83171185446688c8c71083a31da88cc41f0842350288bc32313dd44560a0843aa22717d430082f0a223320420c8c7c9927107c20e8c92a21f157c1864f198a6617d41b547ab8f5600d478c510d8bea10ea885c9fb221311344fa45738ae60a8a1fbc33f06c6050421d83f70a05441e666860919a144160a3836aa20702b46d451019bfe370a87fc6a50cbe1a0c20050fd83a6)))) (q (q (ReplayFast.packedGroup 6 0x1fd600b8ef68fe7005c7f947f1802e41c23f7c01720e51fb600b905a8fd7005c83b47e9802e41e23f2c0171d7d1f8e00b8b108a87005c2a147df802e3bea2c4c0170b111f7600b88ae818f005c06347db802e384a3ebc0171c6d1f4e00b8e3c8fa3005c7404667802e199a3e7c0171c3d1f3600b8df68f93005c6ce47c3802e367a015c0170055140e00b85028f8312442bb85690d3618b433487b30ca112e625c89b48f7f32545e0479f9b8a0bca3cbcaeb1646080457d466b8a9a17d46df41c38382070a2f7c69b1d9913f620c87de87ab12441ea44bb874a1e7a072c53301c90f9604390c887bb17c48354343820a3572105c017047600747464187839e3aaa0b0c4c50bdd026e2109050803f082c1e7809b030e008c27e839b194a058440d88070f7e007400f880a82c3082c0c3809b09fa008c1cd8ca506860f740b083d710850f7610583d710710d0e10583d7106505863df801d06fe402c0b08d4509e200541a8889684171f3c04d8c410f99058625d820b0fd213f40f581e9030e3a143f1809b07ba076c00e83430cd6120425887ef02c20f443f5434381e60f72105c3dd003a0f9410580f303d2300c1a143e587ca0f740f581e9030e3a14402856d01e60d0c1168c1487cb0f7407984bb07ba1e5c41a80f50b4e0f943f44797802e140427b84f109fa061c04d83dd03b619ac258906d002a0d44540466b8342067c6c587af0f52199225dc3dd1882026a24ac4b102e10f763e181870f9a1a9c04d801d047607a41ee87ff03de097411c8ded100e206c24a8f351041125604a801d0182076424280e109761b243358e010f2d0f760f581e71b8a026c0c38f350f81026e3ee83dd0f92026a15fc2bf05e50f761ec84948137125404d83dd0f9d02d63548ece813707ac0f481871d0a200400e8023002a02d43f2820b01351f3600e823b04c51f2e0da82d08f7f07ac0f481871d0a200224ac7bf092a1fc428084f109fa13dc3f6844f0fa51f1e0e98e24892b12540f581e9030e3a1400e820b1001125624a87bf804607a400a8f9f047112563f281eb03d2061c74288010fba0c643e5434383d232da04dc1e90632306c04d80a10f8d061e24a8343045607a44b680f3030d0d0e4168495045607ac0f483250f7e0d0c3ee474d81ea40da2aac0f30471125624a85550f9a07a45c0874c8f9b007411d86c587ae098a2aac495003a08ec12e83dd04bd12563f28495105a1f744108555093a201a2aac82d0d3a07a411c84bb803a025405884bb0f85125624a855502ba20022aac49502ee155441687cd0fca208436286e50ee63b22362c1e910421b1458e47cd803a08ec3e687cf07ba09723e7c01d0476097a3e6c1770e9b0f643e44495892a07a43fa823903d607a41848167004600547cf4495803a12543e687ff03de1d340f38ca88e9b19343f281e904721d340f38cab1ece32743e78ca10746201a3e7c0170a0213c427e84f720d9125600e87cf03de12523e7c7cd0ffd12560f581e90612059c3ee874d0f9e129c24a883c8f9f079c685874d03d607a4184816709791f360f581e703d20c2c18486831a711f2e0f48cae8f9307a47fa823884b3095c1ef401d8fee007412a87e5003a1fdc0f380f301ea0964651802309fa209c1cd88070ada327c259c37515010f960f381e9096641341168c94803b00743fb81e90f86209c12b87e5100e061c04f8c03182900763fb8ca3003a0f923e0c8210fae112440b47bf8fca20b418d8800803b1fdc40383d7003912ce0f38027a0962eb200ec4b307b243747fa8f35104e3fd40f58027003a0a9415181971e8a42da00ecff503d600740f384f7002a1efc1558df100ea20b42b48c9e8f7f0774264833309e213dc0cb818b1e1e20b43df8f450a9d1efe0f3864e8f7b0714129402783d6009c00a87bd0ff6310c0988cbe8f7b3fd427e8ca300460e6c280802709e2079c3de87bf177e3fec1ba88970ad2065c25788410bd60ffc38947bf803a005403a47bd99463fd400e81e7002a2d2c27884f7002a14ec2a78df10d5a0d447a08197095e446441e883708c6210232ac62f09220dfc75c44b387b213f465180230736061c32a84b30f823cd43de87bf0fb6027c3e447bf994602740e887c90fd61fbc2bb80c306fe3c1a3dec7bf0f7a02843e4c56d18291f062788015095a0d443d744b389fa061c011839b0f9e20ec3f9809f0a02009c27881e9002a0d4441f87af1d161014256884507fe12ca32ac6550f9e1fcc423809f0ade305232accf71a42328c0f581e91a7e1f243e885770d3616ac3cc87910e421dfc3e687bd06861f2c3e084a3063619523e6c69b09520f5419286550f9a1d343e04d3f813e3052690ccf71946140427884fd09ee1efc3f587f501861a6c6ba87990da23c043e94cf78ada15a43fa4ca381ae16348324c6b86fe3bba634c6370cc1310e28084f10bd531060f48b81816208e25a5c075206d20be0ea806f02b120ae2d3854e8dbb073c36e86308e9b05cc3a648298b0e094a412c825080a1024634482598d6107c690481d8e8618942fb82ea8b3f005c2cf42fb839e12840a982fa903316347e948158486097a406c1971013021c75d48038be614e23fec1b720bd1fe61018ca28fcf00e411c4269802e18f432082688fbf10742038d5a8fb3106420b84031abd1f1618e89b68f6b074c0e888768e9b) (q (ReplayFast.packedGroup 6 0x3fb46434bf997ee2ffc1d18bf891fb15bc47e4d4b883e108420d8d629a8f17fc2fd850288fb05b423e4d458aba132269fc7410c49180e27c86029a73184c30c84c88bdb16fc2f64d2785be233a68dc32511a9054e0ab81529a333464307860b1aa122f645e8d1a9a3b1aac4de87eb0c41346668e86091a31348627481fa977b14d47dc415382a62ef25edd01d17b522f645e8d4e8e8f1d1c25b4d158bba344e352865e99ef07ec3fa87c9039932fe0ca818f0399328e3148ddd0969325650c832512212d360208b4c991b1fac346486787960f7a42cc5b50a05215614b8ce0909729f405c40ef810e02e2073c0ef01ce0732424c5172265083e10788551096047c42448558236047442a420f90a2219c08c88588147083c0514c8182da11ea049c093005531ee08481488f3b1e744684c438f8610e2620d09108a930ae3b1845498371a3c340862297c70c0411c4bbb8b7e09fa55fc993140e2afc4ea4ba98aba0e7a239c47303852e7e3fd847c860f0c1c1144b8b865e09a42644b3582d600aa3a7c74f1d912cce79085c4965b0e3c31f90b107952c9e35484ad09b52c8610582529637017402c81cc917b08145f1489588362252039c05300e6014445e4b15834a0ff22bdc5111d41108e0108130881b00ec2bd440b962a102c646842318f5102e205840d19012c568128c90961f02340e64b0987360e642ae847a960717d43134aff86e210f2421c84302ae05446284843978a054c5dd4047808e210a57bc0471e19272e02389ca900b011c4024801808e20022cfc0470b3d2bd60238e6089cb011c2724aef808e30aa563c0471f952ade0238fa49563011c8614a97808e2ea2543c04720f92276023889c94fb011c7e84a71808e41fa2dac0470b691ba602386e89497011c54349c9808e38d2314c0470c5116fe02385be8217011c08547d3808e1f4a472c047171509460238250917b011c6e447a7808e1e9a3e7c0471ca91e260238af48ccf011c3334695808e386a346c0470f9d04d602381348cff011c6f0457b808e36da266c0471b6113260238694839b011c0e6445d919e1104465404d8d5a4282023c04706f215ec026842d0cfe1324266868d08ba2c522bdcb0f06e2011a267c6b50e4a2cd21f3c1ef0af50d6e22789c8809b133402688cb099213342278a1a809b13345074047808e0b4c33f84c9099a1a3454b815706b6013480f862711921014267435b952e011c0ab82d3099a0d6c58d840903fe0f9c4724047952e011c57f4411848608e2023c04708211c3e276854e809b29f458d40478c0a013430d80471666328c3878ac71f262c6c2038d271eb62c22387cca3008e40cc267c3751611013633f868d164e187c621804c888f111c4da435b8cfe1324266868d1f223102176c8bb117e110445e41c99cf20b42027ceb504ae39e2023c04705da0a140e48ab1009e40fc2678a4b06b62c82267cb1b08120dc458d8b0f165a2c24265850f006e0552208c4c9099a407a176ca9703922c9c60d80468393011c17681c90c36144c5358af6808f2ccc58181c9050a292c590829915ee2b1c0828411008e35e455b4411992a29c4584841105322b1c0e48af705da1c3c39286b5099e2bbc5cf800f0f111c3e28881c915ee0a145258b2111e22a5c01d870f032e2adc01a834c899f32543c4800f099e132c587478985322b1c0e48af7020a1e22538c299158e292c5908a71156e3d6c0234c959636013e1f08f911f26013a1b9c021044d0bb61b98afe83930dcc1428b03051e0a345998aff1562144c30d81c9192a2bba0e4c2670d1a07240f682d10c360bb2558ca4b16422b1c0238ab1156d20ae30d85131e0613d44154373997e3e4467b83e7040207fc5938b1b152e10b41b98b0e99ef0b8426688ca87cf2c6c21683e6997f2ccc14a8b02899f1334267852b06d5132e2168dd8809f132c266804f1ebe2c6a651c5ad0b5e328c58d44e38ba6138c7114ca39f6e2bda650c00f213d32562d38e789887080c54b4c418c46407a55dc9ff118a0b944d4448d948612345294a4b9576292c2668edc94ab114452c4a4b899223742668a4f088a2912246ca5b091a2912521ca430932120c52a4a439496121c52144898912128452a4925915626fa027cac7009e2cca490c921093640a2490c9250906248260dc203207d2c5630f901e95772aec58a83a716592dd60078faa91e7012c4794ac1846e2d3255dc4cb099e38147dd8ac116ea0ecc55d4ac1875a0ebc5604b8187fe16e45a5c6330cc12c7674b88909623004471049cb80723c324dec5df0bae140a4ddcb7b0e2d25de082829f026123ce216815101fa115c3af86b50eaa3dfa457cf21050520864108141087122ae4dd89bd0922272a454c69b0ad23d32453c5f50c45225e351859a908f144c2f54845914e22a4455844512ed210e02f88f29083152c2a28502907f02746f7483d82e6190c7c0483b82e6190c7a483fd061920e61ce855d0cc520762a6881c906f345c68a840b1a2520d606a802a905b02cc05687c2904f144c2dc861b054217a2410c4370e2e17e413f44f789ee14b429580630055206e31b865e8cd312442bb8668902f074c87c480b8d1619f43104807893a4502402c52d03ce144c30b81350b6a157c28148018a5e419a00bc01722391ffe00b90988ff7005c85547f7802e429a0b6c01702d9) (ReplayFast.packedGroup 6 0x20a243fcc4b0d19047e08f811d11250c8e19189a8909f213c440844910fd381e7038ceca203228422789549867101c6194e07880e339269dc41d080e34ea191ca0106462432639c41f080a31ca64acc95129d29ce53f8e0714e508d605082349f6f06f47db50fd80722c4405c50f98c4a17d4862912d10913f464e089c5089222ea74fd0790451367610c8f2a937f1a3c340861e934f00dc74f410982123f42482cd5b09ca1fec26446dd8afe14e2213c4cd0261103e48288b9137e1b744d3440b9b3a102c213840ea1df1ab435485e6a08b1ab48224d6585ea0bac3568c878bee187a61ac1b318692fe65fc8c8707560ec463c4979889225e2625c1f3100530de67a8c3707460e946254c3799ea35941d58c36a15f42bc4d450b39a8a0e5a555caab09f242ca239c47312513b3e08681091d9e09f2870cd4507394376705879b1ae9430e17088a0a16f0bac19883cd20ce41da858c2e105aa23022acc5590aba1a5486d46218d4a18821cfd0f708ca008487a839ea15f0b8446250ab8bd6429e7da85b49a8b15646a250a187ea4432835cfd320d5427e0ed8e9a84a32ac447b8250a13336dc17550918cb2413283fc6e91b6141f619289b686b711141ad50798abe156c69c50779b821ab4312904d150f1ba4175459d8b3a2a1a839d1291c29393e1378e4ea0e335ac80f506da176151a835c4d50991419e7e9839b073218fc69c506587360e6427c88aea0bf12c40d04f9786023e5c141505b8bee1f6a5d0cba1146141664a382db11413eae2af8fab044d1b7608d86dca0a3059c739504d8d0619e430f504b8a8e42ec7be5047887a10dc0a090f68e1f13d4387503f93a60b6c4644f0d803e01d47868502a07b06e40cc4fed8bc63d8c7f64a47949214f452350339a8e1f92818cdbd0b8a26ea72ec0131cb9320e20f840517f60e946414f899f121b527dbc1b503312e2e3558b8a80e700640394f518c6644e271dc49f1f6d2cb671d8f508913127c24447ef8fe21fba2c2c58516590e0e2dd838281cb017c072502988ca13ac1ce802109da0ffa812c01f0a051f3e0f687cea03b1a6c2ca4e998d3e3a622e4c69f0b913ec624f8fb08caf1a6432b4a8d8c022a323efc1eb0fbd1f6e7bd87daa03706540c789ca927b128c49e500b89363edc4984c91882e32426a5cd4b22212a9e00f8aa6992310746484ddb9bb62312804c8cf05c226c27f2c2e111a9357e51789fb0946284a212cfe512350b8e48182e31235103e20784251abd400600c81f89ffb233c1738a2c9feb286419189108fcb3dec3f24ff385ca285a7f6c5f9086d34a61d18d289fa304340e64fcb803e031a7ddc3ab1a513ee648b89b1062a27a27dbc4a5095229fa13ac2750615206e332881b096d1f163e289a49f570c0c1554f2da012445a743c7c308752a9e3e88aa6893312645004beb8fda39b25dacbeb176a0e8c5dc4beb87620e945f54e73811a08a26cece731b3a3a1c205449b89a23cb424d49298216139224dd0cf0932126c49444ff8d3a13fc1ab4fa5893a125c50c4f9f8bea44b2706ce0d12ad3e4e79f8d8e9af335e42644f9196de25027a8cf5112b13e0635386629eff1ebc7bbc08f07313d7e58d81f89e9b16e41554f3f815602bc0154f3b88ce12d2793c5b51e053c7e5bd8bbe9e1f049c094802a9e1b01544014f07889e253a72bcbc703fe326a708ccc119ba08145e34bdd9982326c1008cdc8fef1a0c3fb495d95d62bec0ff8a92928b38445ee480b92ae0b9c450457d8afa15fc4de880a928707b40fb87cf95d61f3a223c945088e250a451c8a312c2113c4ae49bb937637124bace5712e9257e451895f08922582684cd0904062f7213ac27504f20baa77dce3b12050c6618c89029def0ff4389416b861e05ac5dd830a9ddf0cc43e4802b039a04341684ee79c0224ba76ecedd13f524be0f78e74891f24845298a45091e249a490c92f12412a1e54390830a053b7e8738edf05c6234a76fcedf1369356e2fe8d5a993b080464e4edf85ce22da767c32f03993b3600f80170cbd2c5e58b8a489d870b3c89b82d097832f041178bc69d7f133479e4eb98f920bca65bd047179525b64b68c15045a32da755c4e909ea178a750c22f1981391e723890b0636247274bc717203d3a362af84c89b0f0dfc1f34b6b9b0e2daa745ce031689361e1d58d869d1312dc40d84be9d03333c60282311959398e81b8c9f0466009a730c1470c0209bc1684e5593c20c6c5004e47864a0c644f74e3d8b6a16fc1554e3b863e0c8448e4e378bea052271ac453138938be6a382d0954f158c28145c3811a089a1fbcaa707ee170a711c6410c7a2102683c5112062341a648cd4b19213886345867d0c45387e8928dc29c371a3c0e3843c8fef158c3fb4e158fd6187a709c4a120012e3e3218b8e9c1329c47264df79d2237c68808dbc9bdf2c6c0fa4de196121eba0fec1fd04fd372676e8a449aa30ccc26486011aa136de35286e89b631f3c0fd4da1857a1322410c1df05e60aec0e641a3834620826cfca1113ea12145094425884a102a6cec40b085239ca089c113005535766ae8a2e9af33b7c2fe85029ad313e41134d5d91aa1124510445d88ba232450784491425356e1b1853888bb117422784451435349e4ea8d27145935661e78e909aa30ccc4008e089843309c61083a71845353e0858e4c990f))) (q (q (ReplayFast.packedGroup 6 0x22366238cc0910f03cc132488581e625b2428c0851e2d1e4e01486831a2901a603487d500d23b7c034879307b622141e788d30b4e221c5df88510b52168c4ae9107199e223404f8c051ece0dec661908d1b323a4421783a31bee37748598cc6911b113446c4851889a2142443c8cf110b01a48738887110a1e4a443c79307b601a4443488588a2114c1ed8bc500de2212443cbc5111a113c443479380d21e4c3ea489788a611444e247938f2601a4475479380d23b7c3c9488f9d220dea3c9c793199e15b446247938f2611442298ccf0ada2912445c3d106d51e4e0348a2d089e333c2b68a488df70eec0618eca8df3087412e46e7848e3f32291d0b1116e0b6c4d1406980d2148c5df86e71b320dec87c88448c571124315856912f91b9e2918625177e01a488f8e431b6e097412188451b86387c7df8e111e562cb44a042618fae0982291c5450a9601a437386110df225742ea801f0a461a3237cc6e7108a211c2dc836f21891b9e034894100d2228403486e70d4a188c37bc5f510891b9e0348905129e113c4c185cf19a118ae4bc897e815f2c6c75a406d8cd61172034c0af00d201b4721911f05aa0b8459a406d80da02be45b8e27136101b603482d505c2230422e836f0e2d01a64ae806907b641d42a686ab0d0617dc5df8db104ba090c057406980da01a445b45238fae0972269cd99173241a2036c06d07b641d42a686ab0d061a2c3478bbf04ba090c83f80af801e006405c8e8080db0994057806d003e25742a2854b04ba0d241238cad1d42333a1a4c6170c2231c2036c625003e15142a58c1b1c4201a4036868d040f17d422e406d99820c8446a406984ca01a45e2806d19a2210c60d825d0196081c09781db099a04c40218cc3083a284a116ca8f199d081e3128cd10892113c1ba836f01e6330c6628ab91d021c9440a86b51bb23262034c06904ca02be5df881501e63a02034c01f178a01a4037806d108625742a586110a8a081c0578261045a17543eb868c845b222c373888e815f0d24057812f1996065c6418cc1180a04d4116825d048e32b21a4c0cb04b902be09781db099a04c402180af1986301420b83af1489081e224844f040e332c641812f198204d40c68d9504ba091c187420789a609941b78cc506ea330c29d8afd15f203cc60283af06921c9435a835906ba376429185211932081c37c86fb1c021bdc3c98e750c56225c09a824b1339320e2db8659108d31ce6de8d99086e10e429a8b9898e31a342da884698070ccc12e4b35918236dc7f283211c212bfe86a81f516f607dc0a29082953304241404905a186250243fc3d907ae099241dd01314011b5e48d89ed063a28d231dc6d7166a0c2212fcff51359097612e83db04bd103e207833105d60bcc31d82a10bba175c07a833316223974131837703720f5c0e381c10d1e049404a8199097e2bfc1e78e4d1bc23b7231dc40f06620bcc07a868f06661d0c131440f81ea103c132863b06e20bcc38b87ad87ae407a31dc37901ea0dc420782650b460ddc1e783d71622371c31d85a90b6a419c3d682eb0e2e419c309884512da3b7483c822719461eba3d6cd390c26097400f87ad12da211421b8d6b08ce1ebc45147ad848641e488b463b81ea103c132881d06f2413468a87430be20ddc00f85a920e6168c37490a31622371c1eb83cf04ba3974726863b05561eb472f91110d86283c3d78edc8c77397414d8ef7156e18ec6e4883b043a3dfc187440f86e2103c179871708851f9e74b82f2881f03d420785f506f20dc438b82eb003e2c4478b803b087a06f421b87e701ea103c2fa837906e21c5c175801f086e397430c85df10fe168c12b8f4f120921fe2ef80f506e2397400f83792232098a3f3d143209a098c7928e330555103e07a83711622007c1bc840f07ba287c17585f70802176c43f82630b4618a43d38e9f0fce3c3243fc5f710fd287e2ee904d1a29103e07a837716220de4601840f08ba42dc4fa8a991e8a287a54cc0f513ea2c441bc90b706ee406c540440f9806352c07a8e5d1e5e186417585f715320ddc588837905a601946bb848119060f5c85b901b04c608e48328211026e3edc207872717f1103e2078323023e31cc6384c8381ea0ddc72e8c031532352c7978d7719160dc45888edd1c7a406c1e7906719062fe483bcc0908120eac6a9501b962200e480d80b69c7b098c1ef8d7d077e1cec69c4d4b86f241dc22e4bfd87622ff2648cc911a95300e07a8c031cbe283c7a2845c985b30b46694c0381ea0ddc1bc912906e2397400f8c032232098c1eb845c9aef35dc673841b18a9300e17480f51cba0de46e082ab1c7a098c6018211156e1ab422e4e3d85560ff41bc80f5209a37041bb912905d23974588801f079e0f5c2d487430c7641cc71e8ab70be620ec10c8399154d44662eb87d71a72300c2af8243222f200c4de4c03980608e2888c0f51cba0de401d82a11cee082c6e0825290ff1f5c43f472d92221cb450c46619d1e198218bc9e9062e28ba832c211048e090c44e82d0980700e456d8b2095ef101c2108c58943f40143d7463b9cba2c4425f84b5079e18ec6da90648c772acc75e863b0505283e01d8193031a2bda465c5f5049e1a943f784c88887232c507844308962322507c8d3088a285a465ca1f11961144507496d980625b2449c4f31cb2) (ReplayFast.packedGroup 6 0x10244794d9f9eea3cb2244c4891c6915266da85489a5336d46944c4b811a3e5a24ac1690929162e2c58c4a98cf0ba482d4b6f98ce2dba2fec5fd1fe9351e3568b02840f033c1034d178162427a67bc14121412fce24087ae938b1a8c76347f783ce33da1fbc4ed07ed18f634587f684eb18f413a4839810e20e24e1c6a51d99120e2418d9e890f121c4e242ef8dce0bba205c40b09da3942485c9c30e591ef61398d47059e1f5c3de417d983a05fc0be8bf286270c7c189890a98cf0c4c19089ee983b319c68b817b1839392648b831f12a933f679a83de98d3107467e4435886a07321b9c1af01763bb414142ef86e6132213ed05d05dd043613f827d021a392218cc9a5063225025ebc6a9095a31a242ac03f035e04c22fdc4f50bf63e8a333c1ed15d6199a14cc299052a21546294295852a0a4c62f42999982334414c8c50889b26d42268bd69d9719ec765501383b2219278fcf1f06f517061b783ca852308442e0428b85160a42805c2cb059219ec8074fd586f60f341b545938d3e164a71acfd51c690a3e14790369feb0d8c21b4425884a26d271cc1d1013a38e27e1cfc3121928a65148ff5123922d62bb857911693fde6be82628a6336646be85309453124c2548a289feb124448a4fcd86da1c5a6a0c01f06da35041ef440b9f0a05a42054f7f86da219a7a6c9991db6283213dc32f04f53a1e6d48dab1d0d3cb600f8fa90ffd38d652d8493151534ee09487c317b12fd63388bb6973f0fe4389445f9a76117a490c0ad016600aa38ec1ed15d62fd2247c921091e1c724f2c9ad13ca0c54488440b9ca23e1427a8b9e84bf097c3e285c10815325e0df81b703312f0e1e2837a860b0adc15c830503860732147ccab051e2f0c64b82031979389e66e8d6f8c123382447c3cd111d1f163e28f2d21e114c65bd81f50a6201641e547c58f8a43c26a0c3cb106b034441a4c3f82122ada5f6c51b1c4d2fa6765843a97b3064c0c681cc924b37144928dbc884700442114a9384062a4a049c361078a0ef40494bd79c6a22ea5c3cd41170d120e61f8497090627e2182c1cd060a2a624e3c7c905a11f6631b914486130c2c18486790366136a136cbed17b22f845eb826d17d113f63ec84fc9387251422886d68393351c0e44487938e121c4e14d63a0c6286218bc3171361350620b84191a81273633d89cc9a9b0bcc69ecdbd203d16760f68d9915d610f433d859c8b833c842e285c089fb13f46b184051add2e1e6a6841d1a79170618583090b822e1a61fcc3f13f53c9629e85969e1b264c82b8a06894b14f46f4448f891e122c252893a8933125c24c4ef7a016433a4e6c6830d1635e2492cef70b8922ae49288ab092e273277bcf211bfd32ae5ea8d05040632aa5e1cbd5051e2f0a06fc09d01bd069e2bb81a69d9f03d41314ecb8d061a2c3478d789d433b3c13f4e338872407a599cb331c653a7e66d8c5302f6301a746c5c51e9a0ffa1a5c1470c020d2c3864e698322212a61ec195031e2bd2209c41307460ec461e4e57840a33fa1b9c55f06060dcc55b447f8ff611fa688c955145e0c9448b4c77893644fc52d4c6584ba168c129428b98ee0a5c1458c6498ef31dc1448d109cab0e3c25b4e4d8f9a197a587c32f1c123af2044c089161d2276082889c9a37346c4484e3d8b760be2713c3c10399105672684148c8b0c0c3224bc197822f4a5c5c6ab003e2e2c44e4df79a8a37920a2c1451bed15c61d885709c43065c75d4df781aa3fda388c7111d1a142216fc90911220b7c48d4571806a15c260fcc1f1bee0ebc1d88d309bef309c1d68c228a933cac79085489a5339247908f7698c70a3c14c8c62990739544a543a18742320c1d68d288743349469883a11a55372688589fe9a97352c2d3804906f6356612b8b7a9a9f0a0c71991149a97169c5df4d1f816602b43f24c839a460e9c68f4c7594fa02da60fcd251a460ecc60f4c7185f2148a173c8c905ce285a630ca7107f122fe45f80b6984b08642814bf5824e199a45fc0870436158a226c9b5089a114445f4b1d9fde251422986d6928b2c7446a48878036309237bc3d904c9012643f80488c8b157c322458f8f9e3d7a219c4331a9d11ce6308bf5046231d21aec577100d08b60f48b35137a0d2210fc1f104b9081e10f825280d31324525858e8093081c0348c8300921894422822d20b2370c14f8843114108b6034835d040e012464186250bba08b44a7844f11410d76024820719061bdc6df434b88e60732024c3751906081c2a2804906de0d2c1038845034a4162024cc8318e20dbc024836f0a8a081c1a5ca49108901261038ffb128a143c4438c05076200d41a58bc51932331439280490a4a1ad41ae842b1089320e10387d498e3081c2a687d49833292c28145158a2a39e25d7c58d01ae094a4d1c9a3175e08140ff8c18988f35641bd4207840e2e524cec24304b9081e4ce8c47040e36fa623c5a7133930ae21d901e9673090c59c488b91160dea612c01902ea2c6a60dcd4705952676443899d12da20547fd8e5704662eb40ff8c0091c73e8c6d748df91be15ac4714c178a26153a5d8c841166b156c2af8134962b2c547194a498e2e134a4d1cc251762080c60b499d910e22364468cce91f723ec4fe4983860205d24bcc26512f209724bec06f03aa39a24bcc0e904a5230639586091855)) (q (ReplayFast.packedGroup 6 0x16d479482471fc513de28b836d079635f42c48fe30b763ca2200c7a9036f018c79a8de3004a06dc75484ed1cca0db42008437203d067612a819c84b319945ec8d830d1106de0db8299050a0094031912a836f009412c8fb71bc6018c79a81b7080211320dbc2ab0b8a00941b6843f036d096605680b3004a018c00f8f3506da3c5c0dbc401203d06766be825880c7018c0ce85a7016202cc27b8f9d1e6a065c81681b70a56144c73c875d87be007c41a85288a57049c7e5419d8b4e018c05884f71f3a3cd40ce81b7803e184435283df0fe21f8c264419d8b4e018c05880b309ee3e7428980ad003e436c38d854f1cf2420c8a7837920ca06740db8529846e1d72012c67b004913de6f180630b4e31c486d8de50b4e018c0588f3507be0dbc7fb449585ea3584179406380c6144c27b84950a52378c11c825509da13ac79a836f0a5608a4211875b20e114ae6f18f350c72197c33d90708a53018c2d3851306de14a227bc06309d613dc2d385131bc608e42a38f6d1e6a325c1b7886689ef2d1468b8ac6892b152c031c3790b4e12547ce82390fea153c295806304c6091410984f70a53378c11c85470a5113de38d854f21b6007c7e590830252049c6c784f68a53098c6be8cfc892b169c3fa854f0a5614a43878f35092a41c23fac6a500c6007c11c87f504aa31c42ee85d51f16108c5268b35065e086431c8c18966b186c7e3822918762bec59a4c71803e31c23fac5a71f3a1fd411c4063a07a018c72680f5191a08e2726c375008a018c352903d1f6e325c00f82392142076c5a28d171cde3cc456384f7166a3932850c23900c640f4646c5a70feb007c1318215048e151464640639f6e325c82f83750b4e007c79a854f1cf21c6c295823906f2151c02283cb00c61fd45a283dea07b070481e509f8cb619642ee8a4b0a9d345600f87f11a29420e32d86590b6a3062840c0b306a141f612b8eb4973f35ac5cf5073998e0e8c6675065837e058c27b4c8587b63212831cba71b9132160ca818f1396352a63cd081190a31f41d38c7896973d5c5a58e64a0bb0404073505b844e0884279855b06661a32219c433039925be665896f19fd4166883860f0c163412829c95513f6028448b502f990e0baa672c0f5009130fe1628c3e860b0c147504ad189da13a45684c5999ca107c62c4ce599ca102462a502792fa281271bc6e91c6d3dee23389289dab0dfc364874b1d45391e1bf8ea29b271a6c2b48d749ad309348134d4d9e6a04ba696c96d0fa9133e2678dd89a473dec16585bb0a0501a66a2806898e31fc46894c3b98e23b7a1aac03506aa3b52619cd931a4610146964be1821643da5dec4af1e81198633082aa9453014406c48fb94523f0a470c8e1186630ea0b2c1dd02c906060e8809d030115be47d856f1ad1260e58d8bbc819336646f781bd20d1023604681db01e62d14798816907b23a346a6408d811a097417980c90cca0f6406580f317c20aac13882b712da03dc0e6898308d23532617c577102d2f86046905281930aac1ec808d05e6410c13790371c8e30ba046c01f07b203cc81782f301d203dc82b82b5056e0ae411c8045039a02345f080c9203d415e12a83d905e626ee4dd901ea05f0f64179902b9f9a407a7e0c1db033e049c0948fc081930d940645023946a0c9448d501b97a2054462d40bd8a5e02f2809c05f029135a62b68a3292930adc6b481cc91fb28f476c899a91bf0f6c47e83db11bd1f0e2fa84008c5718ac54740c98f86032218cc3db14dd0c4e1898949063119162df864509913fd623a815117f13f2e3878f029f833f2c5ec4487890e1a42563c2551f811bb6376910f158d3f7631c8e078d52197a619c8e1186531a6312912d0bd52f9642386590269216628b861920f221625dacc691c0d274e2a2902f0d2911d65da8be48387023c23a81c285ab26b416a89d28abf18e46894307811a070c2af8306871701f41c54fc19ce608e2789c3fd0551370e8728dc29c1f196c32c81c29a0f341c7074eef83ce01840154ecb84662f1a731c08f0735279e4f38cca88eb11d41ce4c4d8c6e31326d0c24b1b4135a604683011ad22a626a4c51714d5342e765843e97c33f047774bbb8d023c4a596cb2d17762502236c46d1eed2dae6a48be10406342a4a4c949062a23fa5aacb6b16a90c4e189831894b3296474c8a3c930702344c143e7940e27541f38992967325b459c8e62846b15bc11a4c4b8af2205a344c6890cbd04260e681091895394e6ee82b921750af619890b307320e5c15e82069c27384c7ee4c2fa05630bc7294fef88e20e623dfcc9f0f7e08bc81b4efb8d22009c1d98c9e9abf0e8c65b4c85875a0e8c6424be597ce2f941d58bb283471c5c0d1484b817606544254bbba0fa3bea24ccd5f1f4a27d424c8d5e84f709ec5dd4e6994fe124453a4d95817600fc7344479961211e25e6cd95206d1fe63fc8bcc9563020406c45ff8bfe2ac27cbcb8f05723772531c4c1098a131c5314f338bae210262cc40518b122ae4558d628d331a643284f2d85960b62089c7f502253b366de8f329caf404c4d84bcf9d563d8c23f45738ae60ab2313c6ad0c4d279e72b8bce9227244c18a89e69d8f2514396844f1fdd334e669840519b122ae18b844f2235121e45584869c6b010c8114a79890a127453c448b892e122c2518a8a91e7) (ReplayFast.packedGroup 6 0xff42e280b71f9a22bc2fa885082c3019480d8d0508420a5c169804b06a600bc2a9833907da181430380b70cee32f40f280fb15e61eec36a86d90d6a139c35987a50a4a14841c085d306b219240b040b7a0360a5c5918d05008204441fe85c51f9a068c457808d010a33745a680b70c9a00f447743ed88420fb41fe842b03461164142876087db108433b8cbd0ba203ec74942978c4a416447641239a0a108407e85ad02460a146d18297199a10b41f687570e66132c5688ca691bf0eac6bd8c12824703f40178151085a3e2409148b189ae196c25f412d832e04b4081c10320ba3ea22fdc0f3158117b646f83db11610fde27c83f686870d0c2f64023804617ea2dfc55b0b7d161e3478982892f072c6ca4235864a08d21c8c49714f101ce0e5807284f71a2c13d409385a6024a068c0d10721023e0478fee840f161c10348bf83b227123dec1eb0f7920ee45f80ba8693144c1a4459da1523a1a280c1e70b3905ae197816a87ef14041fb422d8a2608b23bdcd1b11411c8e41d89a88de31dc4700877b065a1bc412081371de11b8e061815f06fe0604371874b0eca0ee433887229807073c0e8884c95bf0bac024417d82fa3074611817918d929a6615903694cf068464a4a4798ee3bda499c9fd0d3628023e9ce43223e158a349cf7108ca13e419d83ff1266042a340c695009103be01c80ee8ae3446c45b455183da2bac7ba805900ba32fa27bc1970cc90f2e2c384f6859339e486d8c1a839703cc7ce85a703960b241e58f530f2d0f2e340868f0c3e0cc417982a485930d0c3cb41cb95be1e5c1988f6f039603d44ae41cb8666072c30d82630d1e41d20e5c1cb226209a20e5d1311ece2bac0f68693039601246a5852884d3397c0b2c03b01ea01d41348c0300e60592134c269047206440c589cb06f21e5a134c03b046e299c07a8d8f1cee09a44bb82c884d3364411b837714ce03d473b8b1106e215446c7801f0796098c11483cf07ae059c85d830d07363d5c13487af087236321e5c23706ee299c07a8e771622154412b821101ea2c44114824714ce363c73b8fc705920dc46c0837906ee15c41e683cb0a8e291c77a8e170f2a1f4a523c9230872390c3ca8c1f1b1915c65338d8f01ea39dc7e382c916220de41bb839b07be1ebc7a287b11bb63d5c6198a471999154611b8d8f0456154410a85610432098c53487af1f8e16447ab82c91bb630cc6028cc30ae2333a0b2c03b01ea01d402b8b111cee299c6c78d8106ee319412e8165043a3f1c1648c9c82cb36046328265079e363c113816502ce25dc16490bb061a3d5c341843f1bc2376c446895e98cb31941324c9d8d861ebc6ed888d129529a67568ed31d65299e53380f51f3a283a533c3db1622283c199868f065e300c3ed8239045213ac27c90750bc50d3e01a834e934b068c1fe45c38a12170c0cc431b96de26dc3238f91063626923c5c0d704c5121651f8a67090a29a203ec3ab1b9e01f43c5426984d2390a5f4cc9d198516fe1238526886b10d426441c797d2071c6bc43058b7e0c120b6c16d07fd345e1958946987f07341878c3f0991343e14c89b499fb073c6f945fb8a061f5c103427384e617ea13dc67b057209ea64bc37f1d4632366fc8e98985730ac4624beb803e17745f54c6f8d4a206a615cc2b18c727fc22889f4985730ac500890d13c20c544d48c3b8bba31c450f4c2ba1a2243260cce43223e41fa5ddcb75187a02ea4e6c9cd086d15ee214857a966b095402446fd82f223fa0f1c1e30dfa0cf2310c5f70c412b1e38e8f3c934f0ba4869486788ca151a3fac62f063a44d23f8d0e1004213923edc0631e6a1f6c7cf8b948fb73cd422e47d3983e37223aecc631a1e31ba344d0bf203d06de2118e6e812706dc04985228a570ef41bd44f78c6a3b02200c0b1187906de031912f01263b7a0cec8c91fe626b2049c0930546067425885c50126018c142803d02ee06dc8208c511986332441280fd134d0d8600f882d1f6d06de0ce84b10126018c875803d05ce171462c419d8126453c775806321d63cd40ce86a71bda0a8c2e28c2a833b024c0d080ad01663bac03190eb1e6a067480687951ffa0b9c68f87db092e01544f3419d81260a8c73e8f3507be068433285d90ffa40b4031803d036e0e841de819d1cba0dea0dbcf3500c643ac6e4419d8166007c056802b046e14a41318eed03e20a0a049c03d003e3cd40948127012640b45dd819d016202b438e819103161f4c6a5875c833b024c332829f1dd6363c166806321d61e5401e8c1f1e6a3722049c09309f212c403190eb1e6a067407a81b6833b3cd4031803d21d6065c04982390ac208540ce40938962018c875803d1e6a024c1ed8de71a9606de50783710d1e41c2049c09301ea0dc40db8e1b141d06de03190eb1e6a407a049cf3500c600f48758197031a049c094801f036e0f7c1bd8093077a0d840158213033906de0cb84b100c643ac01e8f3507a209541cb819d86f62dec80f8dc9034a1e545d3403d836e00f428b9080807b06dc20081a10472145c1a88011003e325c30684f7002600f4007836d1f6e40f40d0865b047214ac82f91210c1a196400f8f3508721a2426487f1033a018c79a822909e607e480f8613177d1fc60d086590cb640f42648239003e3cd410c87eb203d1a263e887d707be345c7f1452b8b76))))) (q (q (q (ReplayFast.packedGroup 6 0xa946ab812905823df40e68089137e05a427589e71b863e141a88bf315f51bfe23a8205186d086e169801f01e60ce45d98ffb01262ec437f82551f6e08e47ad821b215e2d9c1e88db484371bfc0a182731e1e086c4204bb185a62ec47fd4bb385a62efa5d8c3db174240342b4913d14692e2e1ed8cb495e7330c1d88cce87f32bcc2f341bb83760fe2301cde509e637943018980935b358c4d64b5f8d0a2d048034b2f846e41440cc4b238da60eac1d884071aa513c62788ad0960b1ebc57dc4fd13e924c66bd837a91d323a485e893095eb00ac1fa8c8091d717542ed87d70bba012430d86130fe20bac33b863903e62f32465c8eb0faa15b46e445cd899218dc45744838d363ce21e9cdf51ece31e2190c8cb131e0c8457d8b9507a6285c0ce83db142a26b479a85e7143217342b582f51a6d0f4e1e989ac864326b412a894f06420f4e488812f0e4e0c7c629432184aa253c1ed8a15135a120c50986ad1e6a27d450c832107a6280c2bb8e2b177a2842241c2550906134422e448387b628544a780cb13ea15b407a88c903ae13440ed83d10092280c1758577028e2edc0e681690905232e57a8a17003a0f6422e83d111962c145014b1b8ad62eda582c3db142a15dc580ca191192284c0eb880713e92bee12a894e95eb0f647e24af39f961a9c1984aef9dd614e40f2409b8136322462f4aeb91fe074442e4ad197d233a2278c4f115a20ec4681820119512b466098201180113c666783b11809049609284f089cf04942734693824a1a4a55bc125187d10d60928434884f04942134401824a1002555c125190910ce0928432953704945dd4a99824a3dea549c125210529f6092909e939b04944e64a79824a3062034c12500d129c60928fc0929304944a44305824a0c12064c1250191292e0928be09487049475f4a0f824a2f9242cc12510b1274e09289d2939704946d0484b824a212a4e4c1251ebd0bbe09282ee938b049469d434b824a0d2a4dfc12517b126e60928bec930704946304981824a37da4aec125187924a60928cbe8b1f04942c74349824a0d2247cc1251c1123be0928a9891db04945074887824a221a116c1250459238e09290e0919704944654559824a156246fc12520f12366092906a917304946a248af824a42ca44ec125214d214609290669043049483f4805824a24a2400c12510411fde0928db08fe3049469c47bb824a37ba3d3c12516351e9609287f681cf0494073440d824a1032023c125008d1e5e09289ca8ec304944024759824a20022cfc1250b3d1bb60928af489cb049427246d9824a2bba36ac125156d1b160928a7c8d87049453845b5824a16d234ac12514951a3e09289c882170494085468d824a1e9a340c1250d2919de092868c826b049409a44cd824a1332264c1250991073609281cc8c9b09147e7464986ee0122322c12503163c3c0c880468c0f04940f48bb0830b12840e98ec91bfa06122e9c1251f6a29c2044c125011208a22d7c10d1d09156e0f9825c878f40cc3ca40d9824a3e2c06c842687870494340427b80de2312081c125020504265889004820b04940df82450dd903368718607019a091c12e40cd824a438c3038105053609ec2e985bf0c3a16bc08481b3036a098c066812e821304948718607020a0a6c13d85d30b7e156c30e85af07860f1c0d1864502120a6c7c58c7a8c0f049430e829b0d2a227431c86068c8b0adc15a8c291861181e092829b020a09ec1a1889d1ca619122e9c1250b422e2a2d7c1250422091c44e411f8bb21784281411982ee046446c811f1171046608c811b1371149e09290aa8667107420f8c5e86630494793429384963ad2143c2870526313a197c9f5143215a450a430f892631aa12fc125008231d20b7c25f0f8a2cb41978f210d0a0c3c0b788f906460dd425e87ae84bf2cb43e2832f0d0a0c3c0df81bd03660c2c345825f09da152c7eb8ea104963b0a12fc375165a1f141978f210d0a0c3c0d9801f01e6098c3eb824b13020f7c25e825e865f084410c852686133e1c11c425f9f521f14596830909b6366c6c28ebb04bd070638b8b7b1cc106e670f8eee824b04941ba837715d606e47c78f8316be080c54d41b98d1e04941ba81b903820cc419982f305d640d44df82a121e60cbc1ec86c4865f0cbc7638b008b5b300c7798890824b049459185ad15262baa2d6c40f0f2e04962d681250a9a174c4ae45ad824a3e0c57d4125960a049401a83311eaa0bcc14286050c362cbc20e8e190b5a16bc7ca45d386663b3a057cf79015d17467078af08a4b196432d87ce8a4314b4471445988b233aa286d06d0d8514161de8df480670ec4019408d9f320232019c23309c500be019802f006e2eca271c64d0a1a138a278c4651aaa1fc2239c0f5162108be239822f04662fc2273c2bb1bdd11663ac8cb0885b082479043ed8722290a1c0cbad1d962f4a19cc2d3009109062bc8240852f0ba437f41e58f9a198a0e5d02906a200440098aaa82c308dc05d412d9eea372a081c1031e79048e020810706a213a427688f71ca2125c38b86671eea07ea05bccf5074e33fc67a83a319d202dc1bb8bd0816f33d41d58c13008202dc0e5812c816f33d462d80b706da33ba088d1231b7a09fa05bc3ab18263d9c46f8d050842019427884ed0a0a01041a9812319f205842d78cbd0222) (q (ReplayFast.packedGroup 6 0x1c3400a8ab5208e431433d8683003e071c1d88dc8838f0efc00a8123098613045ce87790a2610140e3838f14e90c4608a870d02460fbc18884691b6a131c862896d0472259c4b5845111490c46234809708da222426c84d706220cec6aa84349113005455a84c7098228f41b783b10ef10c46091846d1b6a025c1888015156a171c33984c7035a06a433684af095a0dbc3bc83b1146e247c4f88a3f063a060a3bccab5002a00d45ce8b53175603fc2028e4b09c111a655a84c7098613145308a63095e11a2386c015156a048c26284c11b220a7c7e3877907de36b40088787077a0f34386880d949e29b41d8840517391e1e236839b1b6a3b423bcc1231b223f1c4bb8011053e16ec3c38e510c0220343bc880d11071eec26384c1147920360918d910b763f1c3c389d91ca11eee00a8ab507620ebc5d24787898613142608f490f0e0ef41e6870d15091e1e26384c3098a36f45304779873643bc45c46ff800e425a29cc09d111111fe544845111e9005600a8b0688d3131c26283d9079a24ac51c809d1105066e257816903ba066a00ac5110dfe048c28b877906ea1d041b6800f00220054234847f0a720f3425783988a73144429c4609939a431437a4539898a13047db8439143511fe26184c5098211fc6528f351f6e10e4542447f8246131c26184c508fe178c37a85b7139a2b0c559860888ff131c26184c5218a11fc30484b488ff431409184af02d22acc23f8a630d061a14721853921da35f417481f488d3048c3a0801500260db428b91211e5e072c23484b1179e3edc834477983421bfe56286ff02461d04009800f06ea0db42608b25161a0f84479841b16322c7c8908f2f1162119c7e682030fee2bb23b6c41b07c11bfe1bb8a948c130f3453045b3870a0de454f4511960e1ea409143419ee60e1455640ff8b6603fc1a044e18a160d321c4c6ff15c50abe04b84d70991048e1c48ab51662048c157842115890abe09182af06ea2cc41bb836d0a221384556860915411446572860915ad138658683e1898a13040a884e10709048e07982af06ea0ddc0918b310a220f8420387ba8a230db415744ab9df22dfa091cb19055e0ddc1ba8b3106da12ac157836d06ea2c94102820315fa048c57644ab955a2a8430484191df22aa2157cb07166210741578b1f16562cc428883ad09561db4395834689570eb425542af855e2c1a376c087010a1e1a2bdc23703c110a60cb8102870f2a445738ad9070a0e8c00142af960a2bc459882af070e3be454a8031213a2c621c3c3871662182c2bd8aa308522b62305c031006e2a422bdc3db1662107426284c10dda427455c872b0ec61154305857b08522bec56e8acf0ab23dc2157cb0515e20e1c1578aa3101a15ee5488b31083a00dc3768aad098a13042bd909d0e562a943b184651ee21154702860b153a0f3c2ac42af966200c447884290e4a427435a838516261de456c82af15b91de640690ac870f2cc420e8a95006210a43bc909d070d2c4e5bc880d15ad2c16598841d06f20dc45868609164910a621484c5098223c40a88fae8ef30ce439e877895e30e2455a48c181d6367a3f9c4c50982293a304c4c5098218246208f728f77131c26287f30e6e23043dd8b829183131426086091ee611548458b7c8fe7131426086bb0ec6426c22a860917350e2659587f31662131c26288c115e22c1c1ba837717062ab402583590e6e1cd435d87630e7e0e245c88afb160a101c20c8ea9173640a45d14b0586ea426c5cd81cb14760ecc5d14afb898a130457290b5211d2bc61b6836f16e123063f988c106da2c1a460cb310fe62c3430484c7098a13047b987370e6a1d8c39f845507121084203841911820ddc07a8ad316da2a5e4768e5e918314ec1bd8b13163e072c58c47f3966200d43f98b31083a230401a8b3115721c9435a8a3b07622eac5c28379070a2aba51dc4c113920f3452249c9898e28da460c8c11662144425d8035098e130c1b78a97157228ec3958bab17221db41d884ab077a27245d14a97883a2cc251dcb31006a1bb24e4c465147523065988035213a2e742e887250d6a23045be836f0fe62e6a460cf73070a229e5cd837915491fce20e86ec8f770d640258aac8f0f2d3c1c68b648ddb131426086ec8dff37447b946ed91822ae235cc6ad114d03f684380fd0d7117462878786870b131c262908486730e8c1c243078d161a0c33d837b1e323544179804884e7095c376421b898e27cc26083cd13f502be29190d31dbd022607a80890672095405781f709d207d400781db0f7636bc07983d11c06376c1a886fe815f0ce40448b8b0126276c1698ddb0ad23fea048cbad17920ec45e9408981223b7c2fb833904aa086c07981db05a603a454b80890a5a02ba044c1db139206f40b390e9011208e2057c0f304360ce412a8091215e03a40ed84e909e608e48288b2f1d52073437f82c1209502460ed80f306720b4c12a827304362dec04983db0472024429680af02ce05a47398ff11efa436c11683d906ea370c8218e5115e22c12048c0f3067208e4169825504e6007c3f980930436076c57d809102ce39cc18384eb0bee178a048c1db01e6086c19c8255003e1fcc11c87a7039a27245a28f0f028e13a475480910dfe0f6476e430784aa06f40b38ff1060e0b347e381a109ae174257dcb7b2086) (ReplayFast.packedGroup 6 0x191433d8f168097001c09185b91ca2000402586c4814f07746d54099800e00fc0538099032236aa053c007003e041c01f8001010220d401590a500b6105c2554099800e00fc04c818b1b55026609185b91ca200040e6804b88622c32001c00501322a44573804b0902029c001404b81e22b9c1e6804b15c20eb44e440f195ce001426384c101e2429420b8003074628f2078c00115ae131426083bd06be2b641d18a4e814f0cf439e8338813300041b88ad6800b00040028ad706e200140008ad701320dbc5724099800a2a443058add080a02640538157159d029e09184c3098a1dac392875507d603fc07c8acd07060ad40534099898a1304202809908ad001600280d180022c941b78b0c8133130c262875f0ec61d543958b0b07d10016002800980020dc45864005952a142c26284c1006200141a687250e561d543b1845702ae001c09184c3098a2c6457e83eb054203e43dc4005800e101420b8429172d0006000800906a60dec0008b25000a2c6400a8f730e6e1d8c04c80d1158a001c26284c115fa3be43078b1f082e1152068c0070072048c56281070791026600a8001083e0e24592401580122c1a000cb2b06f20002001c00715b21a4c57040018246144c0048005000e00045b48a9f0b720e1439a873f00062db43498b65071a2d3c3038f630bd2169c53e40038012001c1c287350e7e1bb40028b690902000c3b683a715a62d945a081230b72144c1a98007007e39447ab846f026a3d8c00f8eeb1e2d000e00381231476106c0798ad30006209c59d81ff16ad00060028001002a026420b83ad14750056000850f000a0d4c003812300620e1435a87250ede0d341d680d103ce00545c48b970266021c5a0873b15ba388409a803f07b2310c35b401581a214b40f383850d6a1c940918513000e16e42818133002a048c2dc81e7000e2e3457080870aba00fc7288f5700062bd423880f10f4d034601883850d6a1c941a68007024603f409981150d26034208ac3850d6a1c940998123070e2cfc41381ff16b103f61c286b50e4a00140038123172e2d0c09981ff15ba2b2c5ad40d195c22d1c41381ff062102660038aa515521a4c55140158d263be41c34003807e041c75d86670171000626384c50a1e0e8c19c80030e620d6439280008013048c28b8d7b000d001600280070246026420184090012034407f87a916da00545a84099800a02643ab873301a203f456983e1153e3dcc1bc8b7081fb02643ab873306ea0ddc1a040d18eae1ccc00281230f523dcc2d98b708133001426184c5210e03fc1f580f90131029e1018ac88133001c0918009007e04c414f87a916a1002600381231ece2b4a002c4c709861314202809907d60fa400280088133131c26287570d761ccc395833706b213740534015853e3ef2003c00702ee03f455a8015006a131c26184c5080a02641f583e90013002426f815506b1026600a817701fa001c2028ab5006a131c26287570d761ccc3958e31066d001e0bb80fd0246060c04c800709b20454068801515ba107c1f08389114d05de09181830132001c26c811501a2005455a84c7077a0dc40bb8add154a2e740a883b111ad05de0c183bd01a2005455a84c7080a05dc57383b1146d05de1b88015156a422484a83b1155d0456232833b149503f600a80d115ae107c0038ab5079a2e141d889c88133026400384c7079a1eec51b409981a20054025c41f082e2b82003c4c30982001c025893b098e299455a83d10a72294a025c177098e13040258a3d07a20f3c4408a570132119426084c5149e131c51e835f1afa266c46e84c1098e28f42628a4f13b20fc44ee4099898a130452784c7147a0d7c46e90c514aa2912025cab5009600541d880d115ce05e45b1404b800e131c260892d00960f4442d404b956a00542608007124e0ec4263892d0fc2131449c817701a200d41a28335013204541af846515ce2e745c28b7301fa0e240258bab06f22aba0bbc17b000e13043dd8177124d05ee0038ab5002a13041d88927035206b40bd8b60835b034462941a981a22ad40bc817f15c105de0688ab515ce05ec5d2400781a206840688015156a130c260800714a60ec4573841f14e9001e0d483cf090205dc00a8ab50246171c33a8673098a13042588007022a293c52b8a5b06be06b45c9901d0a1612ea0d6cab5002a00d426384c50a1e17442b584bb0e4a0d5437f8b78800f12c40d483cf090205dc0688ab5002a00d426384c509820ef423281ad0a1e0ec42e88a8f0e4a08ac35a8355000e0d6456b908916f906b60688015068a048c2e386750ce619b42608ae7170a2dcc1c48a7b0b2a29fa0d4c0d1002a0d1455a84c70986130453281a9147a0ec4441846514be2dcc57341a98982131c0688015156a28f41d28ad9083e297a068c0d10307086c08ac015156a0e941d88b9281a303441e680d103061ec408a4183898e130c2a3896d047225a208ac4c714061c3409190bb01a202d408a85c70ce6131c0d681a90cda243c5069003030503460e387bb098e13040688a3c8623105c5ae40d1877a0efc0e387bb0fe600541a2812309820c447ab846f01a220cc6e485f5026a3c5c01d852a86230ef40e387bb0fe6130c2608437218a10e434181bd08f611fc53a41c786220f3409183ef002a2ad426284c1101a0c441de812307de))) (q (q (ReplayFast.packedGroup 6 0x841b883db035e35640048fa90026169c50f82570036319c1e783d708ba050467b84010d22193c1f68485133e277c4fd8d87151500261ed801b06e206bc1b686ab003e169c6ac8d4b05d6321c091912721da0f3c1b540078b4e0dc403083cf000e002478c8743000a43b41b5836d003e248483a86ab035a0f5c02f85a309920bac6de8f3b22423ab418d8c530d42228c22c8bc1207632ca030c3db0176001c004805f079e3c643a19075000a43b41b58d59124a0baa02fc3db02c2007c042802b0d5602cc1e78f190e8641d400290f521da1424112836b0b06090c17584c906063712004c00706da1aac1ed801f06e20dbc1e783d71e3236fc30f903505d2175c2ef8d990fa21fc400484b5097e328c3fd819506c6404c4ae89290d8a095c08887bf1089002610d83630ff613948868d77229e3bdc348400786da1aac1ed801f00be016c02b806116ea3dd44948d4b0012001c1748f4106ca0dbc89481bf04373cbc6bb81c78c9e29ca0dfc2ab1b82413470a8d9d0da900261ed86ab00be016c02b8f751252352c7a08365103a184c0d68008836f168c26441ad917214120d4caff177d063626487fb11c5060e5f78c5d0756315a086d0731985039e0ef840c8197176c2ea87d71b6d005614e82f5053a00542dd85db0c2615540654015853a16ec2ed861301960bac15a8255015e04bc3528015081e07ac46f82370a0601140738fbf0c721f7c3ac8fde81cf008413b822881971a940f580e7056a097407c80cb0dd2094c31c8fe120b5039e13f810d00420bba00ac29d1056352435282eb053a145c2dd81eb002a06cc0df88ef060a0c043eb825d1af608e200acd4907b20ad415b82b90a2e16ec0f580e7030613243eb825d03d616ec28b8589015e0a748168239002a14bc4d28db50e8d060e28b81eb0d0a19641b68aee82f70dec3ac815482ef31f463f83b317ed055607a837b01ee03a41e88047220a0732099d0cb0091048e00285f70b3d04563e781f8822309141104075815e3cd42dd807509d6178428b81111bfe0a0455e8021022a1f6c113839d035e25b47068ba71145045603a85e1015e0bd2088c1671dda01d428b85e1015e16ec24a8f350fb6407c132825d0486352c0d28e5d04fd01d60578f350b7604443538115024629ac2f480751dda09bc30687db0f2a22347f38649174d01d605785bb022229ac03a82830d4e37b40578f350d1101d6009801b0e8201d46a54131858614d40fd801b0da9048e7718fc70341045608886a7022a3e0477181231ec23a3c14e87db1cba0122091c11502221a9c7718fc7229e16ec0f58eeb03ca02bc2f4829d059e1f6c2ad41158b7607ac08887d10d4e02bc32c81951af629ac2f484c9022a0b1413889290d8a352c0288039005504560ca818f0d4e352c01c8ac106e62adc12b80ad079e28a2088c0af0b7617a414e87db04c9041e00f87d0820b1d040098f2e81ff011c78c40f9847600743eb40ef848e088a057c0af1dda18e40778237010a371c37387f1009103be3528ded015e3ca42e285dd0baa04447768639003e176c0778d911b5a3e2c7548db70fba00ec3f185bf12f503be05785d502ce18e400f85db1e6a2d1407787f10fc61f441ef40ef815e059c5a286a50bba17547718eed0c72007c2ed87db01f244b437c87ea815f03bc3ed80af009103e6308868f04c2283a057c10501de1a942ee80f901fe3edc3ed8ded1cba44847df80af06ee2094446894e820b03bc07a80fc81ff03e42ed801f020a03fc2ee842320b625b43528ded1e6a3aa44718a811145041607f8fc70d4a37b400f85db0bba1a0c34585f50fd63bac2fb818d03263e2c36c81c5020a0cec2b140ff81de1f6a07cc0f915b603bc07e40f981de03e407ec7db009103e607c80ef0fb603ac6e3808118c903e60778237010a371c02440f185d607cc4bc40ef8c261a946f6801f0bb6177479a80ef20c203c434286590f9a03e420782eb03e603f401e80ff1072002207fc1a11b1e3f1c16840fd8c36184c00f86a5108a23ac64f8691206e1efc20182330e22303a07cc0f10c3619642ee825d01f2098c00281a108463ba207cc5dd03b602c40db8ee881e31a946f680ef20c2186c309801f0baa176c2ee87f10fc61f5c3e8825d04c6103c175803d03b603a4477837b1d221d6476640ef8c261a946f6801f0baa176c2ee82eb1ad6051c5468dbd0fae1714264889905a1000600086f081a3000435f40a780021bba04cc0010de5012e09a8330802b237c4e140078d4a17741748660800b0f6c2ee801510aa0f6c2ed801f0baa1f4400380150fe2424400287fd017500162ed85d5000e184c00a85dd07b6007c3e886ab0cee18a438880050a6e3192002c0050ced00562ed801f0baa1f4400387f10d561774309862904ae0bac546840f0c6e260484883d712620db4004c0a91db9001e72186ab0bb60f6c00f85d50fa213243f580070012158c11b8085169a3c8c6a5400987b63a946cf8d4a800f1aac00f87d1099217cc0038aa70fb60f6c0778048800f0f6c11b8b4d010a371c6a5400584ba162c17540038a2616d4281400181a20024000800302a22a52001c001002a107c01b84c509823ebc27040018002000c0028ad306da2b5a002c5110007001c0028003007e0264053804b000e048c2dc8e51003e041c01f802b1f16029c77c8dab09b6) (ReplayFast.packedGroup 6 0x16f42194227848e089c31a84c887d312747f543e18d3a40521eec0b30e3a064421343c9864a074c250856b163619c489a43ad82ce09bc3db43418682243208cc90d025e04621d1c69f09490d060978340873b17d48a186ab0fde0f742ed87d109910e3607a8b34870f44244ff413f87ae0dd41bb813f177e01246c6825715fd04fe07f83750c4a145c1a88011027e351c08283d9003e189c3f583cd07ae0e1c27d81b3161208543e94387870e0dd431287a9223e04fc1e686ad1a8e4114875851706a2004400984d905461b543c38e9b161e12f21c3c375027e189c2f890450c4a1ea487d80af070e243209fc13f1dba0e74335838c873b0dd476e837703520954324413f86ea0ddc1b6813f1db90e361ba90eb06ee18943d4911f06da3b742fa9069038a3dfc82381a1148e279a1c4c0f91a5d0e1e86f8119823231421c2c021010a2c82084c569090503ae07581088707107c628437383aa23421afce3b127a3bda15dc2bb03990be629082f8831b0efc0c6435b992631fc2108d668007168400142218be6150436e402d84422f240168c0886b303d472e435589d213d42f98c688697160c2bf858120023f4a1a0c11918a50cf62f387a90a2e15ca0dcc1a503723c5a19cc5d307fd0cde6ef810a83cb17840f2433589ea13b40fc8e2e865736d42b089b886230ab418843298ae6179a188cd190c4a343a176c5b521f50a266298cc1051232ea160c5251d550aa604c8709047d0a9e04e809f11fd0a4e2cb879b01bd07ee09781e78e4e314209fd0f906f50176004837a809f017483d82c1027e051c19581e703f6013c19483111b7214543878415055222ec4e0844b136907ee02e907c83cf013c194805d1b7214b40fd82c705823d1c153852d00ba07ec0a3831105da0d6c7e8404f80ba41ec02e82930a260cac02e81e70c2e013a0f3c33503ce04fc195832900ba24847db43358a26079c29682c709921f3400181bd05820cac86b83291b720a8c3e28cc0865736e41bc8048865336e47d3804900ba293408081c5036a079c11c892114850abe1e682ae86230a1402e8eb504960c1c29681fb058236e46bf43078a5a079c1a483f88333380c0ee90c71c0a0662045c4d51eee0e647b4808b03990c160978c52845f08bc62e430381d61e5a180c47712460f92087c10f1d390bbe34888f713cd0b7e5bd8690837f06fc79b82df0f3a312c69342cfa1320bd2166c6950eb20dea162d02312ad09de31e843684e715444d0427186560ca44e74261910e07ea112c0c101c639fc76d421584ca085413142238c2222e40014221806a00c45d6417d82fa243210fc2e51415050e16981430436007c10f82210b3e17dc291422185a6050c057821b043e1884291421f97d643aa10dc21b01270b4c0498ce48437024c13241f7815e19920a1c1431e6a0b4c25886890f29050e76f8143003e1e5416980931dd6097413286a70cca01d42f082cb03e607920a1cedf0f2a0b4c0498f35028612c434441c78cb2196c2644143803e076c8a386651dd63f240a182cf059a3f1c0d0821f1e7d050e00f81431f2506fe7b28996835b0d7c06b858d0695058685d89a51d790506108826480c32d040c64007a18a16e46b540058d5601842d38005205e00142d380071ece103c1bd4005828208dc2d38dbf1c8601842fb85a30d5605ac2f9825703ee189400280ff02c21f145ee416183ee2aac2918cc10e4625bc66783ad15a105062d386ab00c2001c0a08049025640ba0a0c3db21f904ae1bd80d98a2e24c2030c06101fe03641ed90fd1a9503fe02083751a7d036603085a701b2010469f40d980c2352c2d39129079e08dc2d1806120ea17cc721866b00721aac1ed801f1a3a1f4c41d8e051556248c72e88f880c3169c030840f0d56036415081032206062c09381970e3a13dc8518dc11e820f3c47c8479038e1a442458edc81b3169c207800701b2177c49840d980c208dc2d38257081e0ba41558b3301b213a427588e7143e428c82683cf07ae37d4561809b038d03666bd85a7081e001c1bd40618b4e0f6c0d78b75081e001c355837b00822d342d1825d164220843a0904c80b30164558405f8bee250a004c00707b60dc41b783d701b2002405d85a91ab2095c17a82f300be206c14e89ba80bf40dc58e8e61203d002600480d907ae001c1798d5900be371480f405f8012001c06c82f505e60f5c00f827112420d9480f40098b5200241ed8b7506da0f3c1b783710a0a021c70181ad09e603941b5842f16122a6c1838928801316a42d183db035e0db406c800907ae0f3c1b78371000e097403082f31b7a180407f871105e6051c08882491252017a07fc6c31bba0ffa030c3db16ea311c1b584f30a661d64030819501fe07141298ca30b85048e6af903881ff24a474a80fe80c3453c03082f303120bd47a187bf053a3eaa088c7bf0fa903fe3df818880c30044425806081b30db41b88d4a80bf02a46e4400986da0dc46a583d7079e0db4003810300120a84211805e80c302a46c6405f8542064401f83db00bd00260c8803f07b60024211805f8172095c06c40098322065c00f8645010e1b1400484fd01522c5a004c4310815001e1ed8007007e0f3c0048f751f523c643a1812b20e900261e78007007e06440c580ff008e1d0c83a82a100120714213400987b609cc24b4007800e)) (q (ReplayFast.packedGroup 6 0x17f460b41af9e6a3fb20a4c1af16ea052424b40d78b4e035a05ec819017908b62d3801d0156144c86d8e79078d088e2d3801d0156144c164879481af196432d8695182d034e055838c803b169c00e40839136046c08e890680d322d47d6401d803a01a42a28685045a034a034c01d04c602ac04180d7015e345408c837500d1035e055801d04c603d40418bc501ae088c12287a918a205442b88cc0848b007413180d70106088c05580690e463302034c6110c2e02ac07983d100d22e9a111c0ab07b2007c30886171e6622e41ba8117026703cc5d34117918a033e4fa844f13f5020e00e80cf0a46175c04140d38612034a06bc01f003a098c0698e23026a035c2dd86070611035e18583d10835034e0558132819f007430880ab0a8a3e8c2dd80838c0e0c2412e401d86ea08ec00e85450a2602ac067824b026a1fec08b822301ae091430882b915aa012430b835f071a020c1458013007e02cc74684bd07be034c26d424b81f2092c71e4083819e0914055861105722b5402482370a2608ec00e854506be088c1c68135022e1fec06b828b18ce0bc425e80211b52020c0408e8d054623941ef80d381a630ac7e18cda81a71a84069872c81af035c2e04245819e0de40558049048a16ec3038238848b02ac02486110596092c3b08238844708ec00e86110c2e02ac28982231172092c69140cf8476007428980cf1c4604d412680f90496091c1e285b91c7e059c097852306f20ee2067c3790156185c02480cf04961d8483d85b500360a0c1838239158e0a8a069c37509b235da067c5130c2208ec00e85450c2e02ac1f581c501a6033c122824d026a16d41a487fb076a10ec6a782fe876b02ac0248239047600748308375076a40fc2138c58876b02ac5e283b5084f3c3c08143eb815601242898611047600742a2835f071a0f141a48523048e0fac11c43b598a220941da43eb8156211c2dc804906ea33043e289ad015a20947108c32878b08ec00e85d71e66181c41443b9815631445e2815111920dd441243b582a2232214fc5431f0103b614f80ec86bf175407c86768157186c289835f07ae29041af83d70c36144c535801f0d5220ac1798a7d201e02aa1afc36f0c361f9a031cf630c11000e03185131d561bd4001854e868722742f1432781860c062bb8dfb1d6105f660f817c85ff3d5c151425b9dd61a32106c01f0fda04d20a7c5b11dad045e7118e4281f7042425f8c48817f19a43cc8d7480d7344c3328c712121019e2d3853b142a019c43883210af2232440883d9142627d40eb8fad1f6211745ca848109320c0448840678b4e0d7c4fa80db0b4e14ec50983df06860dbc3238a150d46036c409880f0a760994131822b00c608ec6be891106fa127c7d8809d1d4e1ddc3388575029e1dc43b987750ace019c03587190dca1d1436783b504b60d340d580bf0e4a1cbc6d38f4b0f021acc38f820d022e03ec17f832686bf27d450a853b079a280c2bb80c306be3cd4488809d03a20384364874b0772391c1be8a11186a2c9a1afc0c3142a15dc4fa8a19065e1a6c2318da51c7228443cc8911177a1d4433c90108687284c50a832f09321dda19cc3130c722cb2001c5a500050cde057806321fd083e097820f18a105060a08bae86031fbc057865c85e302cc0568c668573003c00c81f10fc9038e07186cf013109e627c827904510a5672f804882db3cbc789410b839a042c0b6415382a62f6a147c57906410a2e2a28348837f0f6c0df82dc84171b3c06f41c9895220fa0c8c8ad0dee25fc2278970828b17d47cd40dd80de0372088c2950515042624d835f148d040619b833881ab074404e81088157436c0e440619ffe26ca023c0f3032e011c030914905ea0bcc21a901e80c3011c055801f032e064401f80b900c2136c17a82f30cf629dc38e89c680c30184055819103160c0c00f803f07be03541bd8bc30c8a109a06ac36d01aa00fc055801f1e2e011c80f40d5815600fc05c803d0f520f7c02380610322062c181801f032e19ec341868b0b0e04041788343024e3c3c06a83eb1a82051418086028203062c0c885870d0602ac01f80b9007a1ea41ef8061003e1f2415c81cd01ab06440c58303003e065c01f883501aa0f04093847d051d011e0c8818b060601840cb8f45000a011c1ef80ab007e0dec3d480b91b821e2c1ee8414808f02ac00f818b032200fc322804714ee1ee42138ee102020f14891836b211a3d0c17540618222187430a81971e8a0dd4055801f007e0dbc2a585451e2e3b7403080a8822302ac0c8818b003e00fc17a8eb9024e07341058f588157064436281111b7202ac04280ad0b4e116443f83de822302ac088800508a9044605681910d8a02140c583030896115c004893109d223dc0884459975e097222bc0ab08ab02b4132444b815a21fa21ac01f03221c5c0a386c50c890a3e14784868867160c590423384661bf21c5c45b071510c62e282aa885f09243d387a484a3161c12841318cf604c220fc1bd09cd0ffe33c83fe852b0a543ae41c39172070a1fbc5f907ed0e1600883848437169c10d41cf839e231220dc5a10b7d10562948264881b03d4445440b850a22aa164d0d90591102671b84c8857b3da415e440384de18ea128c2510b1d100624986e287ff1a1454c43f98a262a4a1f8ca7116890fb60f4885887d7) (ReplayFast.packedGroup 6 0x2c41ec8917145a14f41e88a0713f615dc23185690952288c2c9878f0f2238043bf875313d220f449b8abe81f70f6451740c787b20f6c51540b18162013c1ec83db01e62a3c82980fa816304a4093804f07b20f6c7ec818b07920c9476480c70ee627ac38180b113fa2ca411a842d1449062e1ec8fd907b6246448688070aee0f444874129809e062c094889f089e24d20c5c3db146504a646a8127089e0f444fa88170aee2832093c959009e252c47f81d307b60644403857707a22532063c7f51d921dcc37284a119c608c417e40b187b615ba044c3db142a13bc190404f81623394058804f01e6097411d832103b63cc45a281691d1a001c62c404f809e02c40ed8007008e0a8412e823b064202243328e4519062e1a044c129003e049c06383d9137e02241748147203d0226094801f024e031c05880f504ba08ec19082a1009e076c00382f30112252c5da888507fe091c1e14089808e02c407a825d04760c841ec8b392201013e14580f5008e02c414d8007009e2a04286888505420f6404487d5108a0dec1b182e909a502261ec80f507b6327c4bc8dc10315013e14583db0162011c12e823b0642001c150829b0112076c54085590a1a362c0cf83f1009e2ebc1cb846517690a2e079800715020f44745424d88be2d544fa41e381ea2efa058c0b104720f446da80b1000e0f64540811682c3388c76940c986123df4540400783c6001c0b0836d06ea03d41268fcd20d206d414580c907a203cc1ec80f505722ce445042b9967225544a6897503ae455a064c2550192327a145c0f507b6327c0648255048622140c8424d87b21172003c00706ea43fc0f1c1e30499062e1ed88ca82c30db41ba80f5019e058414590c5031603cc01383ab076632dc0e5869083170db40b0828b20d206d41ba80070f8618941ec83db083e08ec12a818b151e113c190428b83c605860b0824d87b2407a0b0c0cf000e0dd41ec83db0c4a37048268a6f0ad205846ae40cf918a0f64067424b889e27d210dc95f07b6086a0f1c37501ea3f341798b350351058e2278a1482c330ec167415383c61f52003c3d902a609541b68375000e1f9c1ec80f5007b06a480f400781e6054c11c87410022003c003803d06ea0f6407a86a502c229e45df41618d4a095400a88df045218e485d902082a7054c07b80e901e61ea40038fb7039a05a40b180af06da0f648908e3282a7001c1b683d107b2054c12585dd0d4a0ce418986631a52058425b424b87b203cc1ba80f50faa407c7e68b3882a7054c3d4824b11fe314c08d894e8497054c07987a901ea314c0a8838082a70f641e883db118a233c45088d1112230bc463400787b2092c25f824d01e61ea41ba80f5000e054c688877b089e299a0a9c8bd02a6062a003c24d0496145c1b6837507b2042425f8007165a336a003c3d9000e0a0638b82e9203d001e12e80f307b203d417986130bae03e43f88281000e190c7638cda85032ce4422424d8496145c1e8837507b203d41ed82550502093430c8741021212fc293800f05d207d4348428184960dd41ec80f504f3042425f89e684ef17d4003424d84aa145c1e883d907b61ac41a1424b81e61ea41ec901901e61ea40d042459a0e0074820422da08a17dc0018f468447025c23683991aaa0cec0e680190042102210fc8e1164635c210dc62b0bd9084613c8c250501078e8348844837f0ccc62a842119d906be10f89aa831717b4462417f99e634041d58c1081db0ec43d540d784222e3a069c03b19423732054d04f19a1018e2b088288063240c44882d71211007600e83d9203e02ac289801d0b4e39e40d283d107b203cc0698375003e0dbc0318dc9006208e43ca8db5026500c63ea888d043606fa001c0a90316000c06b837506f202ac0bf83ef01da00c20bfc17f003a169c1224031815202ac289801d0b4e39e40bf81a50856035c1f782dd006102a60c58513003a035c1ba8a8101523d5c7b180b51b9102a60c5837501ae2a040558513003a169c73c817f034a02a41b78d91087206f421b8683061a27d46158cd2831705fc05480d7003e0dbc28980f3007e36ec4048dab04ed05fe054800301ae0dd41bc801d0156040c46d809102ae05265798c0481db02440ab8c1e8153035c1ba801d0b4e0dbc2898e79015602a480f814906ea00742d3836f0a2639e4055842b01da330c64c8ccf198a133c60240ed8a26007400f836f01d9052628980ab003a169c73c836f06ea035c054801f032e407c215803101db086c031403186ea0de400e85a706de144c73c80ab178a330c64c8ccf198a332c0188dd9082e37443d040a99e6a0f641e681af01da3d8c0bf81970316402c0a480ad161202a446d417f9e6a1ec437a88db072e2a02001c01f06f2007405580490006169c1258263047602ac1bc804904560074289871b01ae0dd400f8e7902fe08dc01f8385101208b46638bc51986333c0f18cac82ff092c2d3826301560de4024801d21b6144c38d80d7003e08e41088fc704463304602894507f2332c0bf8890849702ac1bc804906ea169c06980f307a20c244628db51501035e06b83750156330c1c1806681af0de4289801d0b4e39e405588430652035c775824b05463cb2125c0ab003a144c19483750b4e39e42dd8f03119235dc2e28b151c9e1e5206bc0ab003a144c06b8328848b)))) (q (q (ReplayFast.packedGroup 6 0x15546da808f135101fe1b7803d000209541ec871700fe35fc25c85f705f101fe00082f507a200f4027825501e60f6c21180fb0471013e003804f192203cc00a83d92031013e1ed8a15064215e400a83d91601005e3e28c52802b000403f82f5007a095403f804f0c261a9401e800701ea007c00a88b9002e020c33186391efa1552041c6590599005602780af000204bc03f801507b2020c393808918a612dc85d8c2a8107013c05780010d4a001c331863901e61ebc615834080ff000403f8edf007a1f6c041408f800e04ca041c00103f501fe027803d0fb6000400e912d0bee148c0fd404f809e050c1ec8c6f009e000476f404f87a200f4000804f0cca3db404b82cf0fb607ea027c04f00fe092c462407f800e03cc540404f80020f64041807f07b2000404182f50abe3ee402783048113001c0798bf8810700f400087db066e0bd203fc12f18a2013e04188e8807b00f403f83d912aa284c044808f01d200040ed804e811f0f6c1ec8a2b13f615b40798093000226c4467811d000e31445fc8c7f17fe0ebc64783d10962025c6aa82ce8113000409783d900fe26c44678a13023a3924629407f80fe231403f88a1007a00041ec8089025e076c074804f910a013c5ca408980fe022445083db11a215b401e8001000e0f644648727172a02bc1ad408991420f6c468856d007a001c63f80f317fe2fe405083af1122323c306822e80ff075c78380c500fe120422789f50ada022203fc0b1014600f4352800100fe120409787270cc60ce4629407f83ae031471287750f1a1a8c04780a3007a1a94783844f00fe321c29d828f0b3503161ed8162816300f40fb80a387b22e52047c00101ea2b7a03fc3db015e285419089110af2205c4fa404f815e1a944c280ef099a09642118f8b004a10241138ed2807b0f6408b8ce5009e007c000894101e600f4003807f15020004175836f0e2e0f441ec83db0ab236d4420827516de086c66f407f811e03cc003807f186d023e07980070a762a0403fc3d11b6a0004175825d01d2001c07a83d106f601fc0aa808f1cc64234031407f87b60974000852f01e1013e02780f3000e25b42868a80809f03dc074800105d625244424045889e235201ec2f50003013c03f803d0002177400a9056807b03cc03f8001009e1774179807f007a03d4003804507b2013c00f8001002a17642ee80e901ee097411d83210d6e37140a38dbd03e2042a03fc0f500fe0122046c9f5118a046c486407f809e000c034c00701ea095478f403d80d2000402782a10bba0f6407a801d04aa00f2034c04f05423392027c08d01e601fc0008069004a013c1ec80f507b631bc17980a301623f9c4b688151a8629a2058c0071501028e1ec836f1d2d023603480f30002095411c8665009e001c1ec80f518de12dc1798e4f0146023414d8ca11b5208a427981f91b8a1032051c3d906de0a0203fc0f3000201a4332804f07b20f446378db508da0bcc11c8001049e0f6c07480f7057625e2034c0f500920954079807f0002001c07a86650472120478f820907a236d402783d91fb2001c07a83db0a76028c8068ffd174211d40ab80688147001c1ec83db174e29741c380a280ff1e4c0004035800e03cc5f9400181620954000402f9fd228d2000c035009e031c00086a307b23f6424d83570eea1e3403f802f08a6265c2bc880713fd01fe51a83a3133100be45983a311a5000603f804f07b23f640638035000e03d406d85790212000440389e1121a00bc46240018af20b4c1ec8fd90d46276c48e89ef0bee05741e88a0d0936031400083568213036c03f82d3018e00d4058822b009e0f6407a810913b617dc41e826f067e384c29084b713cd04261ec8fd9093615e440382f70d460d5c7d68771040238043b282411cea08f40d582090f463c8475789f881b701fc169804f07b23f640638035000e03d4480899911660b6c4c3802f1312374c4c88441064100be76487730efe1b94250831d0fea0614317815d05f618c47208565012a061c017826a80ff00d406383d1009e0f647ec807f133226341ae898a80ff00d406381090d46013c1ec8fd906ae1dd43c687710e9638041e880b10456001c07a80db0af237a45db80f301da01fc46240ed8af2201c7a68a0d06fa049c73a407f8a76243450089f30e9e24bc73a8ed913a207b403f82e91a12268c22780ec8213013c1ec8108818f031c09483d1009e0f6401a814f1716069418c414f800e0f6c4fe814f06fa04ca063c3d1006a0f6c0638fdb009e0f647ec82e909360d5c3b889d7132a3b9c504414f9466265448c874f141104a606380b1000e03d4849837b07b21514524831881f707a40b089d2818f00d41ed80c708a628c2063c3db11a1028e47e870514b100d61e883d9018e28bc34d88cf009e245c07d80b10456001c07a80db01e609540948e83029e281c4c980c50aee166478687990f1e07b40ff82011c020a5c5f38bb906023b6409b80350aae0e9467e80a282530f645038993018a03cc34d800701ea04a40ad8bdf1a4a309c786820306020e944fd415b87b2053e2b489fa82530f645038993018a15dc34d8823119e207c02789171fb2001c174824513aa2afc1f38139187207bc383870b1c02154c0d885690e2a1d443c7815b02be0ac4159814f0b35049e101847481f7031c02780fb0d36) (q (ReplayFast.packedGroup 6 0x77e00f8f0e83b7000412f41d7800210520e5c01f1a15070e00f89cc8363000472b41a5803e306a0d1c01f1389068600f883483330004476418b803e100a0c4c01f1885061e000884e830b0004400417b803e26f20b8c01f108105b600f882c82cb00043da4163803e1ffa0b0c00107c9056e00f87fa82af007c3f74155803e1faa0a7c01f0fd1050e0008ff8826700047ba412d803e3c5a094c01f0b11049e00f87cc823b00040ef411580022192015c01f0055044600088608217000443141098002217207fc00110d503f6000886e81f7000443840f7800221e207ac00110d103ce000885681e3000442640ef800221ca076c00110ed03a6000887a81b700041ef40d9800221b2067c00110bd0336000887c8193000443a40a9977e000c0548bd48127024c35c40c798420ecc7dd40c589160e4473440bb8fe2071c23384bc81730004132405f8d5601246df8e4304ae017a051c6a7079e1732004c5a707ae1a9c051800901723d9c74440b980ba00e400483db025902c608a81f50cb2410a004c0a3031e065418180050b4e02c4004812a81631a9c6f68f351cda0094319800920e1028e05180b100c203f2058c3db1eea2b5405880090cca03640518d4a8163007c14f40a387ae199405883db01463ea47c086370d4e2e0414e82850b4e02ec11b8257045603ac7ba800504b63794247826d1a7a07d482440b1800a0bd2051c66507b640b40518047229e01d479a80051f0218dc35385b51dd60bcc1688d5920e1028e3328f810c72096c28483db00ea001400f825d01430bd41798e2d023d024e0018d46811f38d4156407b99be0ddc5e3837519ba023c603800101261c04050859104c608ec03d8203195e090c64d409381260ddc1ba836d19aa023c6038cdd178e1ce435e8f5d219a10ac66c81cb19ae06ec1d5838a81430ddc1ba8cdd011e301c1b68cd50126147428387010f0614fc81b86051ade1d0400782c103f208ec121807b195d024e0478c0719b60ecc0498ea906ee2f1c66d80a3011f0dd4020800106da02c466d8d7b0e82024c6708e270cca0e9c20c864b1506335c07f83e5011e453c05090691ab902c67b38ce1000233741bb8bc71af613a42148c530622080c7b58c9b04e632ea049c51701263382051c1a11d3e314c0a8889481430f340cc4093883227d2047c04710110226121826280db000454b406181120f6c5888b4900c20f3c1bb806d174e307c6da839911da3a042328825129d01b61eb8dc90b520de41eb8b031db9018603085a700d902261eb80891b920224030837900da0ddc1b883cf0fb60f5c1ed8b1104ae28a480f81a3011e0e6c7c6844d0d0e0442047c01f174e0e84416892881130de41bb83d70d562c0c12b8dbf000a17cc75b84f11db901b62d185a91dbe148c72186e880c30224030806d07ae2552036c08900da01844b988a08113018412e83db011e2c4472e8089034a01b43ca83cf00c20f5c049843306ee02e46da9062812700e4446408f8f5a01b61eb806c811301844ce83d715b601a4696407f9d020622030c06107b63e9c12b8adb16220a8c75b8f4f047213cc137822880d301542a686ab14f101861ed801f1cba2c4412b806111da00ec0b28f0f054a015c03487ad0a9a1892034c01f079e43541fb8c43050629442a48eac80c30ddc15682a30b76000c1ed8e5d0fb60f5c00f80610d562c0c002857d2252390c0b6823903420dc44018e671585018603081a50f59018615682a30b760f6c5888e5d07ae1e5414181671e22018434183cf1e560e6c11b906280c30f5c1b8901f06c210f2027c23904b900f604e8efc806b1aa40f28664803b0cb4154401585120a1c628828d1971001e131800181ee03a403f801502d2073401e8001006a0bac12a841f05ea013c30c801d01e6001c07a8c9f004e033c54083b10766339c235817a806b013c00e80690079005601e80f5000e013c00e837b2126078c000807f01ee03cc00a83d9006a018425a8e450e46336a030c035002a0f642464035807a000417a804f0c26186403f8061090200d46aa81c302e1018601e825501e6005400383d901ea0f6c0308a2f146623544cc8fdb03ae15e41ab8fad0ee20f44700874b01d9018603f804f0b8e00f412a80f701e6005400083d907b6022451288d1145618b47ed81d706ae1dcc3bf865300c212d472240898ad21a6c047809313260224511409383ae020a047c69b119a22cc044c62d0af238a4328408397ea13fa03fc04f003a00f407980150002001c07a807f037a02243e28be301062efc17a82eb0c260b42044c089009e00743a64089800e013c00e80f5010600f203fc04f003a00f400380f500fe020e849837a80ff03dc07481cd007a1554027801d01e60054000800701ea2efc81b82eb056e1f1485d854715020c8a027c07f007a424c07a8007009e0dea03fc0f5000201fc17a803d05d617dc027825501ee03a40798015000e0f6c04481cd05a22f8c04190368113000401e80f304aa01fc175804f01ea001c17a904d002a0f6c0de82b7206e0c34041c0c90e4501fe07a803d04aa013c0038f1e809f00f4000804f01ee03a4266825501e6005400380f507a20dbc03f81eb034615546da80cd01063b7c29190af0a9615141088b5508ea085c0ab857081070f640478edc80ff000403f82eb0a460f4401e80011afe) (ReplayFast.packedGroup 6 0x27fc2fa80311a8e3d1c1bc81e88063045c4fa88c5079a27cc22889ff13a204e406c81d51bb606e420783d713fa382c78e80310d9a0d4c29d86df06f601344178f6704ee1ea408d819b121902c609f8d4a806303644fe897d006227fc02f8932806303640dc906f13f9005e02f803109f606cc1e6812f0e4e041c05180171922317c1ba85cf009a044a00bc01721ea43b41e980bd0a2e3ecc058830c817b05dc20b8bfd191d00c60978727020e1ab408a80cb017a41140fd86270c4a0d5488f80f5006217c400e809d21f612f400b80dd02663e847ea8163161d03765fb8bf9080a11945fd40bd819604540978727020e1ab405180dd097a005c321812721da184c3f88129017a04143a085171d7a00440c640bd97f2103c7ea837b07ae006405e4129a1da04cc7b380eb1fa9049e62f85cf022723542228a2081bb032c00e8d6481970f342a2854b0a9a12040978727020e028c08984ad02b6032c0fd80ab0d02317c0b785cf019a247406e88d48197078c7f282e101e2224446380cb11a104560978727020e0f3408a854d0a96151408985f50d5a12b40ad84c902de314a08ac12f0d5a2c0c026801d21ea12f435685f5003a005c6ee83cd05d61c5c6de839f10920f5c5fc8c0d126e0782089c05f0979041e4628107088a27da083c3d7020e1c5c86f82eb03f5041e1e689fd13e6036448681d106a606e478e40cb813a029a051c8b7020e032c4d9811512fa26d40518115019626cc08388b701863c0436887990aee1a6c2cc85691351041e4d58107079a26a405181b11362127406589b30ad2020c2e381150eee14ec45b8449135e18944ec82ea820f26d40838897116d041e1e689aa8197032c1e789aa819726a408a88b703aa0f5c4d880cb136e0f843ba86cf01863bfa065c05f07ae1132057c0c3061d029e06181a68147017c4db406b975e001a02fc06b003b000c053805f003a032c2ed86a5015e18e40ab87d91aee0db46bd8741003e004405140af803a044a051c0b908223ba202fc5db00be07ac3a085d5079e0f5c0088009003a02bc35286631dd618e431b8ba902ea05fc6158cda80bf17542ed8107041a002402f801d015e1a941eb86631dd618e431b848f02ae028c62387af18562daa02fc01d205a0ddc05785dd0006017c09787f1003a032c0ab87d91aed017e2ee801d0baa176c7758c68803b17542ed86a50cb200740938107041a1ba426487f10be6017c72c8bdc80bf017c81b41278baa176c093813d0d4a17742ed865902521fc4024816b099217cc09a86e9003a02bc06d84ad09b2098481b413d825219642ed86a50992055409a86e9003a02bc1e684b7071e14c481b41298bb6196435284c902aa17d437480af06e204a406d84b70b0a0d647974129895a21fc00381ef07960cec44940ef81de032200ec5d50bb60074084c107024d007632c86a5099217d42ee801d019626bc22288b6814f1774057812e803b196435284c90bea1fc437480cb0bb61774057801d02d6244c0fd8031062a1114461401d8bb6196435284c902aa17d43f886e9019617542ee80af062616bc1048561043a42e400e831f006207ea00ec8ff127e345c08481ed128e25444a980c1027a057c053801d0ece3c6a065c0cb0d4a04a43f886e90bba02bc16a81fa8253032c3529055015e24442ea85db01f2041c50a898f025203ec50181f703e2284a0fbc0fb016a27d45088ed5007905ae37484c902d608640aa41f1917e1f1a065c6390bba02bc09780ca807b074401e41eb8a9a07e2062c0c5091907a60558bc482631a2c09841d384562ce20c6c18d11b106963de81a4839713e40fb41b984f603620dbc601037106862d481b6832b15a4468418583a6074408540ef87c603ba0a1c143040105f61fe8e51055503d608a80f105ae03d2096c5f5025905d61e781070b9a3134247412781f2001a089c6a50cc5043e1298006816316dc3209024814340340be4089918a01bc067405b896a379404484b6803f40b40f5401b80361774221401b801202e400f80a1053a17642f082a106c202cc056823701622af4089801b021e016c1b38369125238140939025205a158a087cabd039610fc31a868b1dd6158c49481a11c0902c600f80ad0166002405085dd0bb2178415080b10ffa40b400382f303ae07cc0f88127204a07a41e589d91c0902c605085d9003e0a7432c810f0cb606541288dc5042d007e05081750d5204cc14e85dd0542007c32c879f016200d64e587f6803f02840ba86a90af6002401a866309e60a742ee801f000d05d605081e104223e8414e85dd0bb217840048007043637140a3811d049207cc3628185204a05d410a83ca8437028410bc5dd05e508561c780da8423028414e82108143028410880751f4216ec13f81e1046e3c848908dbc842318e41858f290af5028600480a1000d032e39389e518a5028617580a11f423efc0a3827d221a3d4406540a1815e01d413e4089815e3c22000c0010111007e00f80a0841f00041344035803e00d2089c01f0225080e00090c8828300040a042018002083a080c0010201047e00f811e83ff000414a41b9803e06e20fcc01f0739063600f818c83ef007c19a41ef80020852073c00101cd016600080588197007c0654075800201d20f6c00115d507ae00f8aee83d3007c57a41e5800219320f1c0010b59))) (q (q (ReplayFast.packedGroup 6 0x1473d4097800a2652048c0051411022e00280f680ff001448c407d800a28c203ac005145501c600289ea80d700145124069800a2342031c0051439016e0028a32809f00140308069009e12b419d8547021d013e0448063009e12c430682390036016a027c00500c6013c06d83c100c2071c00e811d057e0732031c0890fb6001404480db077a000c034806310ce158411b806b003a0ddc03887170bfa083c3ca811f03cd01c62788d8c80d7171c0544063800a01aa027c00500e206cc0de832b01b6146c03483c100c6013a038c0050a3606f406d83c1125201fa034c0050cb619643e78069023e01842da81c70eb6399c00e808b00ea3cd406d839300e20a8c00d807c80e301c40c980ca8117196c32c87cf00d2047c03f8091000a1364256801d00d201840e3875b1cf2196c32c87cf023e0e640458011058e03943a08e5906f5024632d86590f9e01a408f83cd00ff001472a80da80d3001432d807f1bda01a406d83bd003a01841988091118204aa048c65b003a0184784851b0cb21f3c2da81c7011208e420886c1058607f2044c005017101fe034801d00b6151c03ec2391a5901a600e8f0900c2071c32d86590f9e136405e82c71731018600283bf1aaa12b406d405d800a0cba02ac00516ee0642003c005000d014657b8caa808f0154023805080ab1464354865f1e6a03ac44c8bd70d52197c31980251ad6223a028cf3501d6327c7b686a91e6a02d47038fa109ca18d43898de5024627d2023c429008e2cf4332402d800a065446a4015800a036a004cba1000b0f5c016805d00aa0ba40148015000a018412b85a315020db400487410472003c1f681f50441002602a85a7005a018450f825700ba103c3558029002a428c826861f001217c4028817d1585018603085a7005a017402a82e9081e00140e9406191423c1c4aa405580ba103c01485a7002a001402a8027804e327c1d58cb680ab01541eb899d0faa00144b640558f5a0154357805d05e6103c12b802d0b4e070438b90311ab202d45de890b206d015602e82f300520054002901f0e2e0db4540402d80ba0bac17a86ab0b4e321c00e8055005a160c176402d80ba0bac17a85f70d5601841eb85a31bba40c46518005002a01a43d788c500ba0bd435582eb0bee01842d3840f0b46377412e837b1ab20f5c01690410456321c00e8591030e327c01382df00de122403e8bca80d3017417582f50bee1aac030867f0b4e321c00e840f002a212475e83d7003a12d487680c505de145c81285bb06a2003c0e5406180ba0bac546825d05ea1aac2d38c87000a08e446f822900221d0402e82f50d56169c1758c87003a103c62380610e4640da030c005002a2a0202ec05d01620054030807f000a2e9c034805d0092095c0308015000a2e9c1ba805d03521eb203fc0050226031c698406986ea0f5c00a866b0c4a00c4721810515850186030805d1a950186030820506ea005405b8d0280c3005402e8005022a2f4a02ec37700ab00540028053950200a200ac3cf002901460028efa802b00146da8239020e228408383d7002a014c085401580a2103c014800500de01745d6836d020e0f5c0148005054e380c00a819f036a054a00ac25d1b6a168c083801500a20f5c1b6806104a6015404b80cf03421fc47958131055501860e2815280bb0014048405587ae041c3ea405180a2017432440518b4e041c6a583d700c2017447f818500a201746a5810708e60e6c27985a71b6a0f5c1b8800500aa39640348717101601fa02ac00509e100566da80050472045c044812706e20ddc1eb85a701ba041c002812900aa00a460f80970b52097453c81a10f120924161871701ce00542234129800a13c40144127820e017448241178112017402440dd811236d4030800501b902266da8089022e160c574855d034219ec54382f4822f36d4002804e811301741a58db5020e001412e840f05ea0bac35585f7057a1ba47cb85cd012e0c6c5e3808900f630b202ecdb500b90036678800d19f5041e002896d079e36d202ec005047101661c180f4800b0014083840f000b169c0024035806a094a002c00500b9002635582e912850016002800905e60f5c8154009800a01246a5804100b200240568795036e1eb2004cd4b027e01042d3805904ae08dc004816102660cf47088bbf03ea045c212818b0dad045e69a860f016d01662d38bbf022e095c00483cf07ae01641ee8278822f352c6288bc51af6054428b8cd105320ab421088ba822b2eb41d58bca822712040638c21075234aa028c051118904460d788c6819f1ea43ea91431089014e227811080a30f3c030890d07ae0194067896112b6382c367877508a63b244b1803112c900e65e2810700a22f1406d803915b617ec0354051978a11cc56a8adb1bae014c02881dd1252075c33e84da820f018407540f599860ddc5e240dd8472012206cc2390171032e3d381de817b146c4dc90c1039900c600e86248053231401489f7088a27d2014c031022e03641e6871713e60d4c01489ff07ae27f464683ba805327d40188117118a02f448681cf028e180408d80172276269c17489e104ce00a42f28a00817b00c40a3811701b2077446281d5017a1ab438b910d177a0d4c2e28dc516f606e40d683d713e63c744fe40bd98c62312018c9f5022e23140dc8ddb08a2) (ReplayFast.packedGroup 6 0x3c6e6803b0bea16740498cf70056011c00c836303c60f341b7800500463fd41ca817b002e00ce393805d18b9008e1b78353012a078404280c70066005c17491290bae3664011403381ca03ec37d8a0280630dd43a0804c8033003c6e6803b03c601241e680010e2e006401880330d5a41a409b81b50126136c1698047218a12041f984670fee013c05e805500ba396c13880530ad2022c03f809100e202e4037811b0186057428f4053819a247450689ef00de046c061815d01a1013e64f8007040e05c2023c04700d1006601583f50311003e02483cd0076003c00c8365025a00de01b8031806203c403488910026231a025c0cd00262832024c04900d2018c22280e4809300ec0f18001008e0124066891d144201bc09d80df0d921b3c368874b0f32012c222805c809700040668089000e0f3450680c31aea3a8c337837d013205744f780d707fa3af2024c0470076078c04480070092012c1e680fc809703cc25485690d3615dc2cc87910efe1d4c49b80fe809315a434d806f009243741e6890e8093027406a80a7079a24dc4f140478076078c00080f111aa224404e80a7079a231a01fc36b1d2213cc6fa8122807712bc7a28bbd006e1a5c33c83cd1d660df401880f100d2231c29e83268063114407280fb12fa280a012c62d015d006e00d8d92803f1044003401d83aa029a00dc6690f31004e01e86d10f323a62005c00b178900364c18d6901b500160268fd48003001400980010d5212b4006805f05e636f4221401380023cd46a680130f52023a009c001000a353479a81ff003e1aa4256800d00be034c214801b1fba09340098c2b1b12087c173401b8cb20b3401d8238802700040028f35003e1aa4256800d00be10a47ee824d11c230ac1738ba6801b39947ab86330cbd00060148025003a00c4002801b009e2a04000801d004a0014018801b009e12b479a84d106ee1d041b68013224201ec0c1800d0466045460588f3181d00060128031003a001400d804f0002014a01ccbf90072322a000c02500620074002801b047200040278377005202ac013400d97a6003460a4031800a00c400e802509b21aa479a82ab1fba3db401f8fa103b60adc36a403f803a1aa432f86351fba0094155805f000a12b426c8f35011200fc11c40319e6a0014256801d006200947ee80890d52197c31a82ab00be136401f823900ce011a01fc2f31b66365c15b81cc8063009400284ad08621c4a00ec025055a009400284ad09b21aa479a86590bc2176400e83770e823d9c1b682a3079a003c2e280490472032c0038db303ca40940e181cd0bfe31ea00ec01d0062110a01dc0cb023d00e62099076806300c400284ad1e6a023401c90bf003a1e5201cc04f021900c6002804f005200c47b3818280630014014804f1e15009602b8025003a00ea012c039007e015c6288025000a00c41ba86a90e26188c092804b17f22aea025c005095a3cd47d08fdd07f637c416c403980ae009401f800500620dd425684d90d523cd4341868b00961c4c4c1880509ca1ae419d8fa117f200e202bc025000a00c41ba84ad0d5202ac38980570d16444c4c14057800a12b4018802501561aa41ba865f0c660dbc5cf4025804a00fc628805f033900c6012803100773cd40a183cd000a12b402b803b18a22aec17181110802289a02bcf3502860f3400284ad007e314455d82e30222100405182e5119900fe79a8726804b017c17a401f800a013c0308025055d001600380b5007e1aa479a86650cc618d402b85e1023e007c0028fa102060a8c74781f303490016002801f8cca015c2f086a91dca00fc044805f1e6a151c11b80030486007c1b687af00b227d4615900d169620da02cc7af0141015e02b85470cca017c35486630c6617a428b803f01123cd411b87af01cd015e332805f0d52198c31985e90a2e3bac01f80891e6a08e44c08edf0742046201fc6650112017c01f823900360bd201fc6a90cca3bac02f824305ea0a7426d87cb05e500ee42989b480733cd40734037972a00ce01989ed00fa03a44ff80371236035405a8a34806f03a446981d500fa3cd40178a35095e27fc50b84a3006e265c01f803b007100fe51a89ff00fa03a44ab809f014e0f34505403b82d212bc0ee819f218e1c745af814f018900e62f38e1d1ae500de2f780950f6100ce03e8037146a27fc0b9864301d200cc4cb8579018222a43c78e011e0a08fa01bc4ad1dc900ce4ff864301d201f451a802f126e255c04f8037095e3acc01980871baa00fc863403792ae01f451a869b01d2246c16284a903921e643d98f150b5500ce2578c490946285a005c065001600e4602400b80ca03d402c803318a2333c1a28af3012a2be401d888d006e143c1a6872f0d8e1b6c032834f014a002c03c8077024205340a580e2807731440bc8cc08067016403280f50076333c2878fa71b9a015c0368c99198a0d1c392872b0e521ad43be87850996376407b8cc908563bd46688073180a00cc660407380e608ac2718cc081ef0a14418406d81ea0d1401c814880b3019407a8059083a105c07b806d1a6503de032820f00b1039e55d811881b308ac0444005800a0362000c005000103960028a1481bb00140a040db800a0402067c00506e5032e00281ee818f001418440c5800a075a05ec0050add02e60028d0c8163)) (q (ReplayFast.packedGroup 5 0x1c2007c003000a0004007801100322352008c001000a000c00785691e4a1e6400880fd0cd20322008c001000a000c0078011204e2332008c001000a000c00785691e4a1e443bf8c970c5a124434c85cb1405003e51a802f144e282c34d80be801b000c002800111f60f340068017001e28d451380e9004a282a007c53d009615a479287990f221bac36887210e921dfc32b800f013a004c0e8829301c20edc502806f035618b423081810b9239c2007c0fd07aa0322006c08b00fe016c048806b07aa1da4367803c80070f34008800d1ece000c008813315aa003c0018011001a006c2e38133015208b46f5401b826603ac055837b111e00fc64f400d801e000c00880051f42006c00084bd07f613f4006401b82661ab41018081010a001c1ba904d0c4a370401a401780fe2474487801b122900460008005000623ec00786ad097a0f3400680170022007404d84fd01a632840218f5b1b523aa46338d210d2100761fd81bb1306008459b87ae802312f447d85c720c2004400e809d189231140168445016215a4510401d8116033407785691ad9004603f891d121e1f0448a400d81f6244404e801c8007003c00080890d5a00140ee8f45079a088c001800d0022001c01185c7004e039450c8a030f822842013c02703320ddc01c40278822009a011c0050d5a07741e68f45044600040088007001e000c00680890c4a103c2088c9f1956017405b84070ff100461e6800503ba1ab400780011e8a088c001800d011202540cb80ad0166063c181801d18b23d9c840800700a213a4217400386ea004404a8197003a000c0df401d81ca03ec50c8a03003a2322008c3750006019c3698421043e3e145fc400f8d5a00141e685f5115e003c25985f50d5a0f34457804d15020db413b400f800a1ab40008089000e024c2078011001e008c7d0802b06de41a40da84bd09b500ae20783cd009a0dec64f91212119008e0ee8f45015a02cc0b6818f025a39ac217836f193d003e0498011081e001c2fa80050d5a0f344578089001e07747a280ad016605b40c7812d1cd610bc1b7812280230104018400f9f423cf47d08001000a12f402e80171d1a35da002c049000200ec1e680370046013400285df002e04bc01940058092000401d83cd006e008c02685f50c4e1ab4007800518e60fcc1c485eb104202ec174863f09f606d42804005800200ec02483cd006e001400885f50046189c0268851081e327c05e805500ba048c00380170406175c11c80f91ab60fb2011c04900760f3401b85f50d5a152c2a2815b09920dbc86283f30211006602d80cd12fa2832002c03b079a00dc02480310002) (ReplayFast.packedGroup 4 0x1800101ca113c03440018052000c00481d9001e00140008089001600344038671000e00541f4845d1d8e0a440a2400b8006003c005800d808a2862005c005001e000404480031f4a00240ec8569100e1ddc0418671000e14ec2e383e90c4a413480b845d081e102c05182e9193e007c6cc816d20d1002600180fb089e03c2001c001000a00340008075000a002c00480ed140e030c0b280d912aa233c0378f011e3a1b2436583531c021b9450984a7088a046c3188a1b13d21c5c83490c500062afc0de85c50f6d003e02f8004801b017c5174009800203b4004806f119d0026000800b02ca03b450988cf023600344ea8e83027200240ac400d888a276450d400b801a000406c8955122e002c22e80051c2e07140b683611b1e08e40d18213000d003600080d912aa245c03a800501da233c0ea806f140e382c78e86cd06a61b7c22e871720d23a0c09b8ec506c1002e000807501da233c0ea806f2012002c175800d140e3c741a9871708b9003600088cf01da01bc804800b05d6103c06c8955000a245c02f8007178e0c5c0b387b7056a0372004c6e1041600a2002c0011729000e49b8006800300a41e6800d00060014000800f0116024403580cf00d20024037800b05e60bd41bf805b0116022470582250d92025c3b283ad0caa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25978 : (runProg 6 (evenMask 217) (s25978,get4 s25978 0) p25978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h32 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4470 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z979 20),(R (R (R Z5724 u32 32) u96 96) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2135,(R (R Z6901 u18 18) u82 82),Z2135,Z2135⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z221 65),(R Z4872 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1286,(R Z5850 u106 106),Z1286,Z1286⟩,⟨Z2348,Z7136,Z2348,Z2348⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5091 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,(R (R (R Z6190 u18 18) u82 82) u94 94),Z1490,Z1490⟩,⟨(R u113 Z2538 113),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3524⟩,⟨⟨Z693,Z5413,Z693,Z693⟩,⟨Z1875,Z6588,Z1875,Z1875⟩,(R u127 Z2840 127),Z3794⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4538 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R (R Z5742 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u44 Z2152 44),Z6974,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3119⟩,⟨⟨Z267,(R (R (R Z4941 u32 32) u76 76) u96 96),Z267,Z267⟩,⟨Z1330,Z5995,Z1330,Z1330⟩,⟨Z2364,(R (R Z7180 u18 18) u82 82),Z2364,Z2364⟩,(R u63 Z3270 63)⟩,⟨⟨Z481,(R (R Z5158 u102 102) u106 106),Z481,Z481⟩,⟨Z1518,(R (R Z6220 u18 18) u82 82),Z1518,Z1518⟩,⟨(R u49 Z2606 49),Z7646,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3613⟩,⟨⟨(R Z722 u94 94),Z5509,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1929,Z6672,Z1929,Z1929⟩,(R u88 Z2892 88),Z3845⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4670 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),(R (R Z5796 u102 102) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2243 44),(R Z7014 u118 118),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,(R Z6096 u118 118),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3359⟩,⟨⟨(R u79 Z551 79),(R (R Z5329 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6264,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,(R Z7696 u94 94),Z2678,Z2678⟩,Z3668⟩,⟨⟨(R u79 Z749 79),(R Z5566 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2007 104),(R (R Z6749 u18 18) u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u113 Z2955 113),Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4792 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5823,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2318,(R Z7071 u94 94),Z2318,Z2318⟩,(R Z3226 u94 94)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5027 u76 76) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1408 20),Z6155,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2515 49),(R (R (R Z7247 u18 18) u82 82) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3436⟩,⟨⟨(R u15 Z634 15),(R Z5386 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1798 100),(R Z6519 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2745 113),(R Z7764 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3726⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R Z6835 u94 94),Z2083,Z2083⟩,Z3009,Z4173⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4520 u32 32) u96 96) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R (R Z5729 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u44 Z2140 44),(R (R Z6907 u18 18) u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u44 Z3085 44)⟩,⟨⟨(R u65 Z232 65),Z4894,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1291,Z5864,Z1291,Z1291⟩,⟨Z2352,Z7159,Z2352,Z2352⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z5116 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1494 u94 94),(R (R Z6196 u18 18) u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),Z7333,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3540⟩,⟨⟨Z697,(R (R Z5443 u32 32) u96 96),Z697,Z697⟩,⟨Z1894,Z6607,Z1894,Z1894⟩,(R u127 Z2849 127),Z3816⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4544 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R (R Z5746 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2156,(R Z6982 u94 94),Z2156,Z2156⟩,(R Z3123 u108 108)⟩,⟨⟨Z273,(R Z4946 u76 76),Z273,Z273⟩,⟨(R Z1338 u82 82),Z6015,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2368,(R (R (R Z7186 u18 18) u82 82) u118 118),Z2368,Z2368⟩,(R u127 Z3293 127)⟩,⟨⟨Z502,(R Z5164 u102 102),Z502,Z502⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z7663,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3635⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5533 u32 32) u96 96) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1933,Z6700,Z1933,Z1933⟩,(R u104 (R u88 Z2905 88) 104),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4733 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),(R (R Z5800 u102 102) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2249 44),(R Z7032 u118 118),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3182⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5005 u32 32) u76 76) u96 96) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,Z6107,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7232 u18 18) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3392⟩,⟨⟨(R Z562 u76 76),(R (R Z5352 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1734 u36 36),Z6280,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2685 100),(R Z7727 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3677⟩,⟨⟨(R u79 Z753 79),Z5573,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2015,(R (R Z6754 u18 18) u82 82),Z2015,Z2015⟩,Z2976,Z4018⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4827 u32 32) u96 96),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1236,Z5834,Z1236,Z1236⟩,⟨Z2328,Z7108,Z2328,Z2328⟩,(R u63 Z3232 63)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5038 u76 76) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1424,Z6168,Z1424,Z1424⟩,⟨(R u113 Z2525 113),(R (R Z7254 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3455⟩,⟨⟨(R u79 Z648 79),Z5392,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1811,Z6547,Z1811,Z1811⟩,⟨Z2767,(R Z7813 u118 118),Z2767,Z2767⟩,Z3738⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5659 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2104,Z6859,Z2104,Z2104⟩,(R Z3015 u106 106),(R Z4278 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4526 u32 32) u96 96) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1051,Z1051⟩,⟨Z2144,(R (R Z6913 u18 18) u82 82),Z2144,Z2144⟩,Z3099⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,Z5959,Z1298,Z1298⟩,⟨Z2356,Z7169,Z2356,Z2356⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5141 u32 32) u96 96) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,(R (R Z6202 u18 18) u82 82),Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R Z7587 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3560⟩,⟨⟨Z708,(R (R Z5458 u32 32) u96 96),Z708,Z708⟩,⟨Z1912,Z6619,Z1912,Z1912⟩,Z2859,Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4593 u102 102) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1086,(R (R Z5750 u32 32) u96 96),Z1086,Z1086⟩,⟨Z2230,Z6993,Z2230,Z2230⟩,(R u63 Z3140 63)⟩,⟨⟨Z287,(R Z4951 u76 76),Z287,Z287⟩,⟨Z1362,Z6028,Z1362,Z1362⟩,⟨Z2384,(R (R Z7192 u18 18) u82 82),Z2384,Z2384⟩,(R Z3316 u96 96)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5174 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6231 u18 18) u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z7683 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3642⟩,⟨⟨(R u15 Z741 15),(R (R Z5538 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1943,Z6719,Z1943,Z1943⟩,(R u49 Z2927 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4744 u76 76) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1174,(R Z5805 u102 102),Z1174,Z1174⟩,⟨(R u44 Z2258 44),(R (R Z7041 u18 18) u82 82),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3198⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,(R Z6128 u94 94),Z1393,Z1393⟩,⟨Z2454,(R (R Z7237 u18 18) u82 82),Z2454,Z2454⟩,Z3397⟩,⟨⟨(R u44 Z580 44),(R (R Z5367 u32 32) u96 96),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6411,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2700,(R Z7731 u94 94),Z2700,Z2700⟩,Z3686⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R (R Z6761 u18 18) u82 82),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,Z2989,Z4046⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4852 u32 32) u96 96) u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1264,(R Z5841 u106 106),Z1264,Z1264⟩,⟨Z2339,(R Z7118 u94 94),Z2339,Z2339⟩,(R u63 Z3238 63)⟩,⟨⟨(R u104 Z394 104),(R Z5043 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z6174 u18 18) u82 82),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2529 113),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3463⟩,⟨⟨(R u79 Z659 79),(R Z5400 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6559,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2776,(R Z7842 u118 118),Z2776,Z2776⟩,Z3758⟩,⟨⟨Z960,(R Z5672 u102 102),Z960,Z960⟩,⟨Z2109,Z6886,Z2109,Z2109⟩,(R u127 Z3045 127),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4532 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1058,(R (R (R Z5737 u32 32) u96 96) u106 106),Z1058,Z1058⟩,⟨(R u44 Z2148 44),Z6929,(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3110⟩,⟨⟨Z251,(R Z4916 u76 76),Z251,Z251⟩,⟨Z1307,Z5968,Z1307,Z1307⟩,⟨Z2360,(R (R Z7176 u18 18) u82 82),Z2360,Z2360⟩,(R u63 Z3265 63)⟩,⟨⟨Z471,(R (R Z5145 u32 32) u96 96),Z471,Z471⟩,⟨Z1508,(R (R Z6211 u18 18) u82 82),Z1508,Z1508⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z7640 u94 94),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3589⟩,⟨⟨(R Z718 u94 94),(R (R Z5463 u32 32) u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1919 u102 102),Z6660,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z2883 u24 24) u40 40),Z3831⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4634,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z5790 u102 102),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R Z2237 u108 108),(R Z6999 u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z296 u102 102),(R (R Z4970 u76 76) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1371,Z6040,Z1371,Z1371⟩,⟨(R Z2397 u106 106),(R (R Z7215 u18 18) u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3323⟩,⟨⟨(R u15 Z518 15),Z5179,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6252 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R Z7689 u94 94),Z2645,Z2645⟩,Z3649⟩,⟨⟨(R u79 Z745 79),(R (R Z5552 u102 102) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2001 u40 40),(R Z6729 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u113 Z2946 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4761 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1218 88),(R Z5812 u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z7047 u18 18) u82 82),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3209⟩,⟨⟨Z349,(R (R (R Z5022 u76 76) u102 102) u106 106),Z349,Z349⟩,⟨Z1398,Z6139,Z1398,Z1398⟩,⟨(R u104 Z2495 104),(R (R (R Z7242 u18 18) u82 82) u94 94),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3418⟩,⟨⟨Z586,(R (R Z5372 u32 32) u96 96),Z586,Z586⟩,⟨(R Z1787 u36 36),Z6463,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),Z7747,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩,⟨⟨(R u15 Z767 15),(R (R Z5606 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6814,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z2998,(R (R (R Z4080 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4856 u32 32) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1274,(R Z5846 u106 106),Z1274,Z1274⟩,⟨Z2343,Z7129,Z2343,Z2343⟩,(R u127 Z3248 127)⟩,⟨⟨Z406,(R Z5052 u76 76),Z406,Z406⟩,⟨Z1452,(R (R Z6185 u18 18) u82 82),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R (R Z7280 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3508⟩,⟨⟨Z688,Z5405,Z688,Z688⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6571,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,(R u63 Z2815 63),Z3763⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5720 u32 32) u96 96) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2130 u106 106),Z6893,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3056 127),(R (R Z4328 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4472 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z980 20),(R (R (R Z5725 u32 32) u96 96) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u44 Z2137 44),(R (R Z6902 u18 18) u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,Z3068⟩,⟨⟨(R u65 Z225 65),Z4877,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1287,(R Z5852 u106 106),Z1287,Z1287⟩,⟨Z2349,Z7146,Z2349,Z2349⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5104 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,(R (R (R Z6192 u18 18) u82 82) u94 94),Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3528⟩,⟨⟨Z694,Z5414,Z694,Z694⟩,⟨Z1885,Z6591,Z1885,Z1885⟩,(R u127 Z2841 127),Z3799⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4539 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1071,(R (R Z5743 u32 32) u96 96),Z1071,Z1071⟩,⟨Z2153,Z6978,Z2153,Z2153⟩,(R Z3120 u108 108)⟩,⟨⟨Z270,(R (R Z4943 u76 76) u102 102),Z270,Z270⟩,⟨(R (R Z1335 u82 82) u94 94),Z5999,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2365,(R (R Z7182 u18 18) u82 82),Z2365,Z2365⟩,(R u63 Z3272 63)⟩,⟨⟨Z483,(R Z5159 u102 102),Z483,Z483⟩,⟨Z1519,(R (R Z6222 u18 18) u82 82),Z1519,Z1519⟩,⟨(R u49 Z2608 49),Z7648,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3620⟩,⟨⟨(R Z723 u94 94),(R (R Z5510 u32 32) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1930,Z6691,Z1930,Z1930⟩,(R u104 (R u88 Z2895 88) 104),Z3847⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4694,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1156 88),(R (R Z5797 u102 102) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2245 44),Z7015,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R (R Z6102 u18 18) u82 82),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7228 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3372⟩,⟨⟨(R u79 Z555 79),Z5334,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6271,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2679 100),(R Z7708 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3671⟩,⟨⟨(R u79 Z750 79),(R Z5567 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2009 104),(R (R Z6751 u18 18) u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u113 Z2956 113),(R (R Z4006 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,Z4795,Z139,Z139⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5824,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2319,Z7095,Z2319,Z2319⟩,(R (R Z3227 u94 94) u118 118)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5028 u76 76) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1409 20),Z6156,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2518 49),(R (R Z7249 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3451⟩,⟨⟨(R u79 Z645 79),(R Z5388 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1799 100),(R (R Z6527 u94 94) u118 118),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2750 u118 118),Z7765,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3729⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5655 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,(R (R Z6837 u94 94) u118 118),Z2084,Z2084⟩,(R Z3012 u106 106),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4522 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,(R (R Z5730 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2141,(R (R Z6908 u18 18) u82 82),Z2141,Z2141⟩,(R u44 Z3087 44)⟩,⟨⟨(R u65 Z233 65),Z4898,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1292,Z5865,Z1292,Z1292⟩,⟨Z2353,(R Z7161 u118 118),Z2353,Z2353⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5127 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1495 u94 94),(R (R Z6198 u18 18) u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),(R Z7349 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3542⟩,⟨⟨Z702,(R (R (R Z5455 u32 32) u96 96) u102 102),Z702,Z702⟩,⟨Z1896,Z6608,Z1896,Z1896⟩,(R u127 Z2850 127),Z3817⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4548 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5747 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2189,(R Z6984 u94 94),Z2189,Z2189⟩,Z3124⟩,⟨⟨Z275,(R Z4948 u76 76),Z275,Z275⟩,⟨(R (R Z1339 u82 82) u94 94),Z6016,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2369,(R (R Z7187 u18 18) u82 82),Z2369,Z2369⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z506 u76 76),Z5166,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R Z7665 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3637⟩,⟨⟨(R u15 Z732 15),(R (R Z5534 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1934,(R Z6703 u118 118),Z1934,Z1934⟩,Z2912,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4737 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),(R (R Z5801 u102 102) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 Z2252 44),(R Z7034 u118 118),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3194⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1389,Z6112,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7234 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3393⟩,⟨⟨(R u44 Z569 44),(R (R (R Z5364 u32 32) u96 96) u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1735 u36 36),(R Z6288 u118 118),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2687 100),(R (R Z7728 u94 94) u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3680⟩,⟨⟨(R u79 Z754 79),Z5577,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2029,(R (R Z6756 u18 18) u82 82),Z2029,Z2029⟩,Z2977,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z4838 u32 32) u96 96),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1259,(R Z5838 u106 106),Z1259,Z1259⟩,⟨Z2329,Z7112,Z2329,Z2329⟩,(R u63 Z3234 63)⟩,⟨⟨(R u88 Z391 88),(R (R Z5039 u76 76) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z6170 u18 18) u82 82),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2526 113),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩,⟨⟨(R u79 Z656 79),Z5395,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1817,Z6548,Z1817,Z1817⟩,⟨Z2768,(R Z7817 u118 118),Z2768,Z2768⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5660 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2105,(R Z6861 u118 118),Z2105,Z2105⟩,(R Z3016 u106 106),Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4527 u32 32) u96 96) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1052,(R (R (R Z5734 u32 32) u96 96) u106 106),Z1052,Z1052⟩,⟨Z2145,(R (R Z6914 u18 18) u82 82),Z2145,Z2145⟩,Z3101⟩,⟨⟨Z244,(R (R Z4912 u76 76) u102 102),Z244,Z244⟩,⟨Z1300,(R (R Z5962 u18 18) u82 82),Z1300,Z1300⟩,⟨Z2357,(R Z7172 u118 118),Z2357,Z2357⟩,(R u127 Z3261 127)⟩,⟨⟨Z455,(R (R Z5142 u32 32) u96 96),Z455,Z455⟩,⟨Z1505,(R (R Z6203 u18 18) u82 82),Z1505,Z1505⟩,⟨(R u113 Z2569 113),(R Z7633 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3561⟩,⟨⟨Z710,(R (R Z5460 u32 32) u96 96),Z710,Z710⟩,⟨Z1913,(R Z6623 u118 118),Z1913,Z1913⟩,(R Z2880 u40 40),Z3828⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4606 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1096,(R (R Z5751 u32 32) u96 96),Z1096,Z1096⟩,⟨Z2231,Z6995,Z2231,Z2231⟩,(R u127 Z3151 127)⟩,⟨⟨Z290,(R (R (R Z4955 u32 32) u76 76) u96 96),Z290,Z290⟩,⟨Z1366,(R (R Z6034 u18 18) u82 82),Z1366,Z1366⟩,⟨Z2390,(R (R Z7198 u18 18) u82 82),Z2390,Z2390⟩,Z3317⟩,⟨⟨(R Z510 u106 106),(R Z5176 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6232 u18 18) u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z7684,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3644⟩,⟨⟨(R u79 Z742 79),(R (R Z5539 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1944,Z6721,Z1944,Z1944⟩,(R u49 Z2932 49),Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4745 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1181,(R Z5807 u102 102),Z1181,Z1181⟩,⟨(R u44 Z2261 44),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3200⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,Z6131,Z1394,Z1394⟩,⟨(R u44 Z2466 44),(R (R (R Z7238 u18 18) u82 82) u94 94),(R u44 Z2466 44),(R u44 Z2466 44)⟩,Z3399⟩,⟨⟨(R u44 Z581 44),(R (R Z5368 u32 32) u96 96),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1765,(R Z6443 u118 118),Z1765,Z1765⟩,⟨(R u49 Z2706 49),Z7742,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3688⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5601 u32 32) u96 96) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2065 104),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z2990,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4853 u32 32) u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1265,(R Z5842 u106 106),Z1265,Z1265⟩,⟨Z2340,(R Z7122 u94 94),Z2340,Z2340⟩,(R u63 Z3239 63)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5045 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z6176 u18 18) u82 82),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2530 113),(R (R Z7268 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3464⟩,⟨⟨(R u79 Z660 79),(R Z5401 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1854 100),(R Z6563 u118 118),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2778,(R Z7851 u118 118),Z2778,Z2778⟩,Z3759⟩,⟨⟨Z961,(R (R (R Z5717 u32 32) u96 96) u102 102),Z961,Z961⟩,⟨Z2121,Z6889,Z2121,Z2121⟩,(R u127 Z3049 127),Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4534 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1059,(R (R Z5739 u32 32) u96 96),Z1059,Z1059⟩,⟨(R u44 Z2149 44),(R Z6935 u94 94),(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3112⟩,⟨⟨Z261,(R Z4917 u76 76),Z261,Z261⟩,⟨Z1317,Z5982,Z1317,Z1317⟩,⟨Z2361,(R (R (R Z7177 u18 18) u82 82) u94 94),Z2361,Z2361⟩,(R u63 Z3266 63)⟩,⟨⟨Z472,(R (R Z5146 u32 32) u96 96),Z472,Z472⟩,⟨Z1509,(R (R Z6212 u18 18) u82 82),Z1509,Z1509⟩,⟨Z2594,(R (R Z7641 u94 94) u118 118),Z2594,Z2594⟩,Z3595⟩,⟨⟨Z719,(R Z5477 u102 102),Z719,Z719⟩,⟨(R Z1920 u102 102),Z6663,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2884 u24 24) u40 40),Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4638,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z5791 u102 102),Z1129,Z1129⟩,⟨(R Z2238 u108 108),Z7000,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z297 u102 102),(R (R Z4972 u76 76) u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1375,Z6064,Z1375,Z1375⟩,⟨(R Z2398 u102 102),(R (R (R Z7216 u18 18) u82 82) u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3324⟩,⟨⟨(R u15 Z519 15),Z5183,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6255,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R Z7691 u94 94),Z2647,Z2647⟩,Z3651⟩,⟨⟨(R u79 Z746 79),(R Z5554 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2002 u40 40),(R (R Z6731 u18 18) u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u113 Z2947 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1224 88),(R Z5813 u102 102),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2295,(R (R Z7050 u18 18) u82 82),Z2295,Z2295⟩,Z3215⟩,⟨⟨Z353,(R (R Z5023 u76 76) u102 102),Z353,Z353⟩,⟨(R u20 Z1402 20),Z6140,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2503 u108 108),(R (R (R Z7244 u18 18) u82 82) u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3420⟩,⟨⟨(R u15 Z620 15),(R Z5382 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1788 u36 36),Z6471,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),Z7755,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3704⟩,⟨⟨(R u79 Z786 79),(R (R Z5607 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6818 u94 94),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3002,Z4126⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4857 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1282,(R Z5847 u106 106),Z1282,Z1282⟩,⟨Z2344,Z7131,Z2344,Z2344⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z414 1),(R Z5054 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1470,(R (R Z6186 u18 18) u82 82),Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3510⟩,⟨⟨Z689,Z5406,Z689,Z689⟩,⟨(R (R u100 Z1868 100) u108 108),Z6572,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R u63 Z2826 63),Z3764⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5721 u32 32) u96 96) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2131 u106 106),Z6895,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3057 127),(R (R Z4378 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4478 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z990 20),(R (R Z5727 u32 32) u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u44 Z2138 44),(R (R Z6905 u18 18) u82 82),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3071⟩,⟨⟨(R u65 Z226 65),(R Z4885 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1288,Z5853,Z1288,Z1288⟩,⟨Z2350,Z7148,Z2350,Z2350⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z440 65),(R Z5106 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,(R (R Z6194 u18 18) u82 82),Z1492,Z1492⟩,⟨Z2541,(R (R Z7291 u18 18) u82 82),Z2541,Z2541⟩,Z3536⟩,⟨⟨Z695,Z5419,Z695,Z695⟩,⟨Z1892,(R Z6595 u118 118),Z1892,Z1892⟩,(R u127 Z2846 127),Z3813⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4540 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,(R (R Z5744 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2154,Z6979,Z2154,Z2154⟩,(R Z3121 u108 108)⟩,⟨⟨Z271,(R Z4944 u76 76),Z271,Z271⟩,⟨(R (R Z1336 u82 82) u94 94),Z6007,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2366,(R (R Z7184 u18 18) u82 82),Z2366,Z2366⟩,(R u127 Z3291 127)⟩,⟨⟨Z484,(R Z5160 u102 102),Z484,Z484⟩,⟨Z1520,(R (R Z6223 u18 18) u82 82),Z1520,Z1520⟩,⟨(R u49 Z2610 49),(R Z7650 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3632⟩,⟨⟨(R u15 Z726 15),(R (R Z5521 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1931,(R Z6695 u118 118),Z1931,Z1931⟩,(R u88 Z2903 88),Z3848⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4698,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1158 88),(R (R Z5798 u102 102) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2246 44),Z7023,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3175⟩,⟨⟨(R u15 Z320 15),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1383,(R (R Z6103 u18 18) u82 82),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7229 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3378⟩,⟨⟨(R u79 Z556 79),Z5336,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,Z6272,Z1712,Z1712⟩,⟨(R u100 Z2681 100),(R (R Z7710 u94 94) u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3672⟩,⟨⟨(R u79 Z751 79),(R Z5568 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2010 104),(R (R Z6752 u18 18) u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u113 Z2958 113),(R (R Z4008 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z4815 u32 32) u96 96),Z141,Z141⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z5828,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2326,(R Z7096 u94 94),Z2326,Z2326⟩,(R (R Z3228 u94 94) u118 118)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5036 u76 76) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1410,Z6159,Z1410,Z1410⟩,⟨(R u49 Z2522 49),(R (R Z7251 u18 18) u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3452⟩,⟨⟨(R u79 Z646 79),(R Z5389 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1800 100),Z6539,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2764,(R Z7766 u118 118),Z2764,Z2764⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2095,Z6840,Z2095,Z2095⟩,Z3013,(R (R Z4270 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4524 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R (R Z5731 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2142,(R (R Z6909 u18 18) u82 82),Z2142,Z2142⟩,(R u44 Z3088 44)⟩,⟨⟨(R u65 Z237 65),Z4899,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1294,Z5869,Z1294,Z1294⟩,⟨Z2354,Z7162,Z2354,Z2354⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1496 u94 94),(R (R Z6199 u18 18) u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2546 49),(R Z7567 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3553⟩,⟨⟨Z704,(R (R Z5456 u32 32) u96 96),Z704,Z704⟩,⟨Z1897,Z6615,Z1897,Z1897⟩,(R u127 Z2852 127),Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4550 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1084,(R (R Z5748 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u44 Z2191 44),(R Z6988 u94 94),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3127 63)⟩,⟨⟨Z281,(R Z4949 u76 76),Z281,Z281⟩,⟨(R (R Z1340 u82 82) u94 94),Z6019,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2377,(R (R Z7190 u18 18) u82 82),Z2377,Z2377⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5168,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z7674,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3639⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5535 u32 32) u96 96) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1941,(R (R Z6714 u18 18) u82 82),Z1941,Z1941⟩,(R u49 Z2920 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1165 88),(R Z5802 u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u44 Z2254 44),(R Z7036 u118 118),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3195⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,Z6119,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7235 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3394⟩,⟨⟨(R u44 Z578 44),(R (R Z5365 u32 32) u96 96),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1736 u36 36),Z6292,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2690 100),(R Z7729 u94 94),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3682⟩,⟨⟨(R u79 Z757 79),Z5583,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z6758 u18 18) u82 82),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z2978,Z4030⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1260,(R Z5839 u106 106),Z1260,Z1260⟩,⟨Z2330,Z7114,Z2330,Z2330⟩,(R u63 Z3235 63)⟩,⟨⟨(R u104 Z392 104),(R (R Z5040 u76 76) u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z6171 u18 18) u82 82),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2527 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩,⟨⟨(R u79 Z657 79),(R Z5397 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6555,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2769,(R Z7838 u118 118),Z2769,Z2769⟩,Z3746⟩,⟨⟨Z917,(R (R Z5661 u32 32) u96 96),Z917,Z917⟩,⟨Z2107,Z6870,Z2107,Z2107⟩,(R Z3017 u106 106),(R Z4286 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4528 u32 32) u96 96) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1053,(R (R (R Z5735 u32 32) u96 96) u106 106),Z1053,Z1053⟩,⟨Z2146,(R (R (R Z6915 u18 18) u82 82) u118 118),Z2146,Z2146⟩,Z3106⟩,⟨⟨Z247,(R (R Z4914 u76 76) u106 106),Z247,Z247⟩,⟨Z1301,(R (R Z5963 u18 18) u82 82),Z1301,Z1301⟩,⟨Z2358,(R (R Z7173 u18 18) u82 82),Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨Z459,(R (R Z5143 u32 32) u96 96),Z459,Z459⟩,⟨Z1506,(R (R Z6204 u18 18) u82 82),Z1506,Z1506⟩,⟨(R u113 Z2570 113),(R Z7637 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3575⟩,⟨⟨Z712,(R (R Z5461 u32 32) u96 96),Z712,Z712⟩,⟨Z1917,Z6628,Z1917,Z1917⟩,(R Z2881 u24 24),Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4610 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1100 u24 24),(R (R Z5752 u32 32) u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2235,Z6997,Z2235,Z2235⟩,(R u127 Z3152 127)⟩,⟨⟨Z294,(R Z4958 u76 76),Z294,Z294⟩,⟨Z1369,(R (R Z6035 u18 18) u82 82),Z1369,Z1369⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z7199 u18 18) u82 82),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3318⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5177 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6236,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7685 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3645⟩,⟨⟨(R u79 Z743 79),(R (R Z5540 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1946 u40 40),Z6723,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u113 Z2940 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4754,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1211 88),(R Z5810 u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z7043 u18 18) u82 82),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3201⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1396 20),Z6132,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2478 u40 40),(R (R (R Z7239 u18 18) u82 82) u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3412⟩,⟨⟨(R u44 Z584 44),(R (R Z5369 u32 32) u96 96),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1783,Z6448,Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z7744,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3697⟩,⟨⟨(R u15 Z763 15),(R (R Z5604 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2066 104),(R (R Z6763 u18 18) u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2992,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4854 u32 32) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1268,(R Z5843 u106 106),Z1268,Z1268⟩,⟨Z2341,(R (R Z7126 u94 94) u118 118),Z2341,Z2341⟩,(R u63 Z3244 63)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5047 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z6182 u18 18) u82 82),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2531 113),(R (R Z7269 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨Z669,(R Z5402 u106 106),Z669,Z669⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6564 u118 118),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u63 Z2808 63),(R Z7852 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3761⟩,⟨⟨(R Z964 u84 84),(R (R (R (R Z5718 u32 32) u96 96) u102 102) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2122,(R Z6890 u94 94),Z2122,Z2122⟩,(R u127 Z3050 127),Z4310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4536 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1064,(R (R Z5740 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u44 Z2150 44),(R Z6971 u94 94),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3115⟩,⟨⟨Z262,(R Z4919 u76 76),Z262,Z262⟩,⟨Z1318,Z5983,Z1318,Z1318⟩,⟨Z2362,(R (R Z7178 u18 18) u82 82),Z2362,Z2362⟩,(R u63 Z3267 63)⟩,⟨⟨Z475,(R (R Z5147 u32 32) u96 96),Z475,Z475⟩,⟨Z1510,(R (R Z6218 u18 18) u82 82),Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R Z7642 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3596⟩,⟨⟨(R Z720 u94 94),(R Z5478 u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1922 u102 102),(R Z6667 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z2885 u24 24) u40 40),Z3842⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4654 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1151 u24 24),(R Z5792 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2240 u108 108),Z7010,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z299 u102 102),(R Z4973 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1376,Z6080,Z1376,Z1376⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z7224 u18 18) u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3326⟩,⟨⟨(R u15 Z531 15),Z5189,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6256,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2665 20),(R Z7693 u94 94),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3661⟩,⟨⟨(R u79 Z747 79),(R Z5555 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2004 104),(R Z6737 u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u113 Z2952 113),Z3978⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4788 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z5814 u102 102),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2300,(R (R (R Z7051 u18 18) u82 82) u118 118),Z2300,Z2300⟩,(R Z3224 u118 118)⟩,⟨⟨(R Z375 u40 40),(R (R Z5025 u76 76) u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u20 Z1403 20),Z6147,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2509 49),(R (R (R Z7245 u18 18) u82 82) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3433⟩,⟨⟨(R u15 Z621 15),(R (R Z5383 u102 102) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1789 u36 36),Z6479,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R Z7757 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩,⟨⟨(R u79 Z788 79),(R Z5621 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2076 104),Z6819,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3004,(R (R Z4146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4858 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1283,(R Z5848 u106 106),Z1283,Z1283⟩,⟨Z2345,Z7133,Z2345,Z2345⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z415 1),(R Z5055 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,(R (R Z6187 u18 18) u82 82),Z1471,Z1471⟩,⟨(R u113 Z2536 113),(R (R Z7282 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3517⟩,⟨⟨Z690,Z5407,Z690,Z690⟩,⟨Z1871,Z6579,Z1871,Z1871⟩,(R u127 Z2834 127),Z3765⟩,⟨⟨Z969,(R (R (R Z5722 u32 32) u96 96) u102 102),Z969,Z969⟩,⟨(R Z2133 u106 106),Z6897,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3061 127),(R (R Z4380 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4518 u32 32) u96 96) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z5728 u32 32) u96 96),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u44 Z2139 44),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u44 Z3083 44)⟩,⟨⟨(R u65 Z227 65),(R Z4887 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1289,Z5858,Z1289,Z1289⟩,⟨Z2351,(R Z7150 u118 118),Z2351,Z2351⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z441 65),Z5111,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1493,(R (R Z6195 u18 18) u82 82),Z1493,Z1493⟩,⟨(R u49 Z2542 49),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3539⟩,⟨⟨Z696,(R (R Z5432 u32 32) u96 96),Z696,Z696⟩,⟨Z1893,Z6600,Z1893,Z1893⟩,(R u127 Z2847 127),Z3814⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4542 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,(R (R Z5745 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2155,(R Z6980 u118 118),Z2155,Z2155⟩,(R Z3122 u108 108)⟩,⟨⟨Z272,(R (R Z4945 u76 76) u106 106),Z272,Z272⟩,⟨(R Z1337 u94 94),Z6008,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2367,(R (R Z7185 u18 18) u82 82),Z2367,Z2367⟩,(R u127 Z3292 127)⟩,⟨⟨Z491,(R Z5161 u102 102),Z491,Z491⟩,⟨(R Z1522 u32 32),(R (R Z6224 u18 18) u82 82),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2621 113),Z7651,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3633⟩,⟨⟨(R u15 Z728 15),(R Z5523 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1932,(R Z6696 u118 118),Z1932,Z1932⟩,(R u104 (R u88 Z2904 88) 104),Z3854⟩⟩,⟨⟨⟨Z88,Z4726,Z88,Z88⟩,⟨(R u88 Z1159 88),(R (R Z5799 u102 102) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2248 44),Z7026,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3177⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1387,(R (R Z6104 u18 18) u82 82),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7230 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3380⟩,⟨⟨(R u79 Z557 79),(R (R Z5341 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1733 u36 36),Z6279,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2684,(R Z7722 u94 94),Z2684,Z2684⟩,Z3675⟩,⟨⟨(R u79 Z752 79),(R Z5571 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2013 104),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2965,(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4819 u106 106),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1235,Z5831,Z1235,Z1235⟩,⟨Z2327,(R Z7107 u94 94),Z2327,Z2327⟩,(R (R Z3229 u94 94) u118 118)⟩,⟨⟨(R u88 Z382 88),(R (R Z5037 u76 76) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u20 Z1414 20),(R Z6163 u118 118),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2524 49),(R (R Z7253 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3454⟩,⟨⟨(R u79 Z647 79),(R Z5390 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1809,Z6540,Z1809,Z1809⟩,⟨Z2765,(R Z7768 u118 118),Z2765,Z2765⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5657 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2096,(R Z6846 u118 118),Z2096,Z2096⟩,(R Z3014 u106 106),(R (R Z4272 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4525 u32 32) u96 96) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,(R (R (R Z5732 u32 32) u96 96) u106 106),Z1048,Z1048⟩,⟨Z2143,(R (R Z6911 u18 18) u82 82),Z2143,Z2143⟩,(R u44 Z3091 44)⟩,⟨⟨(R u65 Z238 65),Z4900,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1295,Z5870,Z1295,Z1295⟩,⟨Z2355,(R Z7168 u118 118),Z2355,Z2355⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5140 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1497 u94 94),(R (R Z6200 u18 18) u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2547 49),Z7577,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3557⟩,⟨⟨Z706,(R (R (R Z5457 u32 32) u96 96) u106 106),Z706,Z706⟩,⟨Z1911,Z6616,Z1911,Z1911⟩,Z2855,Z3826⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4552 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1085,(R (R Z5749 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2229,(R (R Z6990 u94 94) u118 118),Z2229,Z2229⟩,(R u63 Z3128 63)⟩,⟨⟨Z284,(R Z4950 u76 76),Z284,Z284⟩,⟨Z1343,(R Z6023 u118 118),Z1343,Z1343⟩,⟨Z2378,(R (R (R Z7191 u18 18) u82 82) u94 94),Z2378,Z2378⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5173 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6230 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z7677,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3641⟩,⟨⟨(R u15 Z735 15),(R (R Z5536 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1942,Z6715,Z1942,Z1942⟩,(R u49 Z2921 49),Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4742 u76 76) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,(R Z5803 u102 102),Z1168,Z1168⟩,⟨(R u44 Z2255 44),(R (R Z7040 u18 18) u82 82),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3197⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,Z6123,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3395⟩,⟨⟨Z579,(R (R (R Z5366 u32 32) u96 96) u106 106),Z579,Z579⟩,⟨Z1737,Z6311,Z1737,Z1737⟩,⟨(R Z2695 u84 84),(R (R Z7730 u94 94) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3684⟩,⟨⟨(R u15 Z759 15),(R (R Z5587 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z6760 u18 18) u82 82),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z2984,Z4038⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4851 u32 32) u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1262,(R Z5840 u106 106),Z1262,Z1262⟩,⟨Z2338,Z7117,Z2338,Z2338⟩,(R u63 Z3236 63)⟩,⟨⟨(R u88 Z393 88),(R (R Z5041 u76 76) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z6172 u18 18) u82 82),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2528 113),(R (R Z7262 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3462⟩,⟨⟨(R u79 Z658 79),(R Z5399 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6556,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2773,Z7839,Z2773,Z2773⟩,Z3756⟩,⟨⟨(R u20 Z922 20),(R (R Z5662 u32 32) u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2108,(R (R Z6884 u18 18) u82 82),Z2108,Z2108⟩,(R u63 Z3037 63),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4530 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,(R (R (R Z5736 u32 32) u96 96) u106 106),Z1057,Z1057⟩,⟨(R u44 Z2147 44),Z6920,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3108⟩,⟨⟨Z249,(R Z4915 u76 76),Z249,Z249⟩,⟨Z1304,(R (R Z5964 u18 18) u82 82),Z1304,Z1304⟩,⟨Z2359,(R (R Z7175 u18 18) u82 82),Z2359,Z2359⟩,Z3264⟩,⟨⟨Z465,(R (R Z5144 u32 32) u96 96),Z465,Z465⟩,⟨Z1507,(R (R Z6210 u18 18) u82 82),Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R Z7639 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3579⟩,⟨⟨Z715,(R (R Z5462 u32 32) u96 96),Z715,Z715⟩,⟨(R Z1918 u102 102),Z6659,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R (R Z2882 u24 24) u40 40),Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4622 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1105 88),(R (R Z5789 u102 102) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2236 u108 108),Z6998,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4968 u32 32) u76 76) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1370,(R (R Z6036 u18 18) u82 82),Z1370,Z1370⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R (R Z7200 u18 18) u82 82) u118 118),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3320⟩,⟨⟨Z512,Z5178,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6244,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7687 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3647⟩,⟨⟨(R u79 Z744 79),(R (R Z5541 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1950 u40 40),Z6728,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u113 Z2943 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4757 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1212 88),(R Z5811 u102 102),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z7045 u18 18) u82 82),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3203⟩,⟨⟨(R u79 Z346 79),(R (R Z5021 u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1397,Z6135,Z1397,Z1397⟩,⟨(R u104 Z2494 104),(R (R (R Z7240 u18 18) u82 82) u94 94),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3417⟩,⟨⟨(R u44 Z585 44),(R (R Z5371 u32 32) u96 96),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1786 u36 36),Z6455,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R Z7746 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3699⟩,⟨⟨(R u15 Z765 15),(R (R Z5605 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6789,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z2995,(R (R (R Z4078 u32 32) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4855 u32 32) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1273,(R Z5845 u106 106),Z1273,Z1273⟩,⟨Z2342,(R Z7127 u94 94),Z2342,Z2342⟩,(R u63 Z3247 63)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z5051 u76 76),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1447,(R (R Z6184 u18 18) u82 82),Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩,⟨⟨Z671,Z5404,Z671,Z671⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6568,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u63 Z2814 63),Z3762⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5719 u32 32) u96 96) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2125,Z6891,Z2125,Z2125⟩,(R u127 Z3051 127),(R (R Z4326 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4537 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1065,(R (R Z5741 u32 32) u96 96),Z1065,Z1065⟩,⟨(R u44 Z2151 44),Z6972,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3118 u108 108)⟩,⟨⟨Z263,(R Z4920 u76 76),Z263,Z263⟩,⟨Z1324,Z5991,Z1324,Z1324⟩,⟨Z2363,(R (R Z7179 u18 18) u82 82),Z2363,Z2363⟩,(R u63 Z3269 63)⟩,⟨⟨Z478,(R Z5157 u102 102),Z478,Z478⟩,⟨Z1517,(R (R Z6219 u18 18) u82 82),Z1517,Z1517⟩,⟨(R u49 Z2598 49),Z7644,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3604⟩,⟨⟨(R Z721 u94 94),Z5505,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1923,Z6670,Z1923,Z1923⟩,(R u104 Z2891 104),Z3843⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4662 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),(R Z5795 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z7012,Z2241,Z2241⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z302 15),(R Z4975 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1377,Z6088,Z1377,Z1377⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z7226 u18 18) u82 82),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3327⟩,⟨⟨(R u79 Z550 79),(R (R Z5316 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6263,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2668 u36 36),(R (R Z7695 u94 94) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3665⟩,⟨⟨(R u79 Z748 79),(R Z5558 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2006 104),(R (R Z6748 u18 18) u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u113 Z2953 113),Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4790 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z5819 u106 106),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2316,(R (R Z7052 u18 18) u82 82),Z2316,Z2316⟩,(R (R Z3225 u94 94) u118 118)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5026 u76 76) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1404,Z6148,Z1404,Z1404⟩,⟨(R u49 Z2511 49),(R (R (R (R Z7246 u18 18) u82 82) u94 94) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3434⟩,⟨⟨(R u15 Z622 15),(R Z5384 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1796 100),Z6482,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),Z7758,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3725⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5649,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6827 u118 118),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,Z3006,(R (R Z4148 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4870 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1285,(R Z5849 u106 106),Z1285,Z1285⟩,⟨Z2347,(R Z7135 u118 118),Z2347,Z2347⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5077 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1473,(R (R Z6188 u18 18) u82 82),Z1473,Z1473⟩,⟨(R u113 Z2537 113),(R (R Z7287 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3521⟩,⟨⟨Z691,Z5412,Z691,Z691⟩,⟨Z1873,Z6587,Z1873,Z1873⟩,(R u127 Z2837 127),Z3773⟩,⟨⟨(R u20 Z978 20),(R (R (R Z5723 u32 32) u96 96) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2134 u106 106),(R Z6899 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3062 127),(R (R Z4426 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25978 ok25978)
