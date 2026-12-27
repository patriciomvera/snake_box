import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36276 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 1098997065461956616) (lf 90117)) (node (lf 352291) (lf 927848737836482614) (lf 8117396148228301717546) (lf 352291)) (node (lf 118211393151111) (lf 7600923341861002149928) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274537) (lf 122605479460884) (lf 7047274537) (lf 7047274537))) (node (node (lf 79174032212100) (lf 3277117) (lf 909834881834975244) (lf 79174032212100)) (node (lf 7315234859) (lf 9150341744470226436112) (lf 118759604682808) (lf 7315234859)) (node (lf 7583965201) (lf 9298239971626505338924) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946281) (lf 101161445752888) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 3211625) (lf 972880883537641492) (lf 14161191059)) (node (lf 65424767508503) (lf 864783491727163416) (lf 9002956972751445442630) (lf 65424767508503)) (node (lf 9002984002601856041108) (lf 8855301948771138011194) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 120952655151184) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 10939531288) (lf 1062950674377408548) (lf 15944730714125)) (node (lf 68723839311931) (lf 8043555121041219354652) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 1004403881100640264) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792886373586534460) (lf 747672307484622856) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335431) (lf 3375385) (lf 91262015537164) (lf 1335431)) (node (lf 11342766215) (lf 113260637192270) (lf 118758664962090) (lf 11342766215)) (node (lf 7047094281) (lf 1116985074618466344) (lf 7047094281) (lf 7047094281)) (node (lf 16040960235) (lf 111057050353700) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3162443) (lf 6979977228) (lf 15944059559947)) (node (lf 130304812884139) (lf 113259361976336) (lf 9002902924058358759484) (lf 130304812884139)) (node (lf 118211795902611) (lf 113262583201856) (lf 118211795902611) (lf 118211795902611)) (node (lf 17181843692) (lf 122608700489796) (lf 17181843692) (lf 17181843692))) (node (node (lf 10182981046450943836164) (lf 3424633) (lf 891794097059708948) (lf 10182981046450943836164)) (node (lf 1515577) (lf 1135001672419213336) (lf 990902975675990090) (lf 1515577)) (node (lf 9076798002144061571222) (lf 9298239982621621616704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926621122665) (lf 1098993765584724050) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121508719730843) (lf 11275624488) (lf 909835981346619428) (lf 121508719730843)) (node (lf 139101174472877) (lf 8855256896282189807644) (lf 139101174472877) (lf 139101174472877)) (node (lf 843877) (lf 1004423672310235144) (lf 843877) (lf 843877)) (node (lf 139104127525053) (lf 6567806576947399835656) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10000343173) (lf 3260709) (lf 1062940778772611084) (lf 10000343173)) (node (lf 57727112241161) (lf 1135026965952036954) (lf 97863514849330) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 7822239236948668891180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 134155384815652) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892722831) (lf 3277139) (lf 828743699055018004) (lf 13892722831)) (node (lf 3020234769) (lf 864770299735310352) (lf 8117459212916736180292) (lf 3020234769)) (node (lf 51132995624981) (lf 136353669906516) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 122608834707526) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 3473791) (lf 118757188763668) (lf 5838921751)) (node (lf 136902151184553) (lf 102261024309272) (lf 134148204068944) (lf 136902151184553)) (node (lf 121510733439179) (lf 9298140914424935563348) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284664) (lf 129749620686943) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778267) (lf 94568939520044) (lf 129749620490276) (lf 778267)) (node (lf 141300197728441) (lf 9150566931048665137180) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 6375997452) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 7231970428395444469768) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355835527) (lf 3309873) (lf 101160438923276) (lf 13355835527)) (node (lf 12349415560) (lf 1134986279256260624) (lf 9002893914660080746552) (lf 12349415560)) (node (lf 100949364644900102929432590) (lf 9150512896649229615148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484269) (lf 1099000916034355242) (lf 16980484269) (lf 16980484269))) (node (node (lf 82209907356971112272592904) (lf 3277149) (lf 9002776801278559600660) (lf 82209907356971112272592904)) (node (lf 63225878470707) (lf 1080943082923098128) (lf 990910678431400004) (lf 63225878470707)) (node (lf 134704470319301) (lf 8855274924974350483510) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641320661) (lf 945866978798223434) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 1080953530431176720) (lf 93463857414180) (lf 1269787)) (node (lf 103916399648939) (lf 138546787385368) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 1135039055815114848) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 990866690986311688) (lf 16846250203) (lf 16846250203))) (node (node (lf 2214830105) (lf 14362001475) (lf 801731998506172454) (lf 2214830105)) (node (lf 1613893) (lf 9297933724652820332584) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1004400583371014164) (lf 6778560549) (lf 6778560549)) (node (lf 8658034785) (lf 891787499989942280) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 90119) (lf 3326211) (lf 81366276538380) (lf 90119)) (node (lf 1466531) (lf 1135014320695902262) (lf 882798990822244394) (lf 1466531)) (node (lf 1035941177349128326) (lf 8855301938875533361192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 1099000914557960212) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 92368641532036) (lf 3440961) (lf 107759119400972) (lf 92368641532036)) (node (lf 59927477723179) (lf 7084324422609508073488) (lf 9003002001051137835064) (lf 59927477723179)) (node (lf 50033618231379) (lf 116560447045686) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186217) (lf 122607895380024) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161240211) (lf 3309933) (lf 9002857866071852417044) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 92365419511832) (lf 945866977925791818) (lf 93696104730988573316399126)) (node (lf 12617996332616565440534) (lf 9298239979323086733370) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130791) (lf 129749620613200) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521677) (lf 878296495806578716) (lf 118759872757796) (lf 51129505521677)) (node (lf 68723839311917) (lf 9297933718055750565916) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 891787499385962504) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 882780298319003656) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597587) (lf 3375389) (lf 107756703219724) (lf 1597587)) (node (lf 12282290311) (lf 1135020368882270286) (lf 1062968270724628522) (lf 12282290311)) (node (lf 1663051) (lf 102266124582956) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 115454224359460) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652990688889487364) (lf 3293515) (lf 990907372917112844) (lf 9887652990688889487364)) (node (lf 129754989961386) (lf 9664462864) (lf 990895278289190972) (lf 129754989961386)) (node (lf 133605361377491) (lf 12885688384) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 122610043617348) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771907383428) (lf 3539321) (lf 9002920916466635718676) (lf 85771907383428)) (node (lf 31339772715033) (lf 13825064984) (lf 990907372917112912) (lf 31339772715033)) (node (lf 136354006221012) (lf 8855401038958056620110) (lf 136354006221012) (lf 136354006221012)) (node (lf 13872528070710259515448) (lf 14496366687) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 846764701413228692) (lf 878307491728326696) (lf 990900775847247908) (lf 846764701413228692)) (node (lf 1135012671898730668) (lf 8855301932278463594524) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 942183) (lf 1062972116733624328) (lf 942183) (lf 942183)) (node (lf 9445872513899808129212) (lf 7453250292487068925960) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1105927) (lf 3211559) (lf 909820588183601164) (lf 1105927)) (node (lf 57728185999397) (lf 138549404860512) (lf 9003074055346641010738) (lf 57728185999397)) (node (lf 15906611397) (lf 9150404810258172526636) (lf 15906611397) (lf 15906611397)) (node (lf 16980484331) (lf 1004413778718703654) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706439) (lf 3359063) (lf 909808493555646484) (lf 13892706439)) (node (lf 7583670289) (lf 8043708236831480463376) (lf 972888583340376132) (lf 7583670289)) (node (lf 64327672045637) (lf 138552827412566) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 990900776048754758) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 10939924496) (lf 9003001981259928535060) (lf 14429642887)) (node (lf 136352328261800) (lf 105559559241752) (lf 1098997070428012626) (lf 136352328261800)) (node (lf 138003407855819) (lf 9298239993616737894484) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410180837560) (lf 1099008059235991647) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1319067) (lf 12214255651) (lf 115455700910116) (lf 1319067)) (node (lf 1153027620096901280) (lf 1134992876326617116) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1597603) (lf 14496292876) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 8117414143935113560072) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1122313) (lf 3309875) (lf 101162049536012) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 6862891436130552741904) (lf 909828285167910968) (lf 90068884532266470469812234)) (node (lf 1071978770998051014) (lf 9298113870836938735660) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211047) (lf 97862910869554) (lf 7584211047) (lf 7584211047))) (node (node (lf 10738606222) (lf 3375457) (lf 7453313349478921994260) (lf 10738606222)) (node (lf 133603213631667) (lf 756690501989793816) (lf 990899677141106756) (lf 133603213631667)) (node (lf 134705007239381) (lf 8855301946572114755638) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905641205973) (lf 990902975072010314) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6107389979) (lf 94568939094040) (lf 1062942977795899428) (lf 6107389979)) (node (lf 138001394393259) (lf 92369446043676) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 122610311200831) (lf 68725718556701) (lf 68725718556701)) (node (lf 2072701) (lf 666607514057605128) (lf 2072701) (lf 2072701))) (node (node (lf 2214797329) (lf 1335392) (lf 882796791798988838) (lf 2214797329)) (node (lf 15369543813) (lf 116559507521576) (lf 15369543813) (lf 15369543813)) (node (lf 134156258156740) (lf 1004411578487455764) (lf 134156258156740) (lf 134156258156740)) (node (lf 8657838145) (lf 8117477194329896861704) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260685) (lf 909808493555515404) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 102265520914490) (lf 891806190077001770) (lf 10773348921001831055364)) (node (lf 7047012421) (lf 8855364989270316662824) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 101159298072612) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3178821) (lf 1062958370958917644) (lf 5033271307)) (node (lf 7315234853) (lf 8043555114444149587984) (lf 7748515319844572790844) (lf 7315234853)) (node (lf 50033618214931) (lf 138550679928886) (lf 50033618214931) (lf 50033618214931)) (node (lf 8657969257) (lf 1004423675799896124) (lf 8657969257) (lf 8657969257))) (node (node (lf 15944596496403) (lf 3457393) (lf 972885281584218132) (lf 15944596496403)) (node (lf 135802102669479) (lf 864785690750451736) (lf 1062960569982255178) (lf 135802102669479)) (node (lf 119311441748119) (lf 954868680561950784) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 118761349439570) (lf 16577880247) (lf 16577880247))) (node (node (lf 51131384569869) (lf 981891931620196380) (lf 891820483057057828) (lf 51131384569869)) (node (lf 11658900736126696652828) (lf 116558702215196) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1827035) (lf 74773166686216) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 945830694041714696) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 115454224138252) (lf 1409359877)) (node (lf 1384489) (lf 1080980471888609364) (lf 972878686527619122) (lf 1384489)) (node (lf 12175328513094792527882) (lf 117659287601196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941613) (lf 14967046180) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3457359) (lf 14496366604) (lf 1171471)) (node (lf 16040419471) (lf 7084369458605781860368) (lf 9002956967253887303740) (lf 16040419471)) (node (lf 8929206034056162730178) (lf 116562057658446) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255332435) (lf 122608700686404) (lf 8255332435) (lf 8255332435))) (node (node (lf 954848892909928580) (lf 3391869) (lf 81370840432660) (lf 954848892909928580)) (node (lf 66524816023593) (lf 786456) (lf 120960775323728) (lf 66524816023593)) (node (lf 16644776150) (lf 1117005965339394126) (lf 16644776150) (lf 16644776150)) (node (lf 136905775554777) (lf 134154915053663) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 990895282651873428) (lf 878301994438541356) (lf 945866977925742628) (lf 990895282651873428)) (node (lf 532543) (lf 8043735265026314502172) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 14965571596) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 8707628889501600137224) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 93465468026892) (lf 4764852231)) (node (lf 7046766601) (lf 702640708586242064) (lf 9002857885863061717048) (lf 7046766601)) (node (lf 15839494346) (lf 7896071249239915102252) (lf 15839494346) (lf 15839494346)) (node (lf 16175177957) (lf 122610043371558) (lf 16175177957) (lf 16175177957))) (node (node (lf 44531361898509) (lf 3359067) (lf 990873288056274964) (lf 44531361898509)) (node (lf 7583834129) (lf 8043735258429244735504) (lf 990899676335702084) (lf 7583834129)) (node (lf 12544200348022960848916) (lf 138553095848026) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727597867093) (lf 1062958370959122502) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759301653) (lf 878304191582781456) (lf 828753594659684388) (lf 31337759301653)) (node (lf 32439015923739) (lf 1117005965339246616) (lf 120960775422044) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 1135024762163822678) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 765686706262343688) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269911) (lf 12885426211) (lf 129756868476964) (lf 1269911)) (node (lf 565315) (lf 6715389554328785485864) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 6980100108) (lf 7852597349) (lf 7852597349)) (node (lf 1958111) (lf 882780299124572168) (lf 1958111) (lf 1958111)))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 891816085010481164) (lf 22541666230281)) (node (lf 102815948431499) (lf 6346436645261274316816) (lf 118759604486200) (lf 102815948431499)) (node (lf 6510223439) (lf 981879283209945132) (lf 6510223439) (lf 6510223439)) (node (lf 16175194319) (lf 1004423675128807474) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3490145) (lf 8117396136133673811988) (lf 3422724115)) (node (lf 1089973376620322978) (lf 864776894657298456) (lf 7748542346939895201862) (lf 1089973376620322978)) (node (lf 134704738771093) (lf 8855364996966898057270) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135043461982863572) (lf 1062960569982378058) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14698127515) (lf 107214597963800) (lf 882806686598234148) (lf 14698127515)) (node (lf 846779546229620890) (lf 8043537106642709839900) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12839492372788973043740) (lf 666607518017028104) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70926889492573) (lf 7231790284410349322248) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6509830161) (lf 16107044931) (lf 118758396526630) (lf 6509830161)) (node (lf 6912860231) (lf 131952670539816) (lf 6912860231) (lf 6912860231)) (node (lf 6912794663) (lf 122605479264276) (lf 6912794663) (lf 6912794663)) (node (lf 17249018097) (lf 990866690986868744) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 990873288056143884) (lf 1335429)) (node (lf 10847144912192706764834) (lf 1080971125838446656) (lf 7748542331546732412970) (lf 10847144912192706764834)) (node (lf 7047012361) (lf 9298113868637915480104) (lf 7047012361) (lf 7047012361)) (node (lf 7315742763) (lf 107758515421220) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3342661) (lf 1098989367538040844) (lf 11476787339)) (node (lf 33538124849165) (lf 9297933711458680799248) (lf 9002893916859104002108) (lf 33538124849165)) (node (lf 102158438020455122562727954) (lf 12483035194) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541484) (lf 909834883244310596) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182728842672787832836) (lf 3309941) (lf 7453376399873705295892) (lf 10182728842672787832836)) (node (lf 1107986675685277862) (lf 981879282806915096) (lf 9002956974950468698186) (lf 1107986675685277862)) (node (lf 135804116164807) (lf 8855419045659984740416) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 115455701016658) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85837127663781805736280076) (lf 1135014318951071772) (lf 990899676335603748) (lf 85837127663781805736280076)) (node (lf 103916399599773) (lf 131951865233436) (lf 103916399599773) (lf 103916399599773)) (node (lf 12986944728738600452128) (lf 118756383383560) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141304224522429) (lf 1062924286098178056) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 129749620129804) (lf 4630618117)) (node (lf 3825541159) (lf 1135024766928781398) (lf 891810588123512882) (lf 3825541159)) (node (lf 15772278987) (lf 136350985551916) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314408036) (lf 14966128676) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723143) (lf 3293521) (lf 129749620686860) (lf 5301723143)) (node (lf 15973302414) (lf 7084387473004291375120) (lf 1062952873401057340) (lf 15973302414)) (node (lf 8929206034056095482002) (lf 117661971955796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1099000917779185732) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910023) (lf 3359103) (lf 8117513229723985657876) (lf 1677910023)) (node (lf 11511308769138242289688) (lf 864791188308672536) (lf 120953259130960) (lf 11511308769138242289688)) (node (lf 51133398278171) (lf 963886874932985940) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956283577) (lf 1062970465587028060) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270351) (lf 927848737165393964) (lf 115454224498724) (lf 270351)) (node (lf 4362575929) (lf 9298113862040845713436) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 122608700391436) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 972878683709046792) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10134560903) (lf 3326251) (lf 1098976173398310924) (lf 10134560903)) (node (lf 12349415590) (lf 819734300642705424) (lf 972885284000137272) (lf 12349415590)) (node (lf 44535523139655) (lf 9298023798844391161900) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177901) (lf 1004410480452206634) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 3539291) (lf 9002758786880050085908) (lf 2214731789)) (node (lf 1369155863667081232) (lf 8855401004873196158992) (lf 972892981386952772) (lf 1369155863667081232)) (node (lf 119311307530389) (lf 136355548954736) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724918087124272316500) (lf 1099000917913403462) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330428900450345598996) (lf 963877532305375248) (lf 1062940778772611108) (lf 10330428900450345598996)) (node (lf 94905178124558541550665770) (lf 1117012562409111576) (lf 1062970465587101788) (lf 94905178124558541550665770)) (node (lf 68725987057755) (lf 1135026961187078234) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 909801896485683208) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826967) (lf 13825064995) (lf 129749620686884) (lf 1826967)) (node (lf 1614019) (lf 8043555127638289121320) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 134155384815628) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 9002893888271801679880) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 118759872757772) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 7600815242275805528080) (lf 972892980581646392) (lf 1417261)) (node (lf 53331750412305) (lf 1080958476085887020) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 882806688410271800) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 3228003) (lf 7231970434992514236436) (lf 5570453523)) (node (lf 1499191) (lf 1116978477548142616) (lf 990900775847329862) (lf 1499191)) (node (lf 134704470204565) (lf 1080963973644025910) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 115455096930384) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 113262784528408) (lf 945857082320945188) (lf 14698111115)) (node (lf 1126002723126591642) (lf 9297915703657241051164) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353243) (lf 1004393985495842824) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 7748299118475156291592) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12953329809) (lf 16643981379) (lf 1098969576328790054) (lf 12953329809)) (node (lf 47834057990151) (lf 819747497601056808) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 122610043224084) (lf 16577781927) (lf 16577781927)) (node (lf 3162371) (lf 8117513223126915891208) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 9003001974662858768392) (lf 155653)) (node (lf 417827) (lf 981891933365026870) (lf 846770193803214890) (lf 417827)) (node (lf 127008023044231) (lf 7822284270745919422504) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642341) (lf 1062930883168428052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 756683911430455428) (lf 3350935) (lf 107757508788236) (lf 756683911430455428)) (node (lf 33538124898341) (lf 9297915697060171284496) (lf 1062968271664152632) (lf 33538124898341)) (node (lf 62128917192721) (lf 9298276000423524368428) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211053) (lf 122607895183416) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013723795) (lf 3178861) (lf 8117414150532183326740) (lf 12013723795)) (node (lf 30239992635415) (lf 927833887449874456) (lf 990910678565617734) (lf 30239992635415)) (node (lf 9003002017000365523092) (lf 927843784262795322) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 122610311200848) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537051025429) (lf 13087014936) (lf 882808885621522468) (lf 33537051025429)) (node (lf 33539064438813) (lf 774704904257503260) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353181) (lf 1004406080123928584) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 765686706262540296) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597575) (lf 3408153) (lf 93461307228172) (lf 1597575)) (node (lf 15503532199) (lf 113262784675918) (lf 990885382684540970) (lf 15503532199)) (node (lf 1477224662940811272) (lf 1134999473396383784) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16846266603) (lf 122609103093796) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559941) (lf 3195211) (lf 129749620490252) (lf 15944059559941)) (node (lf 12617883818) (lf 116557896908816) (lf 909830484191166524) (lf 12617883818)) (node (lf 133605361361107) (lf 116561118134336) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 945863680263340100) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046451145187332) (lf 3449251) (lf 9002902902068126203924) (lf 10182981046451145187332)) (node (lf 35737953558569) (lf 12214255640) (lf 9003002010946742485066) (lf 35737953558569)) (node (lf 9076798002144061472918) (lf 8043735292514105196622) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122617) (lf 1099000918718709842) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 103914654638229) (lf 11274838056) (lf 108857020432420) (lf 103914654638229)) (node (lf 139101174472861) (lf 9150404801462079504412) (lf 139101174472861) (lf 139101174472861)) (node (lf 876645) (lf 74773770788872) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 6936741458422261956616) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 828755793682972684) (lf 13221568645)) (node (lf 3825541157) (lf 131952334995552) (lf 1062947375842721842) (lf 3825541157)) (node (lf 14832722117) (lf 7896026213243641315372) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091627) (lf 1004400584578973734) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171595) (lf 3293523) (lf 846758097832935444) (lf 1171595)) (node (lf 7583670313) (lf 8855301925681393827856) (lf 891820485338775620) (lf 7583670313)) (node (lf 64327135158341) (lf 138552693194836) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 945864779774967878) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159251) (lf 3506559) (lf 1062968269248233492) (lf 12282159251)) (node (lf 105565532897448) (lf 1080966172666970136) (lf 1099008059235991632) (lf 105565532897448)) (node (lf 138003542139091) (lf 1080980466318442580) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812229816) (lf 129757338239080) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 188431) (lf 107213927219244) (lf 134148203872292) (lf 188431)) (node (lf 141300197728417) (lf 9298140883638609985564) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925315) (lf 14965932044) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 7305757404690416893960) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 945857082320945164) (lf 11208417415)) (node (lf 1400875) (lf 6198808649475800924176) (lf 891813886658396216) (lf 1400875)) (node (lf 131405532717255) (lf 8043735273822407524396) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368016167084) (lf 882803389875388466) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87970662170760) (lf 3293533) (lf 6936804515414115024916) (lf 87970662170760)) (node (lf 11289920813158002606098) (lf 1116971880478933008) (lf 118760409989188) (lf 11289920813158002606098)) (node (lf 117112149942421) (lf 7600923349557583544374) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 1004418179181199434) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946378259) (lf 1135014318145765392) (lf 945849385739436068) (lf 1946378259)) (node (lf 103916399648923) (lf 1117024657037197336) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 1135043453861691488) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846250171) (lf 74773770108936) (lf 16846250171) (lf 16846250171))) (node (node (lf 2214830097) (lf 14362894422) (lf 828753596270444582) (lf 2214830097)) (node (lf 11953940565910645915652) (lf 100066832859176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443613413) (lf 1004406080929234964) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 9002902895471056437256) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 828743699054886924) (lf 155655)) (node (lf 10773096719422698307588) (lf 927848738104918074) (lf 882798992432857130) (lf 10773096719422698307588)) (node (lf 1035945575395639430) (lf 9150449844055423057960) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161833) (lf 122606686879780) (lf 7584161833) (lf 7584161833))) (node (node (lf 1138699) (lf 3506497) (lf 1062957271447273484) (lf 1138699)) (node (lf 59926403964941) (lf 7600833256674315042832) (lf 1062950674377801784) (lf 59926403964941)) (node (lf 63227757764691) (lf 12214599734) (lf 63227757764691) (lf 63227757764691)) (node (lf 62129722695761) (lf 1099000916973879352) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 3342701) (lf 7305793440084505690132) (lf 14161436819)) (node (lf 101717107957927) (lf 1080956277062172696) (lf 118760812445770) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 927847082797678656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 134148203872319) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537050976269) (lf 13087506460) (lf 990895278289027108) (lf 33537050976269)) (node (lf 68723839311901) (lf 100066027552796) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 1004411577682149384) (lf 778331) (lf 778331)) (node (lf 139105067180221) (lf 891787497707962376) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 108856349065228) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 981901280086278228) (lf 990885383489945642) (lf 15503646887)) (node (lf 58829979607051) (lf 105564659515436) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 115455096930340) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652997286160605194) (lf 3342667) (lf 115455700910092) (lf 9887652997286160605194)) (node (lf 15839232173) (lf 131951059927056) (lf 103361072988220) (lf 15839232173)) (node (lf 120410953375891) (lf 131954281152576) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 990899676537126980) (lf 7852679219) (lf 7852679219))) (node (node (lf 954848892909928580) (lf 3187075) (lf 945837291111841812) (lf 954848892909928580)) (node (lf 66524279136297) (lf 14227767320) (lf 115455700910160) (lf 66524279136297)) (node (lf 14564376788) (lf 981897974907617358) (lf 14564376788) (lf 14564376788)) (node (lf 13872496543863466164280) (lf 14967046248) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 990879889489084564) (lf 11543085091) (lf 108858631045156) (lf 990879889489084564)) (node (lf 1135012671898730652) (lf 8043708243428550230044) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 1098953083654496264) (lf 942187) (lf 942187)) (node (lf 9335178535360133824700) (lf 7748398197666958622728) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 93463857414156) (lf 2617319431)) (node (lf 57727112224777) (lf 138551552344160) (lf 7231970454783723536440) (lf 57727112224777)) (node (lf 129757137682628) (lf 9297978762848117375020) (lf 129757137682628) (lf 129757137682628)) (node (lf 139104127639725) (lf 91264834330662) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1695887) (lf 3408215) (lf 81369229459476) (lf 1695887)) (node (lf 4362412049) (lf 927820694518611984) (lf 8117477227315245695044) (lf 4362412049)) (node (lf 51132995510293) (lf 14630518874) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 1004423676470984774) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 9664225296) (lf 1062930883168501780) (lf 14429905047)) (node (lf 1531963) (lf 1080969471201902616) (lf 990907373722501202) (lf 1531963)) (node (lf 9224371956933029675210) (lf 9298276022413756923988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 1099008066416705644) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319063) (lf 12214362166) (lf 1098993765584617508) (lf 1319063)) (node (lf 140750441906336) (lf 9298239962830412316700) (lf 140750441906336) (lf 140750441906336)) (node (lf 8929278100447367282850) (lf 14967046156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 846751503716155400) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13745036271623) (lf 3326259) (lf 1062950674377408524) (lf 13745036271623)) (node (lf 12550774955) (lf 7084252365015470014480) (lf 972888582535069752) (lf 12550774955)) (node (lf 1071978770998050958) (lf 963864884700430380) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211023) (lf 1004418177570586674) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 3408225) (lf 828743700665794580) (lf 1204243)) (node (lf 133602945163411) (lf 774704900767711256) (lf 9003002007648207601732) (lf 133602945163411)) (node (lf 121510599237781) (lf 9150449851752004452406) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664461525) (lf 1004423676739420234) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537361555) (lf 107213926793240) (lf 97861903990820) (lf 10537361555)) (node (lf 102816351084699) (lf 7084306414808068325404) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861204) (lf 14966128703) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727732084845) (lf 6272559592575707807752) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 4362346521) (lf 786499) (lf 972885282792177702) (lf 4362346521)) (node (lf 1026937276495052932) (lf 117659019165736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 909808494965243924) (lf 7986815079) (lf 7986815079)) (node (lf 17249050873) (lf 9002920909869565952008) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 81369229328396) (lf 1106053)) (node (lf 10773348923200854310916) (lf 107214866743354) (lf 891806191687614506) (lf 10773348923200854310916)) (node (lf 4765294601) (lf 8043735271623384268840) (lf 4765294601) (lf 4765294601)) (node (lf 7449976939) (lf 122607894986788) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 3227973) (lf 111056043720716) (lf 2885804043)) (node (lf 4094009357) (lf 774698307187736592) (lf 972885284268572732) (lf 4094009357)) (node (lf 102158438020456222141603906) (lf 105565599039546) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584161873) (lf 103361073111100) (lf 7584161873) (lf 7584161873))) (node (node (lf 46730922074131) (lf 3482023) (lf 8117450179329202356244) (lf 46730922074131)) (node (lf 100617327796375) (lf 927836086473162776) (lf 1098989367538090058) (lf 100617327796375)) (node (lf 135804250415303) (lf 8855392024062220468288) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 122610043732050) (lf 16577781975) (lf 16577781975))) (node (node (lf 85835946946058649289785356) (lf 89620667432988) (lf 107757508788260) (lf 85835946946058649289785356)) (node (lf 106115557187757) (lf 117658213859356) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827031) (lf 122604673957896) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 118756382900232) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 14495809548) (lf 2483101701)) (node (lf 2751782949) (lf 1135023667417153620) (lf 882803388868755506) (lf 2751782949)) (node (lf 12175328519691862294538) (lf 119858310889516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727060930667) (lf 120952655151140) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140973575) (lf 3490127) (lf 129756868476940) (lf 1140973575)) (node (lf 16040386703) (lf 819734303461523472) (lf 990910677894529084) (lf 16040386703)) (node (lf 8043744303020015894674) (lf 13825212494) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332403) (lf 1062957271447494724) (lf 8255332403) (lf 8255332403))) (node (node (lf 116558702747780) (lf 3416479) (lf 1062930883168305172) (lf 116558702747780)) (node (lf 66524816023577) (lf 16107044888) (lf 14496366672) (lf 66524816023577)) (node (lf 16644776148) (lf 1135020364117311566) (lf 16644776148) (lf 16644776148)) (node (lf 136905775554745) (lf 134155385634932) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990895282853224596) (lf 878304193461829676) (lf 118760812396580) (lf 990895282853224596)) (node (lf 516155) (lf 954848889352650780) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 93464864047116) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 7231952413996934955016) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764917767) (lf 3195179) (lf 1062942977795899404) (lf 4764917767)) (node (lf 57728185999369) (lf 756683904919994384) (lf 7305793459875714990136) (lf 57728185999369)) (node (lf 129757137682628) (lf 864785692898099244) (lf 129757137682628) (lf 129757137682628)) (node (lf 132507057823917) (lf 1004423674323501094) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140973577) (lf 3391835) (lf 81370840072212) (lf 1140973577)) (node (lf 1369129474045837328) (lf 954842292282884112) (lf 107759119499332) (lf 1369129474045837328)) (node (lf 121510599237843) (lf 16107044960) (lf 121510599237843) (lf 121510599237843)) (node (lf 112434676557187077582389332) (lf 1062972120894373958) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 31337759285257) (lf 927831143100301328) (lf 91264834125860) (lf 31337759285257)) (node (lf 67623924949035) (lf 981901273039798296) (lf 1098999269853921372) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 9150666042126304673878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 828737101985054728) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269903) (lf 12886237248) (lf 134154915053604) (lf 1269903)) (node (lf 581699) (lf 7084324435803647606824) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 14966128652) (lf 7047258181) (lf 7047258181)) (node (lf 1153058960071049438) (lf 972885280778911752) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1677860873) (lf 3522871) (lf 909830483788398604) (lf 1677860873)) (node (lf 12550758539) (lf 92368640737296) (lf 990893079265935416) (lf 12550758539)) (node (lf 7583965263) (lf 8855419034664868462636) (lf 7583965263) (lf 7583965263)) (node (lf 1974511) (lf 97863514972210) (lf 1974511) (lf 1974511))) (node (node (lf 5570207763) (lf 3514795) (lf 828743702276407316) (lf 5570207763)) (node (lf 1089971177395601554) (lf 981870486713761816) (lf 972888583474593862) (lf 1089971177395601554)) (node (lf 134705007206597) (lf 9150512902146787754038) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 1098989367538040895) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12550627475) (lf 107214866432024) (lf 891813885987192868) (lf 12550627475)) (node (lf 1126003273486450858) (lf 756690505747988508) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832853205) (lf 1004384089891045384) (lf 14832853205) (lf 14832853205)) (node (lf 68727329366109) (lf 7305577260705321746440) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6510092321) (lf 16107724912) (lf 990883183661285414) (lf 6510092321)) (node (lf 5302181895) (lf 136350717116456) (lf 5302181895) (lf 5302181895)) (node (lf 16040911047) (lf 945837291984273428) (lf 16040911047) (lf 16040911047)) (node (lf 17249018049) (lf 74773770665992) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 81370839941132) (lf 1597573)) (node (lf 10847144904496058220550) (lf 954876383787122766) (lf 972888581595545642) (lf 10847144904496058220550)) (node (lf 7047094341) (lf 981877084186689576) (lf 7047094341) (lf 7047094341)) (node (lf 7449960523) (lf 122608700391460) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476885643) (lf 3162439) (lf 115454224498700) (lf 11476885643)) (node (lf 59927477723173) (lf 100065222246416) (lf 891816085681651772) (lf 59927477723173)) (node (lf 102158438020456222074355730) (lf 131953878499386) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175186156) (lf 1004413780731969604) (lf 16175186156) (lf 16175186156))) (node (node (lf 83418980732527781374738436) (lf 3342709) (lf 891794095449096212) (lf 83418980732527781374738436)) (node (lf 1107986675685277846) (lf 94564442800152) (lf 990910678834053194) (lf 1107986675685277846)) (node (lf 118211661586583) (lf 1080969471202164800) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 122609640210514) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663780156267462668) (lf 774711505823563816) (lf 107759119400996) (lf 85837127663780156267462668)) (node (lf 139100906021037) (lf 136349911810076) (lf 139100906021037) (lf 139100906021037)) (node (lf 12987084341976450695200) (lf 122610043125768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527069) (lf 1098953083654012936) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 134148203511820) (lf 2483200005)) (node (lf 2751782921) (lf 119857706958938) (lf 909824986633027634) (lf 2751782921)) (node (lf 13893197963) (lf 138550008840236) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 129749620613156) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956875) (lf 3162451) (lf 134148204068876) (lf 9731956875)) (node (lf 15973269646) (lf 837748701971038224) (lf 891820483728162884) (lf 15973269646)) (node (lf 1744981) (lf 119860995244116) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 909835982755938374) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691192343) (lf 3383707) (lf 945837292588253204) (lf 3691192343)) (node (lf 106115288719529) (lf 927841584031383576) (lf 1062970465587003472) (lf 106115288719529)) (node (lf 67626072694859) (lf 8855401042256591503444) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641107641) (lf 1062972122370768988) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 778273) (lf 954870334929666092) (lf 14496170020) (lf 778273)) (node (lf 8657575997) (lf 8043744272225569259548) (lf 8657575997) (lf 8657575997)) (node (lf 1990887) (lf 108858027065356) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 8117396129536604045320) (lf 974959) (lf 974959)))) (node (node (node (lf 11208302727) (lf 3178801) (lf 846777889042399244) (lf 11208302727)) (node (lf 11342758024) (lf 864770297587499024) (lf 8117450199120411656248) (lf 11342758024)) (node (lf 61028331806795) (lf 7896134299634698403884) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980484325) (lf 122610043404330) (lf 16980484325) (lf 16980484325))) (node (node (lf 44532435656717) (lf 3178845) (lf 6789167512429386874900) (lf 44532435656717)) (node (lf 11216124835160998084624) (lf 981863890047156240) (lf 8117513256112264724548) (lf 11216124835160998084624)) (node (lf 121510330785989) (lf 138554572243056) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936101522781798484) (lf 111056043720767) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330428896601853558792) (lf 981891930814890000) (lf 828755793682972708) (lf 10330428896601853558792)) (node (lf 94905178124558541550665754) (lf 1135026961187029016) (lf 1098999263142936668) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 9298239996915272777818) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 74772159496200) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 13826023502) (lf 134148204068900) (lf 1826959)) (node (lf 1630403) (lf 774711501327269928) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 81370236092436) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 891787498379329544) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 92918464454791) (lf 3391803) (lf 990895278289027084) (lf 92918464454791)) (node (lf 3020251173) (lf 7822176171160722800656) (lf 8117513249515194957880) (lf 3020251173)) (node (lf 62127843434513) (lf 1116987273641721900) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958119) (lf 1004410481391730744) (lf 1958119) (lf 1958119))) (node (node (lf 10134659219) (lf 3260771) (lf 7305757411287486660628) (lf 10134659219)) (node (lf 31339772796967) (lf 1134992876326060056) (lf 108858631127110) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 1116992771199860790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147507) (lf 122609640030288) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698373275) (lf 117658683621400) (lf 118759604289572) (lf 14698373275)) (node (lf 1548349) (lf 94568469331996) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 1004396184519131144) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 8117233999950018412552) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 105563922071696) (lf 16644595832) (lf 118758396723238) (lf 105563922071696)) (node (lf 56630687883271) (lf 7084387486198430908456) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 990873288258060308) (lf 15503777959) (lf 15503777959)) (node (lf 3187075) (lf 9002956938666584981512) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 1062924286098735112) (lf 286725)) (node (lf 1368227) (lf 107214598307894) (lf 7305793452179133595690) (lf 1368227)) (node (lf 1035945575865442498) (lf 7896071247040891846696) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032805) (lf 1062972117538930708) (lf 8121032805) (lf 8121032805))) (node (node (lf 92368171745412) (lf 3375425) (lf 118760409694220) (lf 92368171745412)) (node (lf 24741897609229) (lf 94567664025616) (lf 1098997068683182136) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 102266795671606) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856913489) (lf 122610043519032) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 3244397) (lf 846758100785922068) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 963862685005709336) (lf 118760544206918) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 954865382027067450) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 6980100176) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237069845) (lf 131954482479128) (lf 891816085010481188) (lf 51129237069845)) (node (lf 68723570860061) (lf 8855211860285916020764) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 882780300131205128) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067245789) (lf 828737101985251336) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1204363) (lf 3424537) (lf 101158828146700) (lf 1204363)) (node (lf 100616656707719) (lf 1080977171206242382) (lf 93465468338218) (lf 100616656707719)) (node (lf 1477237857751449608) (lf 9150666016837537234984) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 15906726091) (lf 6375997476) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740957921293) (lf 3244363) (lf 134148203872268) (lf 24740957921293)) (node (lf 129754989961386) (lf 117657408552976) (lf 945859281344397372) (lf 129754989961386)) (node (lf 120410819158163) (lf 117660629778496) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986913395) (lf 1004418178778546244) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670547) (lf 3473785) (lf 909808493958610964) (lf 117108525670547)) (node (lf 35737953558553) (lf 12482723864) (lf 1098989367538286666) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 954876377143345230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 120960775348316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719763613) (lf 13087604776) (lf 945864778902454308) (lf 121508719763613)) (node (lf 139100905906333) (lf 8855274910680699322396) (lf 139100905906333) (lf 139100905906333)) (node (lf 942181) (lf 122604674154504) (lf 942181) (lf 942181)) (node (lf 9445872513900345131196) (lf 7231889363602151653384) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 846770192460890124) (lf 13221666949)) (node (lf 2751766537) (lf 131954482479200) (lf 1098976173398556722) (lf 2751766537)) (node (lf 15906463941) (lf 819749696624312364) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 1004403883113906214) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706443) (lf 3342675) (lf 882786895388770324) (lf 13892706443)) (node (lf 4362444817) (lf 9150449830861283524624) (lf 9002902928456405270596) (lf 4362444817)) (node (lf 46734814781461) (lf 14362083414) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642899) (lf 3539327) (lf 1098997066267262996) (lf 14429642899)) (node (lf 136352328261814) (lf 927847081589604376) (lf 990910679370924114) (lf 136352328261814)) (node (lf 121510733439131) (lf 1117009263874277460) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521802424) (lf 134148204068959) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 778263) (lf 1080971124496269356) (lf 118761349333028) (lf 778263)) (node (lf 106115490054304) (lf 1080949679992864796) (lf 106115490054304) (lf 106115490054304)) (node (lf 1990851) (lf 115455096930316) (lf 1990851) (lf 1990851)) (node (lf 2105567) (lf 846751502105542664) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355901063) (lf 3195187) (lf 118759604289548) (lf 13355901063)) (node (lf 10994520700901422022666) (lf 6346382602065745772560) (lf 972886383511781432) (lf 10994520700901422022666)) (node (lf 113813078204559) (lf 954857685445673004) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 1004410480989077554) (lf 1957999) (lf 1957999))) (node (node (lf 87970662170760) (lf 3342685) (lf 7231952420594004721684) (lf 87970662170760)) (node (lf 11289920815357025861650) (lf 1134986279256850448) (lf 1062968272469459012) (lf 11289920815357025861650)) (node (lf 134704470319253) (lf 7896071254737473241142) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028069) (lf 118760812568650) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3959660571) (lf 107212852920344) (lf 118758664650788) (lf 3959660571)) (node (lf 138001394393267) (lf 1135039055815114776) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555767837) (lf 9298276037806919712880) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 1062924286097981448) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346525) (lf 14631329882) (lf 972878685722312742) (lf 4362346525)) (node (lf 15369674949) (lf 102265856147496) (lf 15369674949) (lf 15369674949)) (node (lf 15906676933) (lf 882786897200971796) (lf 15906676933) (lf 15906676933)) (node (lf 8657969249) (lf 909801896888844296) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 846758097832804364) (lf 155659)) (node (lf 10773348923201055662114) (lf 954870335869190202) (lf 8707746001783609655338) (lf 10773348923201055662114)) (node (lf 8486466157489704943750) (lf 9298023796645367906344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121032745) (lf 122606955348004) (lf 8121032745) (lf 8121032745))) (node (node (lf 1812045835) (lf 3522881) (lf 108857020432396) (lf 1812045835)) (node (lf 4094009381) (lf 7822194185559232315408) (lf 7305793462074738245692) (lf 4094009381)) (node (lf 63228026200147) (lf 131953610063926) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584194665) (lf 1004410481660166204) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 882786896194338836) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 11543085080) (lf 990902974870585418) (lf 135802102669491)) (node (lf 12618104422856248573974) (lf 8855365002464456196160) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 134148203995216) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129237020685) (lf 927848736091652124) (lf 103361072824356) (lf 51129237020685)) (node (lf 68723570745373) (lf 102265050841116) (lf 68723570745373) (lf 68723570745373)) (node (lf 778327) (lf 909801897895477256) (lf 778327) (lf 778327)) (node (lf 139105067049149) (lf 909801896485879816) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1089541) (lf 3490077) (lf 111055640756236) (lf 1089541)) (node (lf 15503515783) (lf 116559172075604) (lf 1062942977796407338) (lf 15503515783)) (node (lf 12175328519692063694914) (lf 113261241024556) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 122609640030244) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997285959254020) (lf 3359055) (lf 1098993765584617484) (lf 9887652997285959254020)) (node (lf 11476983951) (lf 136349106503696) (lf 1062952873400860732) (lf 11476983951)) (node (lf 133605092909203) (lf 136352327729216) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896979) (lf 1004423676336767044) (lf 7986896979) (lf 7986896979))) (node (node (lf 116558702747794) (lf 3219847) (lf 118757188567060) (lf 116558702747794)) (node (lf 66524279136281) (lf 14362001432) (lf 1062964968028782672) (lf 66524279136281)) (node (lf 136354006221012) (lf 9150566958536455831630) (lf 136354006221012) (lf 136354006221012)) (node (lf 13872528070710259417144) (lf 129756868477023) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8117414157133615939732) (lf 11543273516) (lf 1062958370958917668) (lf 8117414157133615939732)) (node (lf 1135011022429847708) (lf 927827291588378652) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 106994141370981130044981282) (lf 1099000913752653832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872510601273245884) (lf 8117333079141820743688) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 945849385739436044) (lf 4764803079)) (node (lf 3825541129) (lf 1117024662070427760) (lf 8117414170323392626744) (lf 3825541129)) (node (lf 14765605060) (lf 7600923344060025405484) (lf 14765605060) (lf 14765605060)) (node (lf 15906726061) (lf 122606687223846) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 3424599) (lf 945837291111481364) (lf 1187857)) (node (lf 7583834153) (lf 8855364976076177129488) (lf 9002920942854914785348) (lf 7583834153)) (node (lf 64327672045589) (lf 131956025983066) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867123) (lf 108858631249990) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 963870385950048390) (lf 13087408144) (lf 1098959680724336660) (lf 963870385950048390)) (node (lf 33539064487979) (lf 1116998268757737496) (lf 9003002015344788996178) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 981902372954128470) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 666607512983797768) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319055) (lf 13087719478) (lf 120960775323684) (lf 1319055)) (node (lf 140750441873568) (lf 9298275991627431346204) (lf 140750441873568) (lf 140750441873568)) (node (lf 1876069) (lf 120952655151116) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 8707709954294892953608) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1677795335) (lf 3359031) (lf 1098979471933243404) (lf 1677795335)) (node (lf 11611234443) (lf 7600761199080276983824) (lf 8117477220718175928376) (lf 11611234443)) (node (lf 1071978770998018190) (lf 9150548925446248644652) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194347) (lf 118759201955890) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 3440993) (lf 7748461254658811691028) (lf 1543675923)) (node (lf 133603213598867) (lf 10469212184) (lf 1062957271447568452) (lf 133603213598867)) (node (lf 134704738771141) (lf 9298023804341949300790) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618513108) (lf 111057654505546) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537361547) (lf 548888) (lf 1098976173398310948) (lf 10537361547)) (node (lf 138001260109995) (lf 7600815248872875294748) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839366271999406669852) (lf 74773166129160) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889558125) (lf 6789068426640514777096) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509830169) (lf 1597536) (lf 909818389563260966) (lf 6509830169)) (node (lf 1630279) (lf 119858042454056) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1004413777510744084) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 945830694042075144) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 945837291111350284) (lf 1138821)) (node (lf 1368103) (lf 1080971125435793466) (lf 8707755008982864412714) (lf 1368103)) (node (lf 7047094343) (lf 954855486422417448) (lf 7047094343) (lf 7047094343)) (node (lf 8255283307) (lf 103360468844580) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033287691) (lf 3260741) (lf 945866977925742604) (lf 5033287691)) (node (lf 7315365933) (lf 8855211853688846254096) (lf 8117450201319434911804) (lf 7315365933)) (node (lf 102157552558725185994768402) (lf 116560715481146) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184976) (lf 891820484734795844) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 15944596496389) (lf 3178869) (lf 882786897804951572) (lf 15944596496389)) (node (lf 135801968418983) (lf 954857684640038936) (lf 8117513259410799607882) (lf 135801968418983)) (node (lf 119311441649815) (lf 8855401031261475225664) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 990907373118521426) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127537679366701088780) (lf 107212853477404) (lf 945863679390810148) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 119857237147676) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 945830694914506760) (lf 1827023) (lf 1827023)) (node (lf 141304224653533) (lf 990866690986508296) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 120952453365772) (lf 1409392645)) (node (lf 22542605918217) (lf 117660831187030) (lf 972885283597484082) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 11543511084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930661) (lf 122610311200804) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301739535) (lf 3211601) (lf 120953259130892) (lf 5301739535)) (node (lf 11409866894) (lf 8855256889685120040976) (lf 118759873118268) (lf 11409866894)) (node (lf 8929188018558074372242) (lf 131955220676686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 1062972120760156228) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237015) (lf 3506557) (lf 1098959680724140052) (lf 1237015)) (node (lf 66524279021593) (lf 16643981336) (lf 129756868477008) (lf 66524279021593)) (node (lf 1794139) (lf 9150666037728258162766) (lf 1794139) (lf 1794139)) (node (lf 136905775325369) (lf 120953259155548) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270363) (lf 878307491996762156) (lf 990902974870536228) (lf 270363)) (node (lf 516151) (lf 8855392004271011168284) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 103360468844556) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 7305739390291907379208) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3260715) (lf 1098971775351734284) (lf 4765048839)) (node (lf 101716168335497) (lf 774698303697911824) (lf 882806687403638840) (lf 101716168335497)) (node (lf 15839494340) (lf 8855301941074556616748) (lf 15839494340) (lf 15839494340)) (node (lf 16980517101) (lf 122606687420454) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140957193) (lf 3440987) (lf 1062930883167944724) (lf 1140957193)) (node (lf 1369155863667114024) (lf 8855391997673941401616) (lf 1062957271447371844) (lf 1369155863667114024)) (node (lf 119311307530437) (lf 16643981408) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724936103172250681444) (lf 1098987168514752575) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 84626873552489231146975240) (lf 927848735286345744) (lf 118758396182564) (lf 84626873552489231146975240)) (node (lf 67623924949019) (lf 1080980466318344216) (lf 129756868477032) (lf 67623924949019)) (node (lf 1810525) (lf 1080983764853325914) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 846751500762972168) (lf 16980599027) (lf 16980599027))) (node (node (lf 1826971) (lf 12885450816) (lf 120953259130916) (lf 1826971)) (node (lf 614467) (lf 7600833269868454576168) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 129749620613132) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 8117450172732132589576) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2751602697) (lf 3178809) (lf 103359462211596) (lf 2751602697)) (node (lf 15772115115) (lf 6715371526736136437776) (lf 101162049732664) (lf 15772115115)) (node (lf 5436465169) (lf 9150566939844758159404) (lf 5436465169) (lf 5436465169)) (node (lf 16040943823) (lf 122607492726834) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422773267) (lf 3539297) (lf 8707691946493453205524) (lf 3422773267)) (node (lf 1089973376418857106) (lf 85768349646872) (lf 9002920943954426413126) (lf 1089973376418857106)) (node (lf 121510330671253) (lf 7896161326730020814902) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 1098989367538212938) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14698111123) (lf 105564055535640) (lf 909828284765110308) (lf 14698111123)) (node (lf 1126003273486450842) (lf 8855193845887406506012) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053766869) (lf 74773166325768) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366077) (lf 7453151213295266594824) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805813393) (lf 16643981347) (lf 91266445082662) (lf 10805813393)) (node (lf 6912925767) (lf 138549740404776) (lf 6912925767) (lf 6912925767)) (node (lf 16040911015) (lf 1004418175557320724) (lf 16040911015) (lf 16040911015)) (node (lf 17248952513) (lf 1062924286098538504) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 1062930883167813644) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 963883583041880142) (lf 909820590197129258) (lf 88859811120682653817520134)) (node (lf 5436383241) (lf 9150566937645734903848) (lf 5436383241) (lf 5436383241)) (node (lf 8255266891) (lf 108858027065380) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624500363) (lf 3424585) (lf 14496169996) (lf 13624500363)) (node (lf 59926403915789) (lf 102264245534736) (lf 972886383780216892) (lf 59926403915789)) (node (lf 120410953392339) (lf 136351925076026) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541484) (lf 107757508788287) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10182981046451145187346) (lf 3252619) (lf 7748524305053594992660) (lf 10182981046451145187346)) (node (lf 1107986675685179542) (lf 1080958476085461016) (lf 118760812642378) (lf 1107986675685179542)) (node (lf 9076798002144061571270) (lf 1116998268757999680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393833) (lf 1062964968028889170) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736230924) (lf 878296496611885096) (lf 1062957271447273508) (lf 85837127663781805736230924)) (node (lf 139100906021021) (lf 138548935098396) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 990866690986729480) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664527037) (lf 747672310303211528) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 91264834125836) (lf 4630683653)) (node (lf 7046766631) (lf 119859854442586) (lf 9002920932959310135346) (lf 7046766631)) (node (lf 14698504331) (lf 7084369473998944649260) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314407980) (lf 129757338239012) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956871) (lf 3195219) (lf 1099008059235991564) (lf 9731956871)) (node (lf 130853293572238) (lf 7600923328666862616592) (lf 7748524331441874059332) (lf 130853293572238)) (node (lf 51132995625029) (lf 14227865684) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 1004413780866187334) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838675991) (lf 3408255) (lf 9002956945263654748180) (lf 5838675991)) (node (lf 136902151184567) (lf 100062001020952) (lf 1098999263142838352) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 981901273442500692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956054201) (lf 1098999263142862940) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 221207) (lf 963877534184423468) (lf 120952453726244) (lf 221207)) (node (lf 96718788228421268288241696) (lf 981870487116922908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 122608834625548) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 828737105206640648) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355786375) (lf 3211569) (lf 882806686598234124) (lf 13355786375)) (node (lf 101166412513416) (lf 79171279847440) (lf 882806689014251576) (lf 101166412513416)) (node (lf 61028331806791) (lf 927836087681400876) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127590573) (lf 1004423674591936554) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957261) (lf 3195229) (lf 7453250299084138692628) (lf 5435957261)) (node (lf 1466419) (lf 8855419019271705673744) (lf 945863680867319876) (lf 1466419)) (node (lf 134705007206611) (lf 138555109113976) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250566740) (lf 111057050402890) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330428900450345598984) (lf 89619862126608) (lf 891806189405683748) (lf 10330428900450345598984)) (node (lf 94905178124558541550600218) (lf 131948912312344) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 9298276025712291807322) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315739) (lf 945830694041518088) (lf 16846315739) (lf 16846315739))) (node (node (lf 999887088542466190) (lf 14227767363) (lf 1099008059235991588) (lf 999887088542466190)) (node (lf 1663171) (lf 8855211866882985787432) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 122605478903828) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 972886380290555912) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 92918464454789) (lf 3506491) (lf 103361072824332) (lf 92918464454789)) (node (lf 4094009387) (lf 756683908678221840) (lf 9002956965054864048184) (lf 4094009387)) (node (lf 7584096337) (lf 1135001672419639340) (lf 7584096337) (lf 7584096337)) (node (lf 1958095) (lf 1004411580903374904) (lf 1958095) (lf 1958095))) (node (node (lf 10403094675) (lf 3309923) (lf 7453331363877431509012) (lf 10403094675)) (node (lf 31339772796951) (lf 774711497837576216) (lf 1062958370958999622) (lf 31339772796951)) (node (lf 8117540287063797563540) (lf 1135007169977778230) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147495) (lf 14496292944) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043618171440365453450) (lf 117660831105048) (lf 990893079265738788) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 6715389547731715719196) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980353237) (lf 801715506838388744) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672658288700) (lf 666607518621007880) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 303139) (lf 16913031292) (lf 1062940778773151782) (lf 303139)) (node (lf 98531217821735768159698950) (lf 8855274917277769089064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 1004423673115541524) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3219847) (lf 990910674404868104) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 1098953083654569992) (lf 548869)) (node (lf 1400995) (lf 1080971125167358006) (lf 7453367404769078444074) (lf 1400995)) (node (lf 963883583311200390) (lf 864783493874843688) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 1098959680724262932) (lf 8121098345) (lf 8121098345))) (node (node (lf 92368641532038) (lf 3408193) (lf 990899676335603724) (lf 92368641532038)) (node (lf 59926403964965) (lf 6715389541134645952528) (lf 990893080071340088) (lf 59926403964965)) (node (lf 1728595) (lf 105565330604086) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 101162049855544) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013756563) (lf 3260781) (lf 8707709960891962720276) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 981877083783626776) (lf 1098987168515031110) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1080966172667281466) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 14966128720) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143888187405) (lf 138551552344088) (lf 103359462211620) (lf 18143888187405)) (node (lf 35738221912093) (lf 9150359765465805717532) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 1004410478170505224) (lf 1826911) (lf 1826911)) (node (lf 139105067245757) (lf 846751500763168776) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1597579) (lf 3490073) (lf 103358119837708) (lf 1597579)) (node (lf 127005875314855) (lf 1080977173353726030) (lf 1062942977796210730) (lf 127005875314855)) (node (lf 1477237857751433224) (lf 100067101294636) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 15906726059) (lf 14965932068) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887580933094851559428) (lf 3260747) (lf 118761349333004) (lf 9887580933094851559428)) (node (lf 15839109290) (lf 119856431841296) (lf 118759872921660) (lf 15839109290)) (node (lf 133604958691475) (lf 119859653066816) (lf 133604958691475) (lf 133604958691475)) (node (lf 8255348851) (lf 118760409915460) (lf 8255348851) (lf 8255348851))) (node (node (lf 117108525670533) (lf 3506553) (lf 909808495569223700) (lf 117108525670533)) (node (lf 66524816023607) (lf 12885426200) (lf 118761349333072) (lf 66524816023607)) (node (lf 136903762043093) (lf 963883576398102606) (lf 136903762043093) (lf 136903762043093)) (node (lf 13872528070710259515496) (lf 122610312216668) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 121508719730837) (lf 878304193193394216) (lf 118760543928356) (lf 121508719730837)) (node (lf 864795044787617948) (lf 864776896805077020) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 876647) (lf 1062924286098661384) (lf 876647) (lf 876647)) (node (lf 9445872513900345000124) (lf 7305676339897124077576) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 107762072748165) (lf 3162407) (lf 891806189405683724) (lf 107762072748165)) (node (lf 7046766629) (lf 136352529055840) (lf 1098976173398753330) (lf 7046766629)) (node (lf 15906611403) (lf 8855256905078282829868) (lf 15906611403) (lf 15906611403)) (node (lf 132507057873069) (lf 1004410480183771174) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171591) (lf 3424597) (lf 891794094777729044) (lf 1171591)) (node (lf 7583834157) (lf 9298023783451228373008) (lf 909834882237677636) (lf 7583834157)) (node (lf 64327135158293) (lf 131955757547606) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 122610043633734) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 9663963152) (lf 990873288862040084) (lf 12282159239)) (node (lf 136351858475176) (lf 963875879145439256) (lf 1062968273408983122) (lf 136351858475176)) (node (lf 138003542139083) (lf 1135023662652194900) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315055288) (lf 134155384815720) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86441664369572614215221262) (lf 1135014320024813612) (lf 990907372917112868) (lf 86441664369572614215221262)) (node (lf 140750441906360) (lf 1116978477548699676) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990819) (lf 122609640030220) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 972880882732335112) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 990893079265738764) (lf 13356032135)) (node (lf 10994736873683535806474) (lf 85771570872336) (lf 891813888269008952) (lf 10994736873683535806474)) (node (lf 131405532684431) (lf 8855392013067104190508) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211051) (lf 1004411580500721714) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731948680) (lf 3318163) (lf 7305739396888977145876) (lf 9731948680)) (node (lf 102816619585683) (lf 9150666003643397701648) (lf 1098997069488488516) (lf 102816619585683)) (node (lf 121510599237829) (lf 864791190456238134) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104933028053) (lf 122610043666506) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107144219) (lf 107213658325016) (lf 93465468026916) (lf 6107144219)) (node (lf 103916399583387) (lf 6346436651858344083484) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 14965792804) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 1098953083653816328) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6509830173) (lf 786467) (lf 828753597881057318) (lf 6509830173)) (node (lf 14295801989) (lf 105564391079976) (lf 14295801989) (lf 14295801989)) (node (lf 16443547845) (lf 1004410478975811604) (lf 16443547845) (lf 16443547845)) (node (lf 8657969217) (lf 7748542312855034740744) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 882786895388639244) (lf 286739)) (node (lf 88255274378863047984037892) (lf 981891933633462330) (lf 7453376411968333201450) (lf 88255274378863047984037892)) (node (lf 5436399685) (lf 927833888658145320) (lf 5436399685) (lf 5436399685)) (node (lf 108807751488355205487820840) (lf 122607492284452) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 3547567) (lf 118760543928332) (lf 2885787659)) (node (lf 3020201997) (lf 7895981161854204739600) (lf 882808886426894396) (lf 3020201997)) (node (lf 63228026216531) (lf 136351656640566) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584194641) (lf 103360469008444) (lf 7584194641) (lf 7584194641))) (node (node (lf 1220629) (lf 3441009) (lf 7748515297854340235284) (lf 1220629)) (node (lf 101717107859607) (lf 819749693805658136) (lf 111057654382666) (lf 101717107859607)) (node (lf 119311441748167) (lf 9150512907644345892928) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 134155384815696) (lf 16577880279) (lf 16577880279))) (node (node (lf 51131384569877) (lf 954870333855924252) (lf 1062952873400696868) (lf 51131384569877)) (node (lf 11658900734477227884572) (lf 105563585773596) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 778319) (lf 1004413776705437704) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 74772159692808) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 872488965) (lf 3522845) (lf 5369004044) (lf 872488965)) (node (lf 8486322021408760414342) (lf 116561319559252) (lf 828760193340211250) (lf 8486322021408760414342)) (node (lf 12175256455500754599946) (lf 116559775957036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 14496292900) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997286160605188) (lf 3440975) (lf 120960775323660) (lf 9887652997286160605188)) (node (lf 16040419495) (lf 138548129792016) (lf 1098981670956695612) (lf 16040419495)) (node (lf 133605361344659) (lf 138551351017536) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896947) (lf 107759119622212) (lf 7986896947) (lf 7986896947))) (node (node (lf 116558232961156) (lf 3375485) (lf 990873288056635412) (lf 116558232961156)) (node (lf 35737953443865) (lf 14630469656) (lf 1098993765584617552) (lf 35737953443865)) (node (lf 136354006221012) (lf 1080977167783559246) (lf 136354006221012) (lf 136354006221012)) (node (lf 13872528070710125199416) (lf 129757339123820) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 990895282853224602) (lf 13087637548) (lf 111056043720740) (lf 990895282853224602)) (node (lf 1135012671898615964) (lf 8855364982673246896156) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1892581) (lf 81370235961356) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 765686710423339016) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 118758664650764) (lf 2617368583)) (node (lf 7046897705) (lf 1135039060579942512) (lf 846777891995222072) (lf 7046897705)) (node (lf 15839346884) (lf 7822284272944942678060) (lf 15839346884) (lf 15839346884)) (node (lf 139104396091621) (lf 1004418176765280294) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973581) (lf 3490135) (lf 118757188206612) (lf 1140973581)) (node (lf 7583637521) (lf 9150512881256066826256) (lf 118760409792580) (lf 7583637521)) (node (lf 64327135043605) (lf 136354072559706) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867109) (lf 122608834904134) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13745439023113) (lf 878301992559493136) (lf 9003074038853966594068) (lf 13745439023113)) (node (lf 67624059232307) (lf 1135012667535654936) (lf 1098993765584797778) (lf 67624059232307)) (node (lf 9224371956933029675162) (lf 1080981565830070358) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 74769206706184) (lf 8389615707) (lf 8389615707))) (node (node (lf 1826977) (lf 13087752250) (lf 14496366628) (lf 1826977)) (node (lf 1597507) (lf 94569274638376) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 122610311200780) (lf 7315726437) (lf 7315726437)) (node (lf 2023647) (lf 7305793433487435923464) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13745036271621) (lf 3424567) (lf 882808885621522444) (lf 13745036271621)) (node (lf 15772000427) (lf 702640713149677584) (lf 945857082321141816) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 9298122878036193493036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 122610043469874) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 3473761) (lf 972878684514353172) (lf 1812111379)) (node (lf 837769598262853778) (lf 819740897712504856) (lf 1098986069003403332) (lf 837769598262853778)) (node (lf 119311307415701) (lf 927841585239539766) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135043461982863588) (lf 122609103339594) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12550643867) (lf 1597464) (lf 846777889042399268) (lf 12550643867)) (node (lf 138001260044443) (lf 7822176177757792567324) (lf 138001260044443) (lf 138001260044443)) (node (lf 12839492374438441861148) (lf 122604673400840) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558109) (lf 6936642379230459625480) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 4362346513) (lf 16107044899) (lf 945847186716491814) (lf 4362346513)) (node (lf 5839118407) (lf 11275075624) (lf 5839118407) (lf 5839118407)) (node (lf 7047274535) (lf 81370236452884) (lf 7047274535) (lf 7047274535)) (node (lf 17249050817) (lf 118756383260680) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 118757188075532) (lf 1204357)) (node (lf 10846928731713944436742) (lf 1135014320964337722) (lf 909820588586516522) (lf 10846928731713944436742)) (node (lf 5436399625) (lf 8855392010868080934952) (lf 5436399625) (lf 5436399625)) (node (lf 7315742795) (lf 122608163455012) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3293509) (lf 990902974870536204) (lf 5033517067)) (node (lf 7315234829) (lf 9150359758868735950864) (lf 882808888037507132) (lf 7315234829)) (node (lf 102158438002440724053245970) (lf 117660227125306) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541484) (lf 1004411581708681284) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46731190542357) (lf 3277173) (lf 9002893894868871446548) (lf 46731190542357)) (node (lf 828762948696850582) (lf 963864884028997656) (lf 945866979402203210) (lf 828762948696850582)) (node (lf 135804250415255) (lf 9150548936441364922432) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 1004423677276291154) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736280084) (lf 1080971123422527516) (lf 118760409694244) (lf 85837127663781805736280084)) (node (lf 139101174472891) (lf 10469769244) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450695248) (lf 1004418174752014344) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304224653501) (lf 74773770305544) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 6979616780) (lf 2483134469)) (node (lf 57727112241189) (lf 1080981571400237142) (lf 9002893911361545863218) (lf 57727112241189)) (node (lf 14698537163) (lf 131952938975276) (lf 14698537163) (lf 14698537163)) (node (lf 68727060930605) (lf 6980100132) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301723147) (lf 3260753) (lf 1098999263142838284) (lf 5301723147)) (node (lf 15973302438) (lf 9150404794865009737744) (lf 1098997068951617596) (lf 15973302438)) (node (lf 8929206032956583854226) (lf 136353267253326) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 1098986069003329604) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910035) (lf 3539325) (lf 972892978165727252) (lf 1677910035)) (node (lf 11511308769138242404392) (lf 16912449560) (lf 134154915053648) (lf 11511308769138242404392)) (node (lf 51133398278219) (lf 8043744303011894837332) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283609) (lf 122610311299164) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 270359) (lf 927836092177694764) (lf 111057654333476) (lf 270359)) (node (lf 1581121) (lf 9150539909450900865052) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 107758515421196) (lf 1876131) (lf 1876131)) (node (lf 1007727) (lf 828737103596027912) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 97861903990796) (lf 9597689991)) (node (lf 101166412513416) (lf 9663873040) (lf 7748515317645549535288) (lf 101166412513416)) (node (lf 1695823) (lf 9150449846254446313516) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 1099000915765919782) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361882121) (lf 3490139) (lf 1098959680723779604) (lf 44531361882121)) (node (lf 1369155862324903952) (lf 9298113855443775946768) (lf 1098986069003206724) (lf 1369155862324903952)) (node (lf 134704738771155) (lf 16912449632) (lf 134704738771155) (lf 134704738771155)) (node (lf 13724936103172250681428) (lf 1098987168514957382) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10330320810210796666888) (lf 954870333050617872) (lf 91266444738596) (lf 10330320810210796666888)) (node (lf 94902964506261946789871642) (lf 119853210615832) (lf 134154915053672) (lf 94902964506261946789871642)) (node (lf 53332555817045) (lf 1117012562409160794) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 891787497707765768) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237135) (lf 13087801408) (lf 1098999263142838308) (lf 1237135)) (node (lf 680003) (lf 7895981175048344272936) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 134148203995148) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 882780300735184904) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2751668233) (lf 3277113) (lf 945859281344233484) (lf 2751668233)) (node (lf 8633913990596238000266) (lf 7084306408210998558736) (lf 1062950674377605176) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 9298140892434703007788) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958123) (lf 1099000916571226162) (lf 1958123) (lf 1958123))) (node (node (lf 5570256915) (lf 3162467) (lf 9002839851673342902292) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 1080949679992307736) (lf 118760544010310) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 981884780768084022) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982748884) (lf 1099000918181838922) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12550627467) (lf 107215269134360) (lf 101160438923300) (lf 12550627467)) (node (lf 1126003273486385306) (lf 9150341751067296202780) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 121510733455517) (lf 122604673597448) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329235005) (lf 666607517010395144) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12953329821) (lf 16644333688) (lf 1062940778772955174) (lf 12953329821)) (node (lf 5839052807) (lf 7600878305864728363048) (lf 5839052807) (lf 5839052807)) (node (lf 16577781959) (lf 118757188689940) (lf 16577781959) (lf 16577781959)) (node (lf 1157563659344281792) (lf 1098953083654373384) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 1098959680723648524) (lf 1204359)) (node (lf 12282306727) (lf 981897981551394894) (lf 9002920928561263624234) (lf 12282306727)) (node (lf 7046995977) (lf 1080956277062631464) (lf 7046995977) (lf 7046995977)) (node (lf 7181262891) (lf 122608834625572) (lf 7181262891) (lf 7181262891))) (node (node (lf 909820593553129611) (lf 3457353) (lf 120952453726220) (lf 909820593553129611)) (node (lf 59927477723149) (lf 105562780467216) (lf 891816087292264508) (lf 59927477723149)) (node (lf 133605092925651) (lf 138550948364346) (lf 133605092925651) (lf 133605092925651)) (node (lf 17181843694) (lf 107758515519556) (lf 17181843694) (lf 17181843694))) (node (node (lf 10182981044251920580612) (lf 3375481) (lf 972886381095862292) (lf 10182981044251920580612)) (node (lf 1107986125593821334) (lf 1116987273641295896) (lf 1098997069891141706) (lf 1107986125593821334)) (node (lf 8191327264458147414166) (lf 9150666030031676768320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393785) (lf 1062972121699680338) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 103914386186389) (lf 11274616867) (lf 1098986069003108388) (lf 103914386186389)) (node (lf 106115557073053) (lf 819740900531290140) (lf 106115557073053) (lf 106115557073053)) (node (lf 12987084341976450596896) (lf 990866691188293640) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139104664395965) (lf 747672311913824264) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 91266444738572) (lf 4630814725)) (node (lf 57728185999399) (lf 1080983770423492698) (lf 945853783786258482) (lf 57728185999399)) (node (lf 129207314800843) (lf 7600878308063751618604) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788191944845590572) (lf 134148203995172) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187983) (lf 3227987) (lf 765693303332306964) (lf 1187983)) (node (lf 4362444841) (lf 7822284257551779889168) (lf 972886384317087812) (lf 4362444841)) (node (lf 64327672045651) (lf 131955623329876) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 108858027147334) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838659603) (lf 3441023) (lf 990910675210174484) (lf 5838659603)) (node (lf 136901614297257) (lf 1080963973643681816) (lf 129749620686928) (lf 136901614297257)) (node (lf 104576584825608357357895706) (lf 9150566961834990714964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284696) (lf 1099000919389798492) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 221199) (lf 981891932693938220) (lf 6979977252) (lf 221199)) (node (lf 106115557171361) (lf 8855419025868775440412) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892515) (lf 111057050353676) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 8707691939896383438856) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3244337) (lf 891813885987192844) (lf 11208351879)) (node (lf 101166412513416) (lf 1116971880478343184) (lf 8707746009480191049784) (lf 101166412513416)) (node (lf 100949364644900102929465358) (lf 8855364991469339918380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 122606955855914) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 3244381) (lf 765693305882492948) (lf 5435957257)) (node (lf 32439284424723) (lf 9298140877041540218896) (lf 9002956971651933814852) (lf 32439284424723)) (node (lf 121510330785941) (lf 837769592691966006) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028083) (lf 122609103142986) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345582600) (lf 107212048171024) (lf 909820588183601188) (lf 10330428900450345582600)) (node (lf 94905178124557991190806554) (lf 136347495694360) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294557) (lf 1117024657037197408) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 118756382703624) (lf 16846315707) (lf 16846315707))) (node (node (lf 1318945) (lf 14228676692) (lf 7231889380094826070054) (lf 1318945)) (node (lf 1728707) (lf 9150359772062875484200) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1004396185324437524) (lf 7852564517) (lf 7852564517)) (node (lf 8658034801) (lf 8117459179931387346952) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 756683911430455428) (lf 3522875) (lf 1062952873400696844) (lf 756683911430455428)) (node (lf 3020251149) (lf 8855193839290336739344) (lf 990910677626093624) (lf 3020251149)) (node (lf 6510223377) (lf 9150666019036560490540) (lf 6510223377) (lf 6510223377)) (node (lf 1974385) (lf 101160438980664) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 3342691) (lf 846758099175309332) (lf 12013707411)) (node (lf 65424767508531) (lf 11274616856) (lf 1098987168514834502) (lf 65424767508531)) (node (lf 9003002018649834406036) (lf 9150666024534118629430) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147479) (lf 14967046224) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 119859854393368) (lf 101162049536036) (lf 1286173)) (node (lf 35738222026781) (lf 7084324429206577840156) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832803997) (lf 1004400582565707784) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672121417788) (lf 9002677715489687502856) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 319523) (lf 878307492667850806) (lf 972878685990748202) (lf 319523)) (node (lf 127008023109831) (lf 9297996775047603634216) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584161895) (lf 81370840555540) (lf 7584161895) (lf 7584161895)) (node (lf 3252619) (lf 118756383457288) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p36276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1faa2fc5f528b151768e284bd232d516e2c9852ca8b3016c11754578b22164c25845f58bf217d43e9545584d60dca171c20305c5514e1ef8101096951463ad8374a89f513c86684bd21a1513e26584c5238d4f2e3f693caa89b1fbc1e4544b87be12d2405c8e7101551260208084a88f4b14966845925ad51163ad8376a88705bc0d754418c5e027413b543f83ea03a2a1ec1f707890996100808f04c950ee15b94398cf619dc2e554378402023c1345435a86a4b8c20c92be90a30a2c4285435883e104c9825433a86650d46438333191d50d6192832d195950ce59a8b23064e2c9aa18c7c70f7e1d1aa17c7d90ef950b635c86bd06f150ae01c9424a853080404b8268a84f1bc435d84fca84b17641f148518bb218641e88201011e00e4134885107c5225e4738896a8474ec408f481d91ce2072a10c3350db1507e2f1879d0ddd50763cf941b89d21bc240fc883103d3f567fc900309863f527fdd41b099a13047fd541b9ff2131c80154198b6216cc3b353818bf64e02a0bc7ef0f51505605f80e8a8270e8ca08c7ef0795503e3ee83bca81b16243f284830b39502e0fc83caa813023c40353958bae4e52a03d397107550169f987eb0fa5500e04b826690c724ac4315401818203929ffc10b09710c161da8304a7fb0f6c03080cb08194fee1859380a7f3164c9c1802b02d607729fbc5890b3a06549fac8eb105724cc41553f38eae1d542e55381840a4e029f8c7f3067a0f329f5c1670a7d11ae2ca80cb08d5128e3ae84a30a9d039e05f80e6a7cf222c478c8f311e14f6e1d087a4a79719b43e953c98b221d943e953c78d8e042c17941b3817e07e407141b1836207240d948478b5a211c31f5279899e03c409051e58baa08423ffc6730d391fee14d82128e934a043fd8fb922f6092c9e485cd0e92179494193c7041e20fc3ff880f24f249ac83280910152035c93847498ff647947dc47458e921f043a253c9806645ea942c7ed0f4549e63fd8fb927b64a142e6927924b217948bd92830496110c93f906524e21dcc14e868b041e18f49e2d3df107d49e63fd841f1f7148c6464893b1041479620f9258920b1dcc31f4807805e035c05447fb8ff64a0c2f293d69007091c13d820e8ff745ec31887fb27b617a44038802908f240c49588f6900f185c9e248038ff649ac832809d23fe18649e381fd0b9a4f249e5883e8ff74f6c94288470b6e16d48bd880724b2010c0158803048e1fea401c6a90d5649e408592308ff745ec3fd90ef00764f6c94281fd0b9a08444208803122e20fc3ff8905100e49642f2928327ce1ff63b984cd0db51fee42385b70b6a4f6c942917b100e4964021802b01d6179494181fd0b9a03fc91886ab27d24fac41d883d0ff61ff4431885d05ca0d2c8f280430d1a0b5c9f7c0cd01014fb613182a6a3cb16dc2d88279050e47929f5d3d320c94fa6123917aa7a707f401b93d2a7cf49fc221906524e249ac9f2c29d27bb1a2c9ecc6170c75201e8bd803f07a207f49ed92850b9a4f6402090ef100e4efa9ecd17b007e07f442393db250a17342db85b500564f74403c897100e210c9ec53dd87a24efc1f190ef0986040493c51e584ee47fa423c84722f600dc832484780b6479442393dca7c70d9c0ee53e191264f7e48e8904a7bb07fc2e6917b046e0842423d17b00920174932883b0ff6211c02d91e503fe17b411b821aa79b05fc0954851a79a21429edc5e724b2106c93853d9848e08429ebd3cf24b14f5640189170db54f4e14e8212a7a31c5c0a5831aa79f49c420d9280914322849e6c92b11214f2e3ff890527854f268bd803704254f162f2928322f64f1c94085cd0b5e022c1ea92710d164f1431d939108614f1e14e9064a78b009c00e845708b2102493253c38d1a18ea9e0c01d002a02029dfc5dd007a133c1f153bd8d8a1d9417a53bb898e03cc09053b98bbe084a9dbc717029614829dac1e7038e166c418893b11d14ece09093b19082206e486881aa75f2284495880ca75b063405753ab827a1bfc9d4c15d274f1cb49d2c82711e6249a9d1c6710d394e860e681cb05761f3418e46a18ce60aea320c3b502761c04183872d10da24ec48f41338eb2153a096c133002e04b2044c08905220a3c7b240899e9e0a5c7cc40878112004c043463d8c82168c31e469b8d361f0c350539f8c2e18fa9cec0fd01f60772235c67d08d51eb62ca867d08dd1eae3d587bf0f594dae104936aa737165423553999256228244dc7fb11354e5e4958850a72b1dd431f48c190062302480c7fd1201219e401886690cb229448e88be909321244968864a72722a442b5391914224ac48148a9900e22a2429c849125a214a9c7c4ef27154e364958846a7170f641f5538982021364098538791de205e4898816a70b07d40d55383828a05240154147828e050c015538180ce08ba9bfc39526fb07dc1e5537b90f224ec497537981fe0bca9bbc07b00fa00aa9bac7c30def09b415c46f18dee16cc378505385220a3c13d9052a6e7474414b9032a6e3477414b903aa6df419c06a8fbaa6db1a4c347928aa6d703fc35e82f2a6d3072c0e881aea6cf07340e981aea6cb132425e927ca6c7104420f8fdca6c30c2c1a2420f83fa083a95cc68f0d264ae29afd35f26c200bc0199008a6c34d7c7b480371e994d7e018803500763d3a9aec1f30779) (ReplayFast.packedGroup 6 0x53e60b4853ea9ef0b2c55694f5817e50faa69c6590d355286a6987f5294153ce23f8aaca9e307e4a678471196d53bea2f859ca9db078459a54a1a9a65284a758c38a94352845f954eb8cb21ffaa74c1710aa1539e3188454a9cb059c2b0874f0a7d538e21b8550a9c3176c14e93d3278a18faa69ccd929a62fcaa6fc43708d553760f48b34a9b711f466a54d9886e535e0bd87650aa1535608b8196a9a70b3c1668aad291e32b2a68d4ab0b39533e06080e8a99b19f423654cb817e0ae2a64d3f50331531e23e847119b232dc9d1c6552745531605f94aea9874f9c2ce54c1816a117aa5bcbf3296e52fe66c94bd8caa1a6aa5dc165033152e633583ef08c152de16682c3195a0e8461c54b5904e222aa59c3ef084952c65f98cad075e0eac16682cb19b22ab405f826b295f19cc15c54ad8cfa0ae2a55c8eb122e23a443c837b072632740b2875106ba1dfca54c2630c620a9aa53c8c11129529609381aaa8ef245c49c5463a946517e3bf9425922e23aaa07c8591071502647d88e8a80705c466753f789d604b29f5c80911d14f2e02b805903b94ee60e388fea76b1f6c9d6c56729454d7633982b6a4f321fc47a51e582161b1c17a4ac38efa175c3bf49458402518a4a1c5892769232e37f88ca92830814a2f493f83ce4fda2cdc7e10b3524ee01a93ac8ffb175c3fe49058bae2412320c32d0c8124ce15f8ac29263162ca3b47578eae4f2a496c3b1281d24ae1e894249247187ca01491d85165022489c58b27d523ce01d93b891cf07f48f248d7807a49e2401c5d51005082e0fe820a84d3080413442678402099a21ac3d5086916762c4859c860f0ed4183421d83fe087210cc1ff0431086e0ff821a842f07fc10b443187aa10c2184c3b506110d661d98358842307f4108420d83fa0832109c1fd04250b9610182e4911f0ec49ae43bd87620ef21f1c3d107c5125e1eb849687fb0f4c1fe449387ae124a24dc3d7093512561eb84948a7f162c29f445f8b1e117a41ac88f10692236447888c90ff223c43f4873911e21ca0e3c8f3038d20b6479882c916723cc459488391e6235a413c8f3104d00464418010908b220c422481591062052435c88310d52016473880491c7239c47148b991ce22e2409c8e71025230e47388c29223244c48848b1922622c244fc913113d231e49188c6919b248c466489d9246227248bc9331261234e49988d290f724cc43d48fb927623ea404c93b1011234649d88d0919324ec46448ad927622b243cc93b10f121b649d886c921b243448b48e1921a2382440c90d110121de486887691bf247446f48a5923a229242fc91d10bd203e48e880e916b24b445a485d925a217247bc92b11ed1fe649587f8917724ac45d47bd92821ef249ec9450f7924e649e87bc91ff250c3de48fd927e1ef247dc9390f7916b647d85ac91f323e42d648f791ee16b241cc8ff0b5920de47e85ac838f20dc0e348359072071a418c835038d202641881c6802320240084805900a0042400c80100211fe63fc80108ff707f42eb87fa86bf0ecc1af435787660d5a1adc3b306b50d761d9835c8a7b162c29e450b8b1a142a284c58d0a1114362c6850c88c3163c230442f87aa10ba219c3d5086510b61ea842c89330f5c24c54a38b12166a2cbc5890b2d16662c48598a91707cca4543eb87b20faa099c591026551661029458a8cf081ca33546187be51829fdc5fb27f550360f8940ca853187ca14548f83f250529ffc6c727fd4efe1e893bea7a7176c9e953bd84124ef2251c591094511be2ca846e8a9716442a5444187ba11029bcc20926f111a62ca846888db165423644b187be12c2117c205045d09de103827685df082417742f384120bca25cc3df097112ce1ef84b288170f6c20545258b261492291c5930a4514862c98520a6eb030c9ba42f784120bda178c20905e10bd610482f4881b0f6c206440987b61022202c3db0809101e1ed8406896f0f7c25b451d8b26147228fc5930a3d154e2c885528a9f16442a7454d8b2215322a8c5910aa151961ed948ea8af0f7ca2b5441840e51022e4c5c928c9504e0fb9412a76f164c9db53c784124f1aa50c2c319b2527e339869ea93b0564a4dc8ed104b248c4125499820204c2419c833038d525e2dd86ee919f21c447988ce90df248c437549584d60dc2a49c81d123152463e982b303b9523e03385fb0819523606380c30055522e2c487e90b352b0e16082c3158552163f48565022e51b49fa9484a913522426384c32221522689b84cf25b112d61ef84b4a90f02fc350548583ca0dfca41c165032d520626392daa8ff133c26392dc91971f842c6947709122344469893b126623a4465859b036e142aa3ec7e10aca51b4a3dc1e728f323d40cb882f911e20baa3bc1690ea6122429e54758eb60dcaa27d44f232a431426091988b3f16242cf43eb80860faaa39d2e32282132c9a854718cde19b42e547278b121f842cd872728df23b4490c923124151b62c481e70aca166a7e4cfc928da063c0c88f4ca8db3dec0c58f609f933dbc7aa818d1f9151ae8a492eb098a4d32958c7c10f8e1e8a25ac6c709694a661ef83d90a01442688492b1098a4a6225ac10b096951a683b900d098a41baa33c3dd0c5e172aa32c5bd004608baa31c619011e16b413388ff10b3220c42c5461820212da03fc01b0046)) (q (ReplayFast.packedGroup 6 0xc625f9c3932a392e6e1358aad819652b24fac80510ad058e034821504bd055666a89f5155a058ca5f8cd92a9632b45f994e303ea2e6c1c58cdd297e3364a63815497e7538c4fa8aad039a058ca5f8cd92a9632b4073952518720afc5f986a1043e0954a19905b051e45baa71c9f5282a2ab2a6ec041279600aa95bd2b72202133c94954dba84a528aa5fd4db02a952d63ac94e2a807079c08b953d28d927d60aa847f19a905564fa94f502a93e7627c938a998303fc09749f582aa058c4fa9543195a330461c82c7297d333e3f6869e9983058ca9889f493f716c42e086f293eb27d466e49f784e255324facb9b29da058c4fa8c39071a41d4147918693eb05540b1952519b2330465689f5071624b466a888b11e254a24faccad13f627dc16689f517e53306a478154993b23344764c8f9fe63e3c11b8f9c832b045c0ca42a991a623aa0aacaad02aa32b415482c518710aa60aa8cad155a0b44a844155955a058c154953519b252d40b181f72a6a3364a09943d06423354a6e82cf17e60ceca8e8c8f166a32741da813b19ba16240b19403281a23b4474882511a2055484f8cdd0ea215ec2bf8ccf19821bc40b4853d214a131c0ac4155819e0354404815502c2043c0d442a985523364a90c7f5293d0aa655694b505522e6aa8ed52304d60f2c0e481cd2a3932de3e494fa85533354a908163059e2fcca9c8c9d19aa5374a0682a911d2554446880b52a9e32daaa9c1cd079555460b18cd50b120ecc0b28385101233743f78b35078e04ec19d8c8e8553058c66a940d11d24aa4151887904c609ac64e816505520d7466e87530af2333aa90c56719ba1984a90554f88d619f40658429086e53ec6678c9d0ea6244aa90c7ef2a415536173802aaa971fd4a05416d82d605b49bb4137827204dc1718867100152860b294a0aa9305ac0b6802aaa8f05cc0ee54a1870a5282aa2c13b02b9550e0fc9410aa8305c40d7553f8b3e54f6a4d815eaa772054485553984d60a8aa9bc70f0fa51b0636087d2aa6b07dc3fa83caa88707dca215533920220f2a98c661055554be3e182baaa5b0174040540382c615542ac9403035d54ae3fc883b042554061c29500aa53159ca93c7db0b39549632c82aaaa4709ac3df87c306ee074ca7d552182c615542ad87a90eb2333aa8fc26b05495476a7d951b8f920dda154c5670ea21e043188163059230e4154826304d63274a8cc16529431d441ae416382c653d4a5055158bce4e2aa79c28f2095528666a94f32941543e3fa869eaa17227c47754a1955a3354a858cad058a30e40f8950f195a1fa4a50837b0cb2167c47a888d111e0c84a1995152a2f1f043ff5515843e0c740eb86a0aa17543c0b194a107461fd40fb83cd19ba0c8419d8b350fb6542aa89c8cd0a19543e66c8cd508fa058ca8783a3195a0e941638c38aa1f337466a8cd92a1e544c65681f30fca21d465694a106f627ec4fb892d058e27d461c55138fca058c1cf8c390c6e544c1ca8c9d0ea207d41bd80bf036601a459a81ed0b3e23b44758825122e1dfc2ac8ccf0b2205c40ee81ab026a043c0ab551382c60e5464e875106f615543bf893511e2165aa87ccd9155a543c1688cacaa1f058c1cf94b4aa17323c09d94f183e201cca2fc59f293605723c0c7e528be50320b1ccd502c61e04a788cd9298f1fb4a6354f188fa1e060b194bf29421e0461c82c7195a542ca7881f9079a0cec6478321166a1f94a878b9aaa230ad415d867704ed543e09d81e70b3e23b4412815d2a1b01a40d9550b8f0230e40b187ef058e32b2a78caad02c652fc3c094b5859230e23c0c1630f02195c3f687fe8f031e0466a54ab80fa039a4fac0bf064250cc4fa821f00fa095a4fcc3bd296a05724fac3212866087c15a82bb04da1f343dbc14706391e0666c847d0f022e6c0b183a10736327466c8cad0fce05940f294a106f602fc2cf88e911ea21e444687b7111d21d644588f10b3d1ede1909433043e0ad415d82630f9a0d5c16e83188f0333640b183a1195a0b44556474b8906167a0b1ccdd17363354a558c39075e0eb459a874b155a53c461c816319b2528459a874b155a159c3ed81e70b3a23b441287f503f20f3419d8c8f06422cd409d81e702ba01a4073474d8eca154a3a5c5670fb611fc05281e706f6167447588ef1056205c0cc81bf00e603820b1c47d06f6159c1648aad03f218dc1a587db03ce167447688eb11de2094437882b122e24443bf87810f6a1edc3a6874f0e961a54667859102f602fc0ee81350ba20edc0f389f913ea17fc47b85ad10ea245443386d902c60aec3e183cd06422cd408b815882c75284118837b042a087c6478309060e0b9419c811102c6065aa55d4ab2a13534c66c55078ca6172aa82c3ef2a071c140a0850caa031d440b285670fb6079c47488eb10f220ac48b835d03321dfc561808f0c3218ec48194f7a72e099aa55cb9b19ba33542b381e729560eac23e837b195a0b4455687db2942167447a888d125a09ac05f82b529a3087ca1954ab8ace1f6c0f394ab155a07e4a7b94d0a957159c3ed94ab28191c0e38182e2a98319aca6054ff8ebe05cc1768378a9fb02fca7dc26b057124de4158832905f20bc49b54f781d203042398cb6a96f05a43a9835ca09f413c14e9228a96351c434c54a1a96e52c4a508cad29ee2fcaa58d4a12961) (q (ReplayFast.packedGroup 6 0x99ab62c29904255b0e3ac854aad83062c9d98212aa6754cc10756bf812202a2b5ec73d0fa55aee29996b70fe21f4ab5cc1710aa55ade299870b0a555ad62f7804b04355ace04896b18c2e10c2b57c30b045d5ab63ad87a4ad570c2c179452f8a0e14bab54c81f023d5a9e35480f303fa0a74479883b108222ec48696a5892e1b6428396a38e3614baa11d42327a55a8638b95a09097217c425569f9086225cb4ec03f0bc20f8ab4dc7e90b395a6617288d7070a1b6a494c7e3077a24a439456978bbe1aac10882e310c620eaa0ec73b28395a4e07c9692ad2b178401f8212ac43178401f9620ad271ad424c56918f365a3e2f186f4ad1b00341725621ac42084ab45c6190c7d580e2f1960292532234494568985ca21ac41c40938242206c44a83e2802307fc049804f00215a1e2e086ecad0b14dc24c5683a71a086ab40c03f2ce959fe1f1967da7c218eab3dc4c307c559e644b93beacef58841075675ac420842b39c7250db159c626283e2ac435884421566f853a083ab36c619120959ae0488537086559a61069667a78a18eab32c0ad0ac24e7ab31c4d70e8d5986122820eacbf0354054565d80b60c5ab2dc80d273210c2b2cc6bb2895595e1928a86acab0ee461556538a621aa438d86d8a81f187ca079428aca30cb41998c3cac9f069c095564d9202183a9d2d3a502b1592e2a084b0abcf579c5f156498e4a0552b23c4f10e8d59162e086eeac8754cc3075641811e02a2b1fc03311cd58f6af787fcac77187c218563981e61aa424b56378bbe0842b1aca59064e296ab19c8c3108557fe01d81532bfd58c641d8843107e4e6440993df086202a423d863aac5f0244b0f562d8d1618eab15c50f2c5301742055627812e187c2195625812202b2b11c50f0a55588644b83e2ac3f210c40980ac8dab210448686d4ac3b1aec376561b8416586640780a8ac2f347c1968ce8ac2b315c1928c48a8431aac078961505c621a4431881d122a508408f561586520caca49c11f29261b62b09c5cf2785584635e82f0ac1f0dfc64f560d811e02b2b05c025025d203e407883e9f3b01147ce56098e760d12b03c0412bed58163cd86f0ac071aec3cd86f4ac032e3c5c68381173957f641e8901107e4f7c2ea82910d1a57f2affc11f2762239aafec63b0b4e183aafdc03b023e4ec410854538a1e514aafcc6b501f2125aafbc101025d57d65988b2f0ab22cdaaf9c5e709da0faa7cec5e71f3957c610986d92bdf243442055ed808a4e2aaf5c5e707d5570e35586d8919f1c140a095c3119e1432af4c6bb28c1579eaf3832306522c9aaf3caff064a2f9aaf2c3b30ea223ea0d4c1cd03a606a2442c86d110957862dd84092bc1578e1038205056d57862568524abbf1fc434c46c18d8a1b02aeec7510efd1bde015948d0ded576e01d820aabb31b8c3759438abaf0ae415d826f0446172aaeac1cd273555ae0f880b52ad6167aae9c1f5035d1d960bd87650a9d557e3ed955eaba307b4039847f2a7d02ee05d80bd0055573e0b295cd8ea20d6aae5c7db0ab21672ae4c1e311d223bc404881703020382ae3c39f079557160f8847f0b3d570e3828141060d57060fc95bf868256da9bfc2bb2a221f0c9bf55bd827a1bfc28555bb908a20e23dec69512221ef2adcc567183156de3f983cc9f0b3e14128824522fd3e167de82471f0956d647688ef1242244439687bb0d2921ce2cf95af10e623d2ad9c4d70a4956c62b0855f1a8d34d623e8d34975f11f42388baea993079c0b3855b2992528aad3cd6116c2569c67e4109865a0422ad7c32d02761c0418355ad852e0a4481b55ab852e0a44812506ba0d60a3c8c055a9a3b20a3c85c55a78c0e190280bc18f0322405aad2d5a318ee156c5c455a38ab2159c5c05373a6e60a4414790b2ab43052c2924afb8ab22beaacfc74f29dd56760f6815cab371bfc394559987de4c12acbc13b027a310a084c13b2b150416084810503b956563058424ab27010c0425591808204aaac7c7e52805563600a801d0109562e3f0945f83da517aac4c16f03b9561e2bf83e708a956163df869eab0701ccaa254a58afe52940b5802a9a6311cc6984d3588e234d2567cacf1abe2b9c23c8d34959f2b3c241847b1a612b3e5718477159d560633e80cb08d955560a09554aaff068c9ce488786ba21ec44354f98ea653e2abec3a52a6155ee0b79450aaf31af43794229818e08a415d5577893a14829f5c589027a4fac2cf556daada05d417755758bc61bbaaabc67d2aad55ce039815caadb4f1cab682f08c5b18b413b55718e9e1dfaab7c15d104e21c2a71d4e3032d55b6362854eaac7158cab14317808202020a1c143062d55ae22f88b1916223ba0b5c16b024a06aaab4c56303da557aab3c0ff05dd55960a58522aac750bca12940caac30b3c1648bdeaabf528ca12877ca9df1f6ca77555d857608841148346aab7523415d555987be0f742a6555781960aeaaaac7050609554623594411559553e02080812a9b007c094553d818e0202a8ec4372a39544ea63815c915f544c457552382821c149dc551d8f7e1f0ca84c55129db074c9cd4cd98f821f0c66c54e3905a21f2a63c825106120be417877ca97f0d7429f888310f952b60e9855099bb04ec0ac4cd5843e0adc15a87cd19a9336610f82bb19ab075c18e4cad8bf6019c2054c39843e) (ReplayFast.packedGroup 6 0x20c42708de70ba600e41f188911132205442280ad0322378c44382a11bbe200c6ee48319bfa073c0ea81ab0b2237d429b8b811bba2eec4188de297770a84b638dde970316445c08c710322568c6f1879d18ed2d862ea8037042529b606b828f1bb9236629b9692910f1e7445d939909760eb44438df50a6e59acb49861f1bc20d846ef488789ae37e242cc091097602dc2e7861710b237d42708de700720f8c448889911264e6440a93df0866236444348598c2e02dcb3593991206216446cc29d1bb9216630b961281af13c479380b7097613e427284f101ae396c773861f11b23a9429b966b1156229c42c88c12d26399446b834b286e0a1470d48d98c3e174c01c83e3112222649cc88452cd6200c71648d78d7a235607f82f4910f0244b3240d789ca13e425d80b7039e07542c880d71c3638d47168e230ba600e41f18537112222ecb498e0f0d7a03fc17a8361035e385c418c1911729035e27884f9097602dc2ea8037051e3aa41f18899108a02e6123820e816f374cb8596fb016e235c46a80d71d6238e42f08dd300725bec25d883101720f8a418d6fb110e02da05cc8d91e6e380406b8eb11ba600e444c8815106202b472f809101712366b7d8b61016d235e5b08e0091ab374cb7d80b7031a3cdc443c4e91e5520c66e980d71d6200e40c696f92c19039649088fc81af5bec05b84ed1e5502e6b828eee816f02dc7588f4701723cacb878ecf1ba6164c0e781d50b22165429584e709aa13bc79b8f1b1c0206ac0c680d71dde14dc5d583ef1775035e2c9852b09de380426a8f1b09ce3cdcb8284451cbe3d0c14586192d9902e605b8eb11e565bb46d280b91e6e374c0ed81cf03aa16542778e010356063478380e501ae29b42388a6e9003230440040b989ce3caa05bcf47016e12ec05c40b7816e00fc71c40b79e8e17741f18895121a02dc35488870db11ef6a37872c830b01443fc40b7816e3d1c2ee83e3112a2434448886311321ef46b585930b0e164478d83df27fe39d40c28e012e3a3caa0c2c6ab103e17741e888d701e21b6c36c81e102ce5b9417282e30ac214f41c2813b11aa2364437887f106a56bc0089518816f3d1c2ee83e3112a243444c881f1122218c1e887bd1ad6164c2c88d231e360f7c9ff8e7504061aacb8d8f371e565c7470088d701e21b640f0818505c602dc2b386da816f164c2c385910b2a353469581412b7a02dc4668830ae3b1364b77571b9e8e22544868899103e1774b8d87692e3a134c795571d8b2616441ef93ff1cea5bbc2c28e0102fe235ab8dcf470b2616441ef93ff1cea1aac36d4d239e8e17741f18895121a224445d86a9092612640798e011a463cdcb8f971b0da61c6cb8e571f8f8a1f3c19087412e3b3cac275945aae371ef42c88ccb2e2f04f40f687db293a528a691cf470bba0f8c44888bb0d52126407980f7001a1ef4249813d112a243444c88151ad61f142c387cf0b221654b8d8d3d1a463cac0f6945b0e361d0436983210ace0564b8b8820ae373d1c243855507c213ec2ee83e30d52225448697198b265ba6b7486d8ae2f20246e980b5014d02e626784c301723802b8ac4b328ae5c4e00b85b327155c4627096f0ae1f164c2ca96e6ae1b138cb77570b851e38e2b84c4d507d559b6145966c977316445dc8d410ab6351ab83c19117115c162c885952e0702743178440ae031e7c2c256ff8d7a0bd2b7cc2851c711ef63de8f2b2df613ac70084e91e8e134c78d80f309ce3ac401e84bb277e5aa6b548898addb164c29540b9adde3c6a05bc0b701721fe2744c9210e591ef679b8b5b1c725c043de48878b261c6cb7f47bd9d125bb41d1817f110e380401d87691e6e5be46b587cb0f8a3d1c3d185df099a2cc40918b27103a1fa448c87bd0dfe1b72b76cf370b222cc4597855b15d92cd62c985912dd92c662c985910b2a101420385b9003a1102443cdd3166a221c71c8f372e062c642ad828f16352c662c8828f16315c0e1478aea966b2cd474488871c7204b43e587c52e0619843d15703874209e425d879d0dce13e47a183491d62176c1189677807e59da443ce391d12374c1d283a3073a0dec59a83210b222cc45978b25164e2c340b487530fd207cc1428887077957d602284ef025d3a263e587c52e021e9a5b0c4f11e552cd6b8087cb0f8a2d843d387a30f9e1d047a38e891e6e35ac59a871f16621f843dec6310b0e16442ca8b2f1652156c576839d0caa2c9459987530cd611dc3de4b619e6e2d6e2c895f495e72bcc5b08b570ace2d6a5b0c55b0ac22d82b80cf370b2616445988b2f0ab2155c59b8b2b0dce5bfe2988f2aadfb1d0429856fb8b2614ac79556f98b262cb2b7bcf2b1b36108477f56f580b60212b79c30b06855bbe2c985912ddd5bc635d9456addf040425956ed87be4ffab75c5932dd31c6c29856e780ba101a5d8cbb90ab22ec2b3fc6170bb259fab72c6b30ea20b92b71c20504b12bee2c485630da2166ca37872895e72bcc57d8af4adc313841f556df8fe21d1ab6ec05504355b6e06e80a8adb30a7447956d7850a3ec2b6ac5ab09315b4e35886b506b55b069e996318122185cb18481b85325b02408c12110362042b68c8bb10315b3e053842f08f215b2b66c905120e243435487fc90d3230c43456cb8ee618f448596c9908a4f4ab63c61f011e0a1421988ab10b2)))) (q (q (ReplayFast.packedGroup 6 0x38345ec8e3510a204fc70d48518c320a2c04785cf07a200e456e8e411c625c7471684bd28562144448889911260d2c45d881527be235c056863f1c1e1584b494bd99ca238c256ec3d1099259b49f0942a89bf02dc26f80048da71aa436c44df9c0a2c6476984111e5e04fc75a40d79ab6156c6b04007806e02dc00285910b2a0a3c05c88431026001c3128445088235cc04596db1d41001e05b80b9107e4f7c14785d5000a5c140038ddf01ae3812003d705054e1f443e28699016e02e441f93df051e175400384df0da637a226fd705054e02e441f93df1086225c14780370baa12ecb8283e309be13bc79786d38b221a349e1863d18f231cc30c85591cb9137e75a8e5901af18649e140078fa21f1434c80b70172210c44b80370baa137c3698443000d001605b80d709f600142ea803715ba02e469d8bd91bd35bb47974bd9816e07f42ea8037051e02e469d8bd91bd134ee42188970da7137c27a84f709d61b4a5ecc6170122137c6f884bb09ea13dc70b4add95ba112405b84df1c8e001e71180071d492b7605b84f709d6112401b85d509be1b4c44c8807908a02e2246c0ff025102e601b85d5051e02e2002c0d709f6201c01c8e390009001e0ed81cf1d4203a43498adc800b02dc3e887c50d32394401784df1c7a00146cb970f1d8a105477d400583b6073c00284f501d2395c77f40058b9e00e40038001000a164c74d8bd90c2e1a3414b93c312064e6447b84330d52123c2468eb909ee34ea72bc68b15bb03742c9859115b9394627596ec9c9303e41724e478f8a1f4434f480781ae201c71e8e231c73112470d4e239ae602da403c0d709f638e414b8e230c62137c4034e3981ae13ec2758e47052e38e2723c6171dcd38e606b84fb09ea12ec05b85cf09be38e47718e9b07ae1a34b3e942a9c73035c27d84eb09ea12ec05b8ea90d1a59fa70bc3d51076210c44b83e31d4a3ae45ec86a911ed382e2e78f0f11aa4f7422c8e01920637869cc96b2900f02dc2e787d10f8a389c34b93dd100e378448193992d661164b878e1e9be31644421883f10264f7c056863f1bdb05fc3b485849bd35bb47734de38bde012c120821a95bb2b5456e848915b1201e04885cf27ba54ec4034de18b9e164c6c78d971b26024430b868b27ba240c484939910265acc21996bf08f2350c2448d4e9ba717541074d838c4e09da6b9c41f0822106c760970f1b25137e26f96ee9a5b382ca328e1e97031af427b96908da73aa4799967b1e25035e06b84fb816e37c420a8de92e1e10846b940f78b26164426a971481af035c5c080f709f61b4c09f970d0f8a1f3c39f85910b2a3c4c29b8d571a5a11c477f46d381ee1b4c6bfc0b71af75bdc6b3d70f1d8e216620a8efe90033ccc3928e848da71c6c277945a89f73b9c09fc4ef2dd903de5c080d7016e13ecb8e880107a2174c01c80f7027e3b8c77b84bd0d520f8c44886d311ee07f471146d38b2616542f785ed1c92519475e413f816e174c369841f027d1b4e01c84bd2cd622841f1413f816e5c7409f40f79702035c27d8801016e5c7407b841f027f365cb8784111d8903de5c080d709f6200405b80f710b2035c07b8b8109f6200405b970f08223af207bcb8101ae13ec4008039016e174c25e83e3112222ec9c685ab0b4e1f142c981cf03aa1f3c30f853711b2126400580eb01ee398473b8e41083e36b402085310e8234fc0948e57035e08dc10e836105f20bba07bc5ab01ae2e0427d8801097a00e405b85d307c6224445d8537093203ac04888d90c3e185c44a890d1132205430880f71ace5bac3698777083e35fc6c18d7b1b5204fc1b082a1002a09da6b3c091008204fe094817f051e02b207bc5ab01ae2e0427d8801097a00e405b85d307c6224445d8537093203dc249813f01d64e64048842f112a23844868899102a161c6e980412dd61b4c3b7812902fe029c2b68479016a07c42cf88e91ace20226e9c0d7170213ec4008d4b816e107c6bb480190023a6a5ecc5930b2a17bc2f68bb79c8e519474b48019d725c7475284bf0d5202dc2e880910f8a1f3c6b58741176e3a5c20c85ed1b0e34fc72381ff00aa2f647328dd310012f6669f8e4703fe010404881cf03aa03fc094817f035e2f641778d4b1ba700dc70d4bd987aa2f626a5c2f9067e021c0668e1b014e08dc406938d04392f661a583611cb2386c142940e976f5c7475285370122164c0e781d50b221654a328405080e391c2dd80130092007c02e81ff1b0e00bc12088011cca0bd49bc8129067e06bc1cc836117b2386c1428e5890030f5446c80f9100113ee75487cf01ae1f1439f8b81016e174c01c8bb707c622644228f3309f61c947428d4b1c6208dc4734d4b816e35147288d3f0832366a6a2c5930b2a3944a328ec69a7f0104691c2552de92ede2648f3291ab164c2ca8e5728ca3b6227dcf330072174c3e587c50b2213241f18895121a348c27d8d3f1a8a15642ad86d31a962edc35186ab0d521e9c1ce88d51cd5348e26485d30b26164408084b90d461b625c0cb811a4611326d2c05d289135ae2c985309a4713bc7934bbb808a20c62f2938a9007394ca328eca81af035c401883108992e06b768f2694db12f4b768ea8910f189c3314859883e363a418c5e72bd9200eb768df881af02dc0e781d50976035c6fe8ded0356024442c8e0514da) (q (ReplayFast.packedGroup 6 0x3162b9fc47918bd5cf661582cd179d5ceeb9d8a89059a29c2b9dc2cf05a22f4ab9cc41d25555cdea37859eae6b2f841678a9881cb039439657338e025cc634a872d2e5f2484487572d817e0ad2b95d6d923b1244647789110d295ca60aa972786662cca605cc25058e302ab92c69323815c8e208919cae43181c0aa571f82060bcab8dcc3b18520e041c28c2b26fa2deab8ac13d28bd5b66b6c90272e295c6602e8408ae2b1a4c61b57138cfa4ffab86c4192359463e3b98c80a04f409c14a82932071409e8138297231d5c2e8ce841f1f315bee09096f9801a02b2b7bc1f501c55bae0788c72add32f845b3838b17a55b961658c54adc34b5c20f8ff6adb708f48a956d9a382461c3468295186d59a62ed9668a84700dca1146f7abc61bdaaebd4392bad54fe0f6953eab0b1f24ac253eb83da4faaaaec0c72ab925161458944ace71744b3953e58bb64f92b38c03d2ce1206e01b881a95f71f5c57d562d8b9e58b2afec2472bf9567e2ac959eabff094caff556b88f255aaad4d5ad2b5155a63ed9568ab0707a4ac154f188fe53c24bec1e712f939ae2ad8e6aacdf00dcb3756d580760842706c4c11c195b360fe96d8ad8f00e41f1539f8bb24e7a9eec5cf27b956c62ad95b0a97311cca5c459b8b12166aaf0c28b2bc1580e26e9602ad0b1fd41e64f2b8e2e3caaaf4c5e72dc1573e1c295cea8a71364a29552983ce54a2a5ac579296950ae1e8942a9247080449148f383fa23ca447c7e9111d395627295e89a8b351472a567f8392074c0745203851a09ec901567d81ba037c7a7567b882a106c8c8566d882a469ab32c3a9075e05bc1bc563f9f0a090c1278f96abc3023c30c8266ab97010409755c78ba600fc6bc55658e2e5592ad1c1fd0ff220ec10547818ace1e02ad0c1f72b8d566e3808304aa3305c42a74ac9959211fc23a8d2a95932b6c2388ac8a993010c040545b80ee0ca4ace545780ca101aa07c01f028a5782565d40f159611d42408d2e9597503c565847315c150de3148440a81f11fc23e84711599501e2bf857b096d4ffe2f98408a5871f342c981490a463f8603081dc9faf3f5c06f80dd1ebd3f5e7f780d5213902f60fa80bd03b93f3e26484cf228d3d2e7e78f4b258610647f04f4b9f9e3d2c7e884151fad3f3e7e792c327fe3f827e7cf4b1f9d4ffe961842125754f868df841723553f867f092d2a587107496153078822106c8d152ffa5fe10442079340a5ff4c1c20d92fea78703c472653b38bde086a9bcca85185a11e461a52c3883e104c97d4fe18842105c9614f4b9e963fcc2088fda9e97106c2078fe09e8f1b0417a4f438b2a03040ee4f3783d60562797c20507b617ec9f94f2bab42052c26b852292fb156ca51497b92f625f42e545718ae23c8e46f88be9e3f07cc0f58b5e9e37159489f4f07971e328c08b8b269def07a40f68ae29ddf0e84aa14ee38cea172a767c7c927353b0605a847b0cd6118275ec7c30f921e8a758c7eb0e7d3a360608e7783f203a273ac1f7079139ae0b38e5e9ccf079c0cb4e6183e211e4ae54e5f83ce066272dc2c705a22a4a722c327064a2d7a721c7e12b3531ce35582e290b3214463988589c1b03ccb424d8b81e603c473544b98b26164435d84b89ab7016c0404c738b2631cc6ad84fa98e7382c6398d8b1d6a386c2ea8e451d4a38345db80f3007636e440d8e8d0f3a390c7264e578d7a1bba726c03b27660842721c59102fe063475684e90b09362e6398e0b1b7231cc7058e0d1c3617546c58bb7007639147528291041e210c40e80f30b2604840c6852b09d23ab271cd5ed09f52ec65d88bb29c1b31cc70582471c35382e27696ec9b17362c27d4e019192247a6eec7e12991362e27896ec9ae714dcb6a966a9a8b214420a8e4c9a5b07f4479940712452ede4288411176e214420a8ea098e710444284bb7897631cc2d985e728ae2edc72084c71c592ede4288c73097616cca2b85e7176e17942218d2d098e3512639c4bb07d631ca6a2cef71bb23d2c14e8e0a9a5b17546e38ee31df63c7c22c8e0127c931ce42884bb08325bb46cd4bb7976e3cfc2638f16976f13342608f2291ab1304789485190a2164c2ca8d2c90a3395c5db8d8b10a223543548e431ae600cc12585d50b2612ec6a2821110822434b7448519c8635cc1258c7309f6396c6a284f110a209845f44c739cb6390c6b9824b1c7257fc6398d451ad71cec6b54bb7976e383446a4bb78b2616441ef93ff1bba397c73084bb099e12cca2b9713176d39867218d73049658fc420890d1a8a1aac2ea97189cbf13ecb8e8d44976f164c2ca8bb69cb712ec72bd6ed1a89393e20380132715391626b96f09c7303cc0788e391b161b1c6ee4e43ae1e3b043e287d10d3e1a4c2ca8cb51c7b11c46694e398b26164407580f30972362a711c60d0db1385e26386d89c1b5bc426b8d449c0b307c2388c109bbb164c2ca8ddc9a47010c6914df1abde08426f4c03b023d377e9ef86389bbb399ca328e429b17164c2ca8e4f28ca3b126bcc249042135ce2c985951b1651946bc4d5b89e214aa69dc5930b2a1012639c5930b2a39f4a328e4497b3092cb1f4add84aa5162428c73b09e2516a09fc05b2b25035e0d3812c800f035c5e54005800a001c09f8445016e35cc70d413f827e001c6ee44df89ba5bc209fc4df000e001471880b72e0a) (ReplayFast.packedGroup 6 0x48342089214af5742e4bd5908aa5fb5eec99f841125f95f0e107966f00663d8abe0d0b91eca106484857bf8462428cbdf93692f29310e61f8c4307de3b02bdfc25b055e489c349922caf7b11f42408a92af774b5434992ecaf7307c42cf9387a70e0382b6ec5f12db95ede10f8344af6b12042398a8aaf5b30f41688a8688bf5e94a47845eaf0f21b41835407820e5e1a820c85d107a083a22fc0af2f5a08cc82080af2f5a5e9461b8245048e090c166867d189a02fc62984770fca16ccb4487d10cca1f340f6945f0b3e070c09a813d11da23a4628889d115a5ed4212842708be2dfc1f683e1085207d42928453020a501abdad4032c42109abd6c0af2f6a0a44bd657b5815e5eb45f8828f058e19f460097b388e6428abd8c47717b55e5601b880f2c815e2601b8001101f203c10741b5858e5e520ced7890aa1066e0cd81b503395ebe01d820eaf5b5cf45ee50418522414c14782af20815e9ebd3973a82bf057c0db815aaf5710448484197837a065abafc7c90fa21f0c3e6975f29215ea62b3952927ea0672bd2d73b2f4a5e9e61b82c115555e9616197a3859e2a12b9dcbf1179e0b2453956e5899e5882532d6e505862992b72ca6305922d9a499c9332e762f74b728a94af435c4cbb7c5af0812031c15a571380ce5c4ab3ec41b20b908e6b3e82c92f2d02bebb780af04720a04bcfc2af04b15e6e299853109a61492bbfd2c3058e0b2454f53e3858e0b2455f4a79858e0b24562423994f202bcbb787c32efe0a04bcd82af27c608e4bc6579d849e08e48ab57998fc627e253cc0af2ede29e412b82af050159f60aa8a57065a2a6a53cd7990f865c6c33e80892f36093453c967d14fd29e612682c914fa29e423b89f095032a041648c24af330984bcc579bab564602bccc0892b520944bc6d78d17e15e5e0aa8c8d065a2cca9b6d36d24ee1a3493a5795980211dc603578d858e5c2e1618be6a35b46b415f93a7866a2d2a8d6cb0b0666302281cd70b23b1302e60582bf0586347a425c2c7058618dc6064281850240e216cd3b310960b624fcc1eb13f102bebc680af274e16bc03d976f2b5227c420a91ad0cfa1022b36d1bb2cda473abc9c3e50bd15c8e8d695a908225c8cbc5c29720515da60f6959ea35b40ac14b91aca7c7456414b902092674f8c49982c7059229da057d793291e02baba0c0bf077e5da2057d793015e5dbc33e832106f602fcb9280e913e2077cbc59740af27021cbc657918af21e8abc7c41920555e3607393a69f033e0411e8f96ae833814ba0578b857e5d8668684711a355d7e031975ea74f5d84bb751698e024e9cac15039a2d209fc81c576193e219f45655023aec20a0614b8281204522163f181eb110940068e0828122c127c68e08297205d27be655974519a50d568009357083e4b9a07ac3210cca27c4655815513de334c65a833b0b1207c43f080b516663234ab5859f2f160ed409d870111da23a4437880911f656bcacd80f50c3a0d52bc5c15519a632d43f081f108f21184458859ea6c73ffc9b18fd2aeb3074cbac82b4af1305ec0b883ac8a2b019428a840aaf0f0d8c17a52c399560b1455548539956334c599977b1969103642992c308195d0660f887518114f8eba0893314fd103633e87d1081a4ff400e93e2af0b1a3496a5781a2965e02bc1d3330d1a4cd2429c67d10a54b0e33e87d10a2a4ffc00e80c725853f3e88a8fcf2299452e349868f22955e06899868d22615dfeb8d8086a2ab473c11e9154aefb1cec2f4577b83d611c443a577980b6016418f567dacfa5dde81780d51f1d5dd63f0977383da167abb8c251239d5dbeb928c36ae474764b9191acaedb04eca2f53e380ca4b0ea8893e30569214e9ff8405003a031c961951106ce0ad210dc85304355dae10d884b05a55da6b7a80850fa200749e59763aec65cb2bafc30f045d5d1e0399746ae4b5c94347975eaecf019c20457658e760d22bb1c3672a215c96b9291d8aec34764b868f98aebf1a348df4885ab5e22141de575d98ae0c9410f8c48aeb70c9c58757338a6214cc26a96a0aa17542c2cf49258fbe5cca44fc4270e5a227c492575986ce026ca8857578fc22e22baac1eb10e95d4e52a82cf15f95a2657e82cd16211ace613810918690d5635985f106aa5a22ba8c1f317115d3e0f38b88ae9307d4ba4574da93a167aba5cb1105a22952ba3c07714e15586ab08a96ae8b07cc43a573582aa30ac1998b0cae572a141688c2aa7cf522c9f3888e90eb1fa443a888eae3707e41e6570798ae0b345ef56d998ae59561688a96a6fb1d4ca045369a14603547fa40afa04e5b64057972a97131ef42cf40afa31a1f0c05783c72caa45fa14ac583026102be8c68295186e02bc8c682950f865d1cb9a8b8906824df481b93692e0e1bac09690d303162deab83d41b239d4da68c687c90f861ea4b8391d4971302bcba3918d052a5d145c44c5990265afa5c4d037231a1f243e887c30f52475462c819105a22e2454c81f526ce4da4ac4971aae6b02bcba3918d052a1f0cb9a86e50dd60d24aa1937d025a40dc869818b16ce29961678a64ae9302fc0715747a31a1de48ea9745a39e1cec2748532ae871cec29940af8f921f0c3d2918d23b61dd40574e898e021cb2057c295187502ae3808e88800302bc00080aaae830b141608c08ae6b2f84b9a82cd2816))) (q (ReplayFast.packedGroup 6 0x33e409d979906f60e241c38d6124122f125d7c3330fa25624238943f19e22ebc09d83872f3156261999755113e04241be81352fde33840fa9588adb341448df568994b632aaacdca5b186d534609e8c03246348c40ae52118ace0e2c9f352098b021e9a52dd209058e296cb9e520994b619f4057970b0c6231345e986652d12182c2398c53223f07b44885089821e140a675c7df2e61302e0a284b69583466c1479088957b444488f84112281296e0da8069015e178c31887c30f9a302c16382c919d62b0433e87e5157a11dc9048a790e820cfc1908ab12eda296a904c2c9058e2b0433e8abd0cca296c23b8d0b83da5f82675cc0b058e33ac23e84730cfa342a675cc0b058e32a40da8c0b015e33ac16385e30f9a1f0c3a0833f00d20c843f297e3164d33ae3f282c700d218c42d786650f9a19f4b8c920919d62d145a686070d2a243c44e892129661cb45a38701042e2ce2675c5af0cfa5c643f282c700d218c43e697d728be04ec09e8d1719d6085e10f821704b1482619094d104b13c7e828827b1cb748442089208981706d403480af0bc618c478f867d0f8619943e68acb18161f9c72d97f92db21d0419f83212f5a5db4ba54f1f9e3e4c1e23e867d08e6317278fc0af0bc606d43e187cd1e3e1d0419f8c35064201a49d48b0ca3234bfc96b5051a60e464a78fc0af0c62178c0da806918161f9c2f285af0cca1f3433e971920a22c7c78f8c7b18c22444bf688e9115a4644a2f81c3027604f42308c4918da104410f9255042f085cb96519186425d7412c5051836a199405786310bc601a460585e50cb65fe463e8607237e4b4c828934098171f0c33287cd18a62c443f2847d03da24443038c570e820cfc190976d1879300e09e97f2836b300c0da91911816317e15f8bf09817300c0da9191126602bc2f187c30f9a317c3a083211815317e0da919117ba300c4998c5f18fd24fe0de893e98bf0cc4605c67d18be31e4be580ae980706d48c88c090cfa343468d847116ff5ff412882471f1d21d609d959a836b06d416391910cfa0b345ea8bdb08ee07cc49980af0bc618c43e186650f9a5d24bfc97070e820c84b748874836b2dfc1619191180e19f40da8c01126602bc2f185af0f8619943e68c0b2e921d0439f8b6b0642079cbfd97ed07da101447688e90a4e20944568c031602118408b81c302b12dfe0579191126619f431886652e922dfaa5dc1e7070652eabfed1bf048a3fcab74c65b2dd15fee05785e51e955fe630381f31221302e8c889330cfa02bc31886652e922dfc1618c0b036a301c5b586072ff12dfe5e98c4d18a62dfc30584732ff3079c48854c38fd2530c44757f78fc221cabfad7ef19d15fce1f797f18dfe1432bf7cb3f19f22e841c3975490e707b443957ed8fca167abc3d78710415fae12d821f068a0982be5d74908e25d145c2838b0cb63202a1acc53162207b4a1a57c3988a30fc23b9744a86b2c446298c3d189a315c3f2847710e546468c880aea6c750d49b157b38c0e5f2a8c8c5e504b6088433e93ff1e95424620f8419232104e67c79193083e46fa057c0af02720a3c14885af2f8619f4b8c90912f6642e2bf4c03f07c559d6299803f097659d2bf3d39d02995f962398d0a86d70dac0ee57e3a8be04ec64357e18c0e2442675c60719d5345e3038d16afaf07b4332847d1221411e380832d0e5924463f289110b3d227e3f4945e827304e461b445f820e077209cd7c308be5f5c82380af0272227aad9c155275630c209cc32100d204e419f8b0d186a4ea6bef813b184d04e62d787cd0cfa5c6409c847308fa317209cc2552e5a1f9c1908139163e2c6c30381f317121c0437f8b0f042e2c5a09cc7e704aa0c8403481eb027231ec30393ab18d6085c622870102764ea210bc2550b6e16d4b50814b063e042c8f2827326ed04e60f587e7064208c42e6953f2fbe167c01d8135027604e4476820f113a20ec9c682172e42109c8fd83e10a6614c4ad985e8913f5f0c22f97d7064201a444f8341067e2c4461e813b18a65f7e3f2847d28bd227e82397c32fae30ac22f833b064201a40668231015e1734169885d2fbe20f458d8b1f161e083c3f2847d0c0e1c0401f889eafbf1accbeec47d18691ace3598c4918f65f6e09d87e528bd5f660848c26afaf4db422f87c304b2411cb8d8c2b043e2c34beac325184d5d76bae8b1f043e5d6abe9c7e913f15f463b588faaf9f5edc12d57cd8a66127429857c381ce411abaec3332eb95efe2f883fcaf770abc12d50478cfa02bc22f90470522414c14782af0b5e56a412d971921225ece20a90a2a5fb052c18e50518da25882823c0af08be4bf461b4f519ea2411c20c9050a5fb19f497e828f05222b2c851567189d6035a97ec2310b9a5efc97e96712cde20ec9cb938d0d1a1a3c33e85af2e324becaf09225055e5b748fa56718d1a1a3c85052fda5fa5f3499f52fdaf7e5eccbe780b91086225cbe186930b9a16bcbdd92fd00ba102c99a80810a1e010499696712f015f3e34990a2af87010c040805b04b20d04b9057bfaf660edc11885cd04b65efc347868d2f8620ec41f939710be428415782d32bc203547d757bfaf7e5f3633e97b4af971f7c32057bf8b9a5efabd9d72b0cfa0b1c1648abd051e0a44bd957c9807e0842be3c0431ab55a0eb41883aaf8b007c040520da45a) (q (ReplayFast.packedGroup 6 0x2bc6308c5b0cf61f0c0fc83cb02725c6c1a3816117ae0c844cd8b0d0c1614c433e840d260a31ac62e4bd7ad420f7c24f943882c351f433d87c318c207e41e581392e360d1c29980af064205844cdc67317ba2bf45ed899b17be11f430387e503da2e2437f8bd72aca5a848aac49f0a6533fe23a80b5042d318633995612e8e021c33e8acb1fe631843058c3698c319cc67f8bdc98b7081c102972c8e5f4e948aa440d8e5e1f0cb8d83210cfa1f940f68c5b081a1824ad94c5b83da1f94349847718c24eac62d555598da2c32a3ec673186d4e9612393a4a3f71f0cb8d832123f5142e2859555090e0b7436451fbaa1a517a0b0cc2f02c20552397c2452ee105863e181f907960decb8d83210cf618248e7823323f65d7c0b0872ea74b08cc8fd47b18d761bca397cc35161a4e9461d941318da51f45bd472b8e5e1ec4395499b93362674a1c55619a162c727c2d56118fd0936b1f824d1f094006b859000aeab1b443be57538af21542ba7c7e12e9d410e23881e70aca410a635c3ef18d5302e2918c0b0a395d2699992cf08224bdaba0c5532e630744292570b85225c2aa2dc13b28b55cbe0f6813b1a9d5ca64158e66842f050410b570ba44e09ec8e057078da22fa21acc75106b15ba61c483331259536ea6d95dcadb70e24b44c3332ea9085e1f78705042d3e7e12382331f3d59e63ed945eab3749d4931841124a955a60798e4ca93b1354292547987162e0a962d2ff25de10549625053a0a651e2a3dc47117a951e68df823323e9455e42e883ca0a7091cb6d423b84a208ec12291568503414c14040af8ce602ba9d2c1ed15f61b443da95688337045c0cd537fa74a1ca28adc7e10b3d447ebec8154a08751e42cc4d53a7ea16626a7d49d0b312b0606a9402836b052c18f40f5a682091c8e140af81ea2ccc3e181b51aa6353cb8d833b064202bc2f18ac101ea18c43328b2316623bdc0aa4d539aa60b2407a8a569e3f05042854d4f836a523c6a74ef788fa0ac26a9c0f51619353e07a8d0baea60b0c1648a5299ff5e8cb9d4cef9732045c65f4ceb99d61a4c869828f203533ae809828f219531b65bd8117185d317e034825a970f51ec2ce4ae38f861f34540c33d0e8129c6ab082c315011ace5c581171911103663d8c6d0fca5c520adcc2505822b9a09cd713081903d6359815b036a02bc2f18139158230dc53880f504b20abc11c8a6481eb06d409c80af02b61acc2f18ac1076e173433e8acb01ea2aaa538c1b5156604e2532ca65204a09ec8214a65851e09fc8ad41398d66056c05785e5010e19f45658b7f17ba29fc09c8073051e3d6a492ccd302123232359d48f03690ac6303892482b71acc0ad867d010e06d405785e50b5e2b2c7a5813916fe0fb4bd0971308120ac400e937f14ca0784488828f17b62f5453887e50b3e22c476049119eb6428420f90828d2b1a54b97872e8d67244416187c30d6606d4b8d833d02b607e41e583210f921f4405f81b300d25d044a080152ec6077409a8acfafbe2fba488c7c30d6606d4b8d833d02b607e41e583210f921f4405f81b300d25d044a080152ec6077409a97df18691ace3598154915f01743d646b382b602bc31886650c0e244461a82c317dd056e0da80af0bca178c2d788af00d2056c3598ab3158219f4b8c867d159e2e1c1908c5f05922b8cbed8ab6970f19f43e18259079a0abc0fb96d9152e3c7c14790a0952f3bdc54b8c7b189231845c385890fca167c1da813b016a23b4ae4882502ad2b063e187cd06821d02359c1b50b5e02bc31885e5115e056c3594a5b881e466a359cab30e3601a4332860714b6085412c867d06425c6456596d921420a3c3594ab38676243e10f8258904f11f4bf0415b836a056cae08154843304ec3ef81092b3a1a4c41389271d11056e55987df0f8606d40fc83cb2e360cec4578255064201a411880af0bca18c43328607122233fc0ad813b0e023a24675892708e6209c0ae81e129ea19f45d6415b8cca181c48887df00d21f4433e80bf2eb233bc0ee8473026a33ac34a8ac10dfa243c10c88251242213c0ad96790e5d33fe3208c8a956702bc31886650c0e30d4488c47d223d22be0da80af04c20d04457863106420cec12d821515663bdc2f2866518be0b24bdd8ae30cfa088423e891127fe3c7a62fca9718f631240398ae182765f7a559c66514b75ecc52d82c9156611f46854a5b950e311424081e92fc122be0d981b487771f6c2b194a2836b06d452d968918be30da0daca5b036a2cca10bc8af08c106d652d81b5015e5a2410b85e30f9a1f0c3a0833f00d219f4646813b064207ac0ae882511122b841dd8cd3196a11c4a2f4ae1864207ac447892d0cb63582566c13b2fa5085eb44959b14b606d405785e50b5e085c33e97292e320b145668ae115965dec14696d8975f0ccc1928cfe842f19f4acd968914b606d403480af0f9a2ebc10b8d4f1abe34d46a987e9027a5ca4a2f4d4f8f9a02bc0da8a5b2b365a2433e8baf042e16bcb8c8069066607ac6948d2f29a2353a694c333241211c4b368d29051a04f4be952098666227c09e8cc6842f16bcb8c8069042e148c09a92091abe34d467f8325113d482603487e3066627e4678c28d052640ca5d7c5af0cfa5c6405f80690bc61f342998531042e2ebc6af8d3519fe0c9409d889e975f2ebc19987c90f86) (ReplayFast.packedGroup 6 0x524962815d0462044c0368471196901b633982d918b602fc3e88665109601b4351943885b30cb41998ce880db0334036411382ba4b140a492c3015e19cc33b867b0cfa05043e6811308e23434073884900d25c642988d288227057405786732586243c19092c5029219dc33d867d0f9a039c42480692412562c09e8d1480db01b467497f510da5622036c1ed22b623b449087e10b121c0408488731d121ca403693b30c0a0b6442696db02264f52425ca192d1256241c380692dee265a0aed2c5029219cc0a091ad0cfa0d248c88852829302bc0a092c318b64b1442581ed08fa456c47688cd058e19ec33e86650f9a0574190832d121e27fc67194390c0e209c60186310c6e0a5c672814919d905760f68141258a11f48ad88ed12420b1c3f0866502ba181c413872b1d1218c431b82970d964c1c676415d815e05049618c5b258a11f442582c70cee19ec33e87cd02ba212403485312b164dcc09e86311a2e5f5a425c1ed08fa456c47688cd058e0b0c33d867d0cca1f344d48c010c0e209ca1c8c030c62212c14b8c0502930524983d3071d79052635d86e30a660522983c57d0a6642c2962d48f258707b43398141260e4b1496153078cfa19cc983937f15662b2c646810900e62aaa9bfc67314e20502983c1ed258b050433288270c620a44b9251fb855e4e82835d5ab20d546460a0828d05264092530ca61282629423ded15b0dfe1ef28aac2c9129926a616182c71351410e16189a494e35cec16197a682b729c40ad4f378f9a052c79b96a107b650e41028209063d3cde33b867b0f9a0f7c0dc9439040a0c7a771d7d518a531be3ce86f48b33159408b81e900e611fc2cc821711d606f4b944c6da58a4642635c4a90d91056608b81eb071615a4496888911162094416815898bb04ec380937e98a3072c29049bd87be0f6cb5089bc98972dec1bf8c28989330ec615921116f505ae2bf80e701d259fc0b581ab008202ea621c1d701d12c3e3e487cd05d22c3c18f4c3f82965a848aa8522970b484454c4b7d90fa0d6a0b1c7e102c52c5e24f8520962707241e54b0f83a20de254bc1f5299d2a3e3e487c30b021b8c3d14a8b83da2bea4e1c6210cc526de10282090631065ea37872a82b3065c0ac49b5ab9e0e140b294e29313181c39549278cf23b8a436c0692ded216e3e6885a8a172e141c58c80869f1f5c368872882830504a3e42178aca045c2cc81b7a936055a0b0d1430d1a45020a0cc35161a085c1a78c5b017e1f940db930702c219dc33d867d015e1f340f697ed11da2094466850b027621b4493832528be3cdc03496f7131231b461886e10281262633e80bf2dee19ec3e68c6d10b7149c42d4927836e30aa436c13b136e172ca8283df07b626d44de851d064a149ca2f8f37137601a408b96f71311142e62d89af2872309c3e187cd043e0cfc18c86bd0e81085e3f2930702c219dc33d867d015e1f3410b81f32fda23b444e892110da249c2858b1e924f2c3c0ae884916262c7c0348b170c0e52ca436c1b7260e085c0f997ed11da24843f2867d124e21b40aa850b8c0e142a493c0af0cfa19ec33b8217260e05843e6815d109201a40aa81f32fda23b449087e50f921f0c33286072ff20cccb4493ab0e5618c41bd86cb0eea1e94637486d83e65fb447689210f921f0c33283f118925f0c30397f906f61cac31886cb0eea21b248fc3df07b626f4b5089b0842f06dc58880af069e06dc62b867d189a19ec066930702c208c433b87cd03da456c47688cd1242300c628884907e2085a424c21f02ba052cb8c831f03725a821a7c1b72e550c1610f833f25f9057610f825a82271c0409d833303d60ec447688e911ea2094437892111f622340ac815d060e0c1428583bd0226012c1a793b310920b92436c7a51895216e24f81498a4214740a4840888c30f7c1ed851c87e35944b0a42178fca0b4c61e943510b60864744938d2d6906e610483df0d8e172a0dbcc3502c22acc33b867b0cfa02bc332847d036e5704adf83410396270c0dc8b13161e25a452a80b507e2085c58b43f18f861f3429286bb0e8106e6adf81df2b821f9423e859f11da23a446688ad03720fc45458a872a0a2a3a1f8cc431862541461641b9ab7e077c3f2847d0b3e23b441287c306820f1c1bd81f7039657043e685230a4e31b40dc815700e62a120dcc1bd027630fc5be9043188106de3e181610cf619f40db84050a6206e45898b1f162e181cacc41b98a6211f4559959703725c6c1e681f726664bdc3038419152d06e63f2832129e25f7ca868a84836f19ec05787e508fa058455987c3076e08c433b867d0cca1f34630832118ba2c4c58f8b0f0c0e1c047448b89124e247c0dc81b703e222cc4368461060e0fcc1f8976a98c30f34b7181cb1386149429183df0a66127c2e54c5d83da1f9423e859f11da21bc5598321184e04ecbef806904b60854ad7815497af087c9d049c3ae321024110825682c721cc0b1810892d325a44b585ca936f26dc4dc85ca938327044e185ca97a31bfc3f28b890e5a06e449388b32971142e1938e8882c351f40b0973c82831c140a087c90f9a2334437850a93374fa4940460b8ea605a429e440da356104c8cd4161a8fa31843e1971b02c20cf4586840d00ee30d43e1971b06424ea2206c67d15fa2f6c5e8947b0fca04ec8fd4161a8fa))))) (q (q (q (ReplayFast.packedGroup 6 0x315c53c8d1eac2f16ec52c56158b5e16e43314cff8cd633faaf7c3a50cc21eaaad9c6230cc556b63e487bf0d3156ae2be87aaab37216405b55998fe21a7a091c5e1098a03ccafd411d8246000c08e55978c2e0a44b09511ba21a104488d550d87b6543259ec32f06462cf25fdcb6b181a0e145fd4bcb87022f2a690c7e50fb63482ac5cd551ac215845e24c1b9836308c2b08b7296e315945b84c5dab36317492e840f24cd232e2ab88ca8bb317842ec537b83d24dea58bc70f162d0c16386830490eb0cb443a540f8e1e503aac4c5db2cdd4bf638b92fcaaf70e74abd505f898e5a9a09bc13b026d4176834905f08224172ab0c5250a6154362f985ca836f07b40db550b802e007c0425505946e28fc2448a30a9c74ad420d9292a9b701749ff54d5a8821132a67c40f08364a7a914d5ef0db947462f984632e312f762b5889391be224a5eacbd517b945969a784c5229942ce0c68121001a029a827c2851a593e7e8278f9e97fb339c1948b4897bf2ff46044afd97a62bf41998bde90a7079c08b8852a09f413c8b2828b20652f56bd88bd49f3f48a4859828523a13816702847308fa303a7c0c0972c752dc62ab8b70847708ec7cf8f80a97317748ed50f7a1ca43dc26190ec8bb317642e991d8a96717542ed85e125d9146e28d8552a93b527426784c524f9527693084c724ad323e35486da97fb2ff41bf8b74846b08d4647549ba4aa3edc20f9274846b08d4120824b22a508d68df823523e93e667cc8fcb1f82106c7e24f999f32108420f928e9f335ce494b4b3b864e2cea7b2cf652dae3e62827c287209d117e104845ea45b1b1c9165279811e0a14b0d51398bb608424f8c9f10522428c14789f0968f49e45a3511387e22c42671c32d19c539161f8975b163d3396299949d0a613176acd841b082a494a57cc32d18b92bbe5778af8968f33945a34aef86662bba59fc32706662cfa67dce4519f60ccc59e4ba7a272130c8894b4b96962e9c5d4547d82ce156c733547baec211f4bf254778baa50d267cccf9064a2d7278dc1171e3551be21b87aca86b0a14bca541789d614ca9f4c26d054d49e667281eb03ca2bd2250c533094214c21bbc26b02de0e641bb4d5f84d60e6c1524ba38e9e059c2b0853c95f32e8c1928af89a6b54a493c94a099f7391467d4d319a6a34c46af53db8bc6395a9eac7e12e6e390a9d6c5750f450d5e16e8356a7571b442b1955ea7530e8415553a58a2205329d0c39305554e1e8f296a0a6ff015410e4ab98ad25352535c7d7275929a65348a6b070a2ae2436c86d29414df602080fd025529a61c0838b14d14dee0f581e114d54d669389355a66e1c94999535183e6167a981c3a126054c1e48b877a88bf117c01553038cc2505a962c3a10cc215f4a0b52c3a70e16723dec7e10f7948b608584b6958b055454f833314ad2ade52c852495630154bdf4a5f94be58d4199832d1561297e5628a5f064a2ada90ac7e32ea148263f0807308fe53c40e197b8a4071f243e193daa35b15f43794c039fde300c938447588fe11d46594aa188e22a828c8caab08fe334a724c6ab1c912bc63e487cd2e812bbe578832715dd456e190971b2865408e2b394da88bf1f44081845e84e309c404f47e78fce0ef280ec31b04aa0c7a802c5330e913fd6a8584249fbb1a3c9ac4fb1807e00ec8884f5f8fc60ef234ac6070fbe1a5277bd2ad0d1a4aaa6a7c30b04b534a669486930d1a3fd2694cff30d1e401268bc0c10f5934565308caa9a1b4a0c34692809a172cfc1938b4a975f2ebcb0b4ced8942148261fcc3f19da108420a8fdc99db3ffc20b930499d35e0c349868f26a933960f981e703da2bc2630d4330e91310e95a9293083e3f1a61fcfef2666106497b4c059fde4b3c20f93329807054c8964bd18be610125d3c1171a252e266908ba9070a34025a7d30326a210647fe4b4d93ae0554199896e968f2d240f08ba696731f243e185750f512c160f397a896031bac75e4a8f8f921f342e286c9094e00aa530cb9906fe326a52cc06108112866811827b052248b490a84191f6127fe27e85050d761bba4d4c4ed08a925f620f8f5e92ef09f43d0900084fb480c8c3827d22c125d61ee83d90899259e2b9854a90e7072c621486da6f65772429c5651a9d212e2c4937d12f91816140814082270f7c3b28a4080db18140a082c7022601b46544849ae460a3cbd5411382261816036867319a50b66148828f2039044ea47806d0225057608b8be882931d3ca3b411382820b24554406d8ce60504036811302922d8c1638b4c829301b43398b33022601b4057814105860b1c23e8b0112ee25d4a1c814916720d14a1987010c0e1f843328ef717124a04318863703ce14cc5a78a8f15e10526303867d168a19dc33d87cd121e21241908bd1168d044e08981548273079c0b297ed24f20d5a089c06d0ce62ccc057806d0226316c0fc87c32e360f2c0a082c302720c843328607029256b477b41498cca2acc30386730cee56b4ad488270cc6079ca098aee82730c8433d867d0f9a2c0c1a3813912ce11dca1c860717a230fc582411380da19cc0a0811316c60b2452f41138ce601b459987e10cfa19cc565806d015e19dc33d81410f8619943e682c91a162acc3038a5926661c042988c6106423bdc5c4863703ce2982036c1550ce619f40a080af2586) (ReplayFast.packedGroup 6 0x3c69788a71182368c78e84d50add180600784bb0adf0fac2108da687fb18942e543e99186246204bc58f0b16025c30f8434801f34bc2d788bd0bca003c7a0841508423b446d38f2d2c563c742f28e3b1e8217341f283e91e72110c6ea8ef11bae201c45543e98d52162c2c484bf1b46231445f88bb108a237c48a856d1c4605fc0968e02801f003c794800f1c6e17942d985cd0b1e16341f283e90ade110c6e88f35053a00dc2b587731e32180441d8843107e226c40988e327be3adc31f863d099a169c2408dff0152514c00483fd1d991806b6695f71bfd15be7768617085a22ac4539399108a23044818f211d2615bc78c84511ba23cc4791456f8b161634354856b1b46126c79a84c701d6593c6ff400f8b9a162c2c6841508421a2c2b787fd0d520fa42b583e5001e36347108ebb1dca01746df829d006e417c45b8deb1182369424d8231010203ac066812b02fe5e22007c6a907ae162c2c68617085a38ac45588a711521dd442288c11b46126c263800f000603ac41b8601227238cc70a964f1bb51ff62d787fd1c3a38bc216939912064f946dd8d6d2c563722717cd8d1dca58ac75d4e2b8c2e10b49c886389c3b3b84216939912064f946e2456f884210547a2856e9afb1354761456f8b5e1ff42d985cd07ca0fa4221856e8ffb35d470e8e2f2c5638aa2b7c68b279a518421b87fd0d5635f4b148f490ade3c449168e6c9afb36549168d7ca8c31014b8c8d990a1e36529e6cdbb1d920a74b6547fd8ffa36646ca850f09611ff6345805d2c523d242b78dc91e220a7401b9461116e37dc48687fc8adf1dcc02e868b0b1616242878dc5053a00dc31e88b712162384422856f11e605fc0968df29e933c542878f249e8b1a2c21084150b6e16d42e685af0b16163435483e90ad6110c6e68e331b3e3b2414e803700ba5c6445b843b11823d140154dfb89761aa46d188c51176211448a856b1c463c942778dfa9c4700ec7114f4581d6126a79ec46514b13c8eb668f229e6300dcb6687fb1bfe069c7494f23a93237fa790c29b272922f645e8d2e9baf163c2c58dd69d6f162c2c48eb69b47162c2c686a9092522f62e685af0b16163445e841d0836103c6d18f291d9a58a42878f1909861aa424988c1112a0f8c01c8dd0917b16bc2c5858d1d5e10542108e951b0a3a9c02e96290a1e3a8c35488bd010e0204118802d0082379470c84c7092658cc47348bd9d5e105474a84211b0a3a9c2d796290a1e3a8c354971900ba14542c78589019a030479086931e4622f445a84849e47162c2c6849b092603ac07984bb2b223792711ce2311cd3c8635485b70b6a162c2c3858d02fe07d40ee9549005a01046f284c709265b449dd456b8b16163435484bf0ad63c8c249456b8b1616243b984bf0ad53b5e02086a90b16163414e80371dae20ec42188bb1026124c24d84bb001a03ac77ad3cd01593b5e0208e072b1138fe2c5858d09861aa471f892a9d6f1dcc2b54e3fa94e124a216c58f0b16185c2164e07846202126f0c2492da9375e048842e9a5f34bcbb18eb69a5f5dac6eb8d2f1c0e010cbb08f490b1e162c2c680352f2a4e2c7a285af0b9a38fc20a868b053a3b5c798805d2c52143c79080f3116e2304bb8849b098216ac79e962d0886240c6f08ef4916f163c2c48841116e083c2428231019a020abcacd2f1c0e5e8c45b9794af530634bb897a79e4615b2bcacd2f1c0e010cbb08f490b1e1624bca57a38976162c2c488c111c25dc479084db1e7a5e860c6856caee3162c2c680f309295d862c7858b0b1217949c58dd70892111425d8f3d1dea0634048856d1b5710bc9cc88da9a5f34bc77a8dab101a375c0488e3f051e037401b80a89b57163c2c59399085e02446eb4d2faf425dc4bd184371e62163c2c48f491e8a1a2c69785330fe25d8420a86971b56536c76b57a3aee23d242c585891e8a1a2c34d8d54af435d8c75b84ef1e615e56347978381ba1212bb8d763088a3adabb5d7611b555d8e20d8f44aec310847a242e38d6a0b8aaf7c5832bdd5d7e3f783c6993b185c219450dafda3274286575d8fca1672a61c1f329855d6e36f86e5124d5d4638687d2aa0f1be43e68307042a0aea323c6472a0d482e33995989f13019c7c450918e161d027d2d205241610647d2440da10a423c20890b080ef01dc848840cae8f29cc0398afe9f1317ec20440779f2e3e242088f8a80eb01dc03a8a56ae831c4c291462d86d218b2b9ec6730d425ca6b9482b6ae771b0417855f18bbe57c2b9cc9fd13be5cde36881548d7f1b0c35f87d2a32b12fc8ca572b8986471a16ac28f0172091c41f885f05a95ca60618276a083410416a57238d721adc3e9570b84aa021ab6dc74f0aba1dea742ce8503b95b5e38487070b955ad637f872cad4f1c2c293873ead0f04f4bf8566f8fe65c6aab9c1e92ae51d2e3f2874aaca31fac3d1474b83e21d2ab1fc625088158ee2fb87d2a8ff1144418844c97a332b415d867d17a14596af1802b291a016c15d4fcfa2ca51fc7e756358c0e2fc28f3c2330486479a9f1c20505794ec6992935b0a6e4d3a88dd11b22614ba69d88118a5bb4ba426092dc989f5cac61b4abf8bc65a1c3314a8d951a313c16882c518cd2a365468abe95cf2b9c1628c7e95ab328c617837d19292a3656a82c71519313e62793e31a2545968b292eeac37)) (q (ReplayFast.packedGroup 6 0x20bc55c4c0b8bce4e2c00c85ca916f19e41ff846c8c7318e420d88b68a8b3a1c20d8e788a37003c35d86bd0d46146a28fc00f0d761af4351851b0d16106c210851f181615147314c0b8d7616cc25d95f3271611246ca80451b3e13046b845458b16163474c8ea31b6e03e424d88651bad147e75995f31b4d146e2c5858d1dda39cc78c80f9093622fc4528dd71ba110e6007858b0b1a146c21c85450d461af435d851f08c63b947888e6d01f2126c45f88a51bae37222a2c7cd0cea12ec0078c0b1766179c9c580192a1910e625d800f0b0e4e6c236972307fe2ecc1ee85e72716006421c43fd87ba178c1fe451b917a349400785450d761f3423086750cf2146c2e54d25801e34162f38bb39d4e106c79445458f9a147c29084631185146e3e4854503a210dc28d87ac8a8b006433887cd09761624291852108c64e2c521848112ba2ecc7a1854508992ece2e384bb001e0724a5a86f4957716ec2df83ff120527a60ba802a9207249c234846d087e075cba085ca918707440eb8ecf0aa522f621b939a8eff074c23285528a3f147c28e81d70f9a11b2045c32d22d1003e007808b1e5110e621c85ca801f162c2c4800f1995136e23487ad0f9a075c292442d83a6154a007c74d085a003c2c685891186136c1ef88bd0efe354452489028eff1d34216877f0af22bc23bfc4db0efe12ecb1148bd8b1a16249cd846903a6143ca5a8d5089b7230c3a6842d001e16244f4880707b6136c9cd88bd03a629243ac855289b710b43e485532d721d3446189670efe022c0078d2f0b122aec240857909b62b9255dc42d0e9a19c446189670b1215e46b049e992ce16342c485791aa1230e2c68589198a10b4682800f0e9a162440383db118627a445e48c3801e1dfc3a68d2f011610b45d985551a0a05ec40383db0a261f24b5c88c30aa6120455d84db839212eca00806907d6136c75748c38ce21f240dd85891486341c5e2892711862d7255dc7c9037616244ae8a6f1576249c52e88c38d92045c4614d05801e10b43a6858907be237428784a908d2345c338892712ba12045214bb38b1a16244b38af10a1e3312578c4690f5a1f24a5649678a9615343e494ec8e9b163c2c48cb282f705ec3a6477f885a163c2c685890efe15bc4b38d271a4a34cc24e85752d85259e46e856f0efe10b4007858915e2149c4b34af1945a28bc6a388bd0eb2249c25489b58af2152a4b3c00f085a15bc3bf85890a665f344b3939b08d2074c1ed854d117a15d452449678ade5f34299842d0f92259a3bfc58b0b12332c2c785891966003c21688dd0b121dfc9cd846903a60f6c28788bd0a9a241e2b98a2c8eff10b446e87c90efe12744b3477f8ce21f243e6800f085a23743dc87b30b1228b45178d43124e12042548ad30a965ae42a986c90aaa2ecc0e4817b05ba3414ae7838510f2500449783eb0efe18c422749038952249a46ec58d0b1210b42c7846b1a4d230e16e89b4917b11a49cd850f07fe074c3ae8552900f2bc4234475d8eba1d842e547fd8ce24e6a31ccecd081e3aba300c0c108d915be2c585891995136e26784c31be64df46ca442d8b1210b42c58cca885b163c2c484371965022e300841b1b6e18042b784db085a34bc045841b1c32106c2108d8500ba18e46f284eb1dae230a31cc41b0842361431c805d0d16163c2c496cd108622e49f784848c73106c345858f0b1201046f296cd108622e4bc146018ade10b40458d2f0ba2003c27383eb2716110c0168045100e10846c68d711aea0a74b1896cc8adf10b42b7808b1a5e1744300863909aa3c546fd8e328c7315bc300800f07d61ff2300c421001e34bc31c84bb099a0fac30046399a5e1744045868b0ee63adc47088e3120e246431c85ab0db522d6021952c8adf136c2168d2f0116106c34585d11d5615ac3b98ea31c563a6421088bd1b09136e26d842d1a5e022c20d800f082a108474a8ec91b1215ac6be83ea89b710b420d800f082a108474a8d8909ce0faa216cd2f0116106c26d8ea7085a3c942b58f10885b136c045800f1a5e10846cc8f1107d6110c25d8ee51b46219421644db9b9234bc045841b1d4e1a2c007858f0b1210846cc83eb0976136c7928eb711ba22d4bc1408b811615bc20d8eb29187588c751456f811615bc20d8db71d32375c46188aa916f105474a456f883634bc045856f116e36dc20a8e95120610846c24903917a3a8c6d188c51187211405c8e18917b162c2c685890a1e5b9c21b8d4c916f111c20d8eab099a12fc6f28ea3082a108474a8d8528a616ecb154837808254b22b7c08b08363a9a045c00f1a5e162c2c4856f089211140458dc91e4a3b946eb88a7118223842108d9907d612ec2b68da3031a3c442718df68117003c04584bb07d634bc3fe84cd084218023fec4211b3d022e0078d2f01160fac3fe8807884235b23fec3eb0ffa375c2108d8c8ffb0fac45388e10842367c1f5858b0b1215b40c68601abda35c2045c58b0b1213bc26a808b117e368c6e28f151dc237cc6eb818d114e025e470856c8117163c2c58589114a237c3008dcd1b7e36bc2b6842f012e063c0458db31b6a0a846c1846b29ae34aa300c8df114a162c2c48dd71dd25e846f5456f9a5e162c2c48f2d0c0237543fe8dd71de2110c79c856f09de13547018f1d031a5e9c6d1456f801e15ba3fec6011e5a) (q (ReplayFast.packedGroup 6 0x156c2ce4d5193a63ac269cc47d1a725fb24e9d75b1ad91f566518b8f07da01a45f38ca913a61f543f8946d195634e6476889d1a71274eb8c9629195201740428043025a2e3c33e8b2719463c1c385970f07da01a44eb89d31aa235a46578d7106421ceca0187e5280a32ac32785e89ae31d046b6c6e5280935a65f381e100d20eec476889d1a72527c6554d51a22244b420d91409a8f146cb534d3988fa5652699c1410d3106d638b81b49a5f15049164d2784de50ea3ddc4dd0f75303640e811c8f771aec2a084b68e57087c15d419982ca0e140cc4425a70e4f4209ac0692fbe0b340f987e900d204d409d847d0b3e5d14476837b113a248460681550c0e4854212872b0df21eec1f686cb104e349cbcd86310eea1eac6484c0d8a4e30345f44d27ad4201a43f482cd026a11f4a9f810f2e8a0dec1db8d2717d2149c26981b102aa0d245b48607031641a2693c71703e61fa423e8069181a0554b99979b0c0e48543dd94e7104d30360f58527197a167c18288ed191220941929544958f2b1c54182d118192b1e16682cf158d3496a1386ee9a0b1324b634d038a82395267cd59b2e4531662c9953685ef1b0417b4bff82961c5c9e8831f043e0d225dbc6a901e6524a5d9d39d025d2aee2ef96c494932ebc5b148358bc25b1a3bdc3b5027620d2367d1cd099a474a29fc6cf0c6a1dea154c59d055214fa51dc7f5078d28b61d0975e9423196415349f98fea5c6a4f4c5af0b761bd2231c7f308c5264e6068b7906fe09ac5ff4981867a1c343a349678a8612c2403c5db100d241ea4e90f692075c1c5fa42e381f20b8a46ec5d50419230e94b928f082a4a3245ed7e703b922de226963f08a9161e2c39112912717842ea925c90f7174ca5c487186624e9a419c32f1a3d201e01b829d2d81201610393e290071c3418d47918bb6599cac4477fab1200dc62c88428ec3311c1928b1c8c77009400a81288b0f0edc72243f9a2864b9426293468437076c0e7859500a303a4565404d8402023c3fc404b9c6a1e446e7804d1d5a012c77584451e76562441f93df2e0a397430c85db100e18ec3478f028097012c6d0804d1d5a01442ef8f3f2be63c9a028cdcf0122012c6d0970f1d960f4c01b880703fa083c42180050ec2201402a83f90436014479f43f9976e02da028c77f100e00dc1078841121a210c40e883b11764e5c04883d303fa35a42c385950ec2201440d95fb02421b6caf8805500a6014474881e10302202441981c711d221ec4388a6b2b5e5a5c73895cf166a50a478b8e5d092e0d841fc8d028437210cb878ecb07a600143b0880500aa566a026cdcf006e201c2f0820f1086225c1f184bb009a3cfcb788f17098a0012026c4cf09863c9c6fe971d1e2d012e6e7804b1d96106405b404b848a012c01b88070b261654a328e53009a3bacb82821b1cb9013604883d501aa012c01b880703fa02a440687f90ec20012025c5930b2a012c0268802905f107c05b4807851e373a3dcc5df1be2323a3b0c0f301e21d823c8c247016d1dfe35586a90ec339c459a8f168e9b1b9c75845a181e6131c133c6a90931086e047874d0b46168410d82668e9b083c34b883b0b4e53da34bd683041d19d63fa86988c73032c7c4456f8ace079caaf451f80e6055a28dc6e90dc2172a233c67b0fa510e6a38869e82f305e44f4400f801e1d320e0c8930ad9003e2338d25038215bc21c800f2a3a1e442b986f488cf15bc0e0800f0e6e54743c8941a887f07e41e244398ade003c35d81c10f861efc21b840188d21dfc9cd41c1801e16240e0840108ce10e435c86bb0d6e10fc26d856f11861dfc290939b09d219c46a186930a3510fe2c58589086e332a21cc1c1001e119c21c84e90b1232f221ccd250802147c21f84670382161c2c489070871151619289f8887f0f7c1ee83db100d10e64938abb12061d742e5843f273610e43e9451f88ce0704007858b0b1234f427984e91765119e2b784010382003c2c4843712ce2bc41ef86bb093a0ffc2878a2d08ce54243b0875d1816178c2254467801e19d46058bb2880310040e085890b1a34e42c585890b1a353421b858b0b1216346a6800f12ce135c2708bb288c70cf473a44018b1a16240e08d390b1615cc6a641c191ba100406081c108c6003c2c585870b1228f451d8adb1aae1c2c2408d550ce25c8c3e986970bc6188c2e583ff0c72111423444638b1616240e0840101822b6c25d800f0902355433884630bc61a5a231c587001e162c2c480c115b612046aa86712e461c6c9d186ec88731f1c28c877e838310e420081d3296a161c00797230976070437685331a09070621c843708d20ffc1ed840103a652d42c3800f2e46075c25d87b9038206ec3d985890e164f243e987611816118c29085430899118e25d83ff07b6302c21b86cb0a1e259c2bd882f0b96178c22744398802075c25d800f0f9a19e433a84670a4a0f7c35d8c0b0c7110062b788bd087215bca37850f001e100423189670af2506a200c56f0f9210e425d946f0a1e118c2a9817502f207240bd89672d7219c433a840107b622dc00786cb0f7207040dd87b30b1215e4417802b0a8a57cc60580450a36147c2108b5d19de35c2417ca491302264c4178a108a8b003c39d85890a8a113c2f183cd2a1a1af428f93d119f2346a2dbc5b70b8e1bb2417c569070a) (ReplayFast.packedGroup 6 0x5c4c9c08aad1cba02140218041029617ec18985210a9203a49cd948f2aa207d41a48ba51aa21f5468482a113264adc5f44549995a4e040a58e5d0a424fec7c483db2e1e081431c97132a1617ec556827529fa59fc074939b291e07d41a48d51075e0dd43df85491a8e398a1b6cf8900ba081431c8cad2e264e045568e5d010a010c020950b029617ec18993d12cfe3d0c0fc81f5273618bc1b6852123ca06e4a7e83610d9e1d2457e8cf129c64a9a367c7450dd21eec6be8ce916e90db6b8986391f1232b49c0814b2cfe3d0c9cd81f503f2077c9e8805d07b65c3c5568e5d010a010c020950b0bf60c4c28786cf06da5544b7f8f470756264c3fb82ab0a4e18c422394df17e221c43498fcf17d121c69548c1316e2306a1b6d4fd06da1f4c3fb852717e233ac5e746cfa7a2081443885330d9e0ba41b694671cf21f4a367d6ff0afa140a1b7d55727fe0aea189d70f07b639c410286391f1232b42fd971327022ab472e814b010e56341b785210d9e354418981f917fe0d249cd86c71ce6519a189c14b06260c6c5b18bfe86270c4c8f246cf8d9e39c46569381029639741b785211f12021c02e80850086542c55697130bf618e407481f52736537c22a87bb0b0a17a458b94668d9f39c47c497130c7220cc73893811cba021c02e80850082010c1b786cf1f122a5c1ed82050c7217ec656814b0a421f542828cd3166632fc78d8b9893a7473cb1092e28d9f39c431c8f892e2620cc36747898f2a1e243e94833888e4e6a367c3db1ce2081431c85fb195a4e040a58e5d06de14843ea808700ba0214021804100d214141668f8907da1b3c74688328fab1aec5a5436f9ce24e0431c836f0faa274c5da8087291e0d225dac5fb195a08141ed93d10d7a37445a5c5e31bf9274e02e8085008601047388f8906de1f542998cad0a1e140c25d97130c720b0c9cd84471b7e5884b9247d5859a32b404393810bf6149c40189d303ea1f524e9c63901d120ce5958d1103da34e21b7c0871ce24e04419836f100707e49f8436f9ce218e404380e907b65c3c73886391f1217ecb8993811cba32b40a5808700ba021402080430a1e20cc293836f0e3600b4a85820503ea200c9e888712dfe274c1278243233621ec86991db23922d2c267832f176d274e4838d131a8521c63f589d32121200e7388f89155a5c4c31c8087273618bc1ed970f0bf64e0472e8cad0296017404280410086143c419852706de55440fa820506424fec39d8803280a37ccbbe480387560aac223887086df2ab413a836f03f22ed21b7c1dd06260dbcb5e8802976b07d49cd8bb510060c8439d873d0fa64f243ad858510e3334c438944f048e3f3a5dac20506160d84174836d0b961f4c3f587370bd2111c6698d13049e090c7e79037231a47540c88bb49a27241c438cd491a2648445da48339ce232b42878f89010e0174042804300824e0472e8aad2e2617ec102970f07b614cc419827510e22ffc174836d0b961f4c3fb8e798dd6140c3ca85e8906739c46568f89010e4e044198d1f9d1a2ffa5b1ceef1bca550a438ce8d1f1120ce0438533291e39c49c0830b09760174042804310e22d8c68f8833057e39e41239171083645da438ce7127020c2c25d8f8900ba0214021955104f221c43068e79a2fe588492e4e739aea1d22738c05d1cdb555c9ff82bb017e021a731c6bf096d39762fb87172c5109c60bb82709cab1f943038ff49ca74b3c99b84cf2259391689a84c5265d38ee1c095dc9827304c60a4e378ace079ca774d998fd61d043a386e70a5506d60da83429b1317dc38596289b0b3614bce8d88846738dc1198d989c6f40fc12390209c6b2fbc5f88aff2b1e2da2719c67129b51cbe3978bf09c5f178c39f4e2b8c42188c3e94c1982760cb4ace4c139832567c6094d959b2a0f2a711c6510b9538566158a8505962f3a573ce1515cd38862f18e1d8d761bd2573ccab15ce2aaa70ccbe9059e2a8a70ace15153e0b3c5f34e15859a0b445394e038cbe19342e54dff855a551c6c1415b82b63e126fed4390b96189c15c436b9a1235f422384fc86270c4c1b54dfb99de2cca60bcbb51a26350c9088d4896eb307c60b8b0b1e362dd26fbc7bf0d9137ce2fd820507b619742e58f2f0d9133ae1638f0719d51b3ea3982470d9e433a684c4470a092f86310862729952f6e2c2844c90db1f6c2b3886c97974624147907896cf2f6c5e98b6724222f825d2d4fb055609bc1d58dc91d612e265c48bcb174a0e2c6844bcb86fe2f2a6f8ca952e7e31e26f5c5b12c89379631683c10fa5376e6468b33064a32aa6ead197238a13148674dd1ae4a090c9b64dcf8d7612da676c70b19d937363e687c30e8d1766a5985d9233a173c8cd4dc98dbe1b942e54dc5873e50f26dfcdbf0d265e126dfd2d30d1e4bb24c0c7f3130120ce4198c2495cf0b2c5f84a79ac362b9c53c96549b774e0415d4993932658041c58bfa9b6f4ae477b4db58fde5ab26d9cdb3047a091c8ac4db3a3b208cc8fe4daf8e1614826d3c2bb0d42368605789c29b3f0374b204d278b82349a6ccc23d206d36560e682ba9b1b1aac1724d899b0a454411e917e9b0b091c8f34c518f8231426bec6bb07f90d363e087cd0d3d09a61a6968d04d102666c18099057535d61278243239d35c609e92312d0d35b605f82ba916322c43a54d6983ce)))) (q (q (ReplayFast.packedGroup 6 0xfdc2489085091f00dc048952a88571aa42ef81fd007623cc079883b108a22ec24b849907ea0fdc41c842b0ff10a561ec8983052a44448cb8fb10b8a00a41ed83dd07be0bcc17a96a102f6123c1ef83dd02f61b2c1ec92d9259226bc4d39293073226524d3c3df07b24b6407989a70baa4b8a4d3c81b210926760fe85db0c2e56ec109448f87b2465c0fe83df25b20f7496483db257e260c1e7879b25ca176c30b89e513c6084c24783f52b750a562e280290b6a006c27b82950de9260e4b980230036260c040498f8bc259da4c1c99d07b20f6c1ee83df019a263c8cb91b3234e51748198039012202a44068815273222644c196c6931f03344ce89730052008c1ec801b07ba0f7c0428231134e4b2496c85371362263c27e812902fe4214bc480010b4620349cc966a931f28ac6848b63131e28ca4d8c3df07b24b64014801b097613040979110934f25cc00d8023010a08c4066802907be178401f820f1086225c1f184bb097a132c89b812b02fe5e24853499d80520f6400d83dd239a4b8498d85e1007e267406690af012202a440a889907c612ec0978b74933b2ed44b947d58fe6502a3ddc7d50f7526564c589fd13ca27b429d856e9307168c048843108b246ea098c02907b2006c1ef84bb28ba375409881a7239925de3f983c692e70f6c1ec93628a0314043cf84fc92d717c49bf496987b20f7ca4492e7228a13149a449378e82247e3e387a490532824b508a38804f26d401383d90b0622da31bc3db07ba2dc203fc07f291e275a0cac52b2d6e149203fc9d712ea25340ca807f2a42262c4f98637059e269231bc94d13e607dc2aa94132b7e27f40aa870116261f6460989db0cd6163c5f989cf13da5794474940c88c73714ad087f3068d01fe0ca89d712de01fca09898a858307dcadf407f8b6a0b044a68c13004e170c1ed83df131627f44d789db139a07dcb508ab313c601fc4d280711052055419e84632d0a0e5433189f304ee18dc7b2482980e207a419a94d08583253460985c500520f6c1ef8bf305ea2734b508ab3132627f44ed89e3134a055409e8071066a27b423c9678832b275c4ba894d032a0b045f9896f105227342e2802905ea304c1ed83df2d422acc4c9891f00e2269248fc1e313b6273c4f189a502aa163c05a83b302ca04f419a9512905325bc1608bf3129a304c4fe89cf02760ed40f18165070a276c2c780b50ef6202447a88291572277c2b989ed1cc227922e4c7cd056d0b064a681e3182617142da85c30b7a0b044dc89c70b1e02d42e48ab31362270423c952911ea247c3bd896a923f0f741ef816702ca26fc0bd89b28b93253416089c70aaa17244a6899d182626e405a858f03c617142da85c30b7a035406e89c10fb654a447688f5104a01fc4b4891f0486500c4dd8573137e059c3bd89b12e2a26f248fc3db1f160fbca2d891e8b93267460989b9016a271c0f185c50b6a170c2de89c108f21f6c961807112d50b06a9082c0885b25fc0bd89728583253416489f2832b05fc4eb8975129a37cc21689af032a0b245224195929a17244d7819500fe304c0bf842d1a72065405281e30aaa008c2de8937067a291c2ce88eb105652ec16089952d5e08ec4d242c18582269a49bc7ef0b8a00a401180270b8616f4179822f132a544413b81cd05021e841e54195814a05fc21685551826171401480270b862acc179899504ee15f40ca8d3912ed17263f780270b860f1c1cb87a104ee0a044d7442d804e170c2169685147607341cb8277295d10b63f785c50052009c2e1842d15660bcc4ca82770ffe52bc3d09552885b1fbc01385c307ba0f7c2e483cb072e1e3413b8d11085a52ba2e4c673039a073c68986a10fa60c442e4419583c6288c5098983145e163c05a83b302ca354449b81949be7275c6e8c3a12a6135461ed83df027604f4502ca052d4228d24a7c94f2d422562526c7e10b2d291e6a88a470fca29326a8c7df0fc229126a4c1f72b6d350e0fb83a3289934e623c8483144d347e3e482b890db0e144364d13804e170c3e4875b04ee0ae2688c0290046009c2e185bd2e7a09dc0be822f295e07340ed81d7079a0c44a484d0987ba0f7cb614cebaa0254a2589c2c9135d26563f78397162651424c7c98f0ad2159c517498f931e158c4ca44618e16118260dc3852bb926d61ee83df0eb226d2609c67d07b60f742344bb58046006c0404ba5a69613148a34b7587b20f7c9a292e1098a44fa5b8c67108d12d8e0b8955895fb5bfc8f281070265264e19e870d0636072c9f848718b5e16eca58463995fa2d9a2a4d3812aad04d609a869b026a38ccb8785491b121fc4ac287d28a9304d431c85fb0a9118e609a970f1c665c64aab93811cba18e4556862706da563413b814b10e20d841b4831b0fa60f041a448718c725c64556955727020db409a8e332bc656344c99719155a189cac6887104ed264e313827707b64f441748e2290e35c64aab93fb2e1659fcac283748fab0e2cb0047bbac1e580231cc1351c661a7c09a8e710c7238cca7d80872a4a18e4a1f87ed0fea0eaa367c38127551526a43808686db32b4aab96e6826b017409a8e6c86271d643a684b6826b021c65693811f120db49fd8d1f27020db42a48803195a0c8431c8313287e01a45f78aff17e22f9c71a81348a930db47c4805d07b65c3c1028639195a) (q (ReplayFast.packedGroup 6 0xf741ed944708ba12240aa842d885a18dc2baca2912e6288c4258978885b112c2168581144510b61ed83dd07be265426d8959085a28d222ec44b07b60f741ef8a1f132a18dc26d8a3d12b610b62419504822705242e285b508961bb40aa83d907b60f741ef842d08ba15d44a886d11332044c2af92db2582122422c8a3909b628a24a8c3d907be4bac96f8537132215a408945758b8a16d422586ed004e05541ec8a17141e1b442ae92ea88bb17142da844b0dda009c0aa83d907b60f741ef817b15e2285c50586d1288d10b60a485c50b6a112c376815507b20f6c1ef842d25be4af436884591452265431b89630902293a216c5c50b6a112c376802707b20f6c1ee83df085a511c2c2817b1416284c4ca863712a2120c50a442d829217142da844b0dda009c0aa802900360f6c1ee83df0da2131c50b817b1482122451c84db145204ac2ba41498b8a16d422586ed07b20f740a49739259905262e285b508961bb41ee83df12fe261498c84bd12d215ec2e285b508961bb41ee898507be4c6425e84c507b64bd4779931f07b2113c318800f02aa112c1ed83dd07be14b4b5084db130e1f5c21689a7147a0524511442d82aa1f5c2168971140607b4b6d94250b3510b60aa87d7001e009c380884b12f210b40a4c45d02925b6a425c7011095261e525898714121f840f68af8930b112cb9c497f87b60f741ef897f0986103c978497f8b8a16d422586ed0052006c1ee83df26321314095912892d30f641ee83df25964c54261932292ab1c04193872891971f1c3d346cf858e01fa013c9ed0896277c0aa86cf004d212e1968a8a8d9f01fc2e1c75103e61b3a2cbc7e112d2165a013c9fd136a009a045c7df0c0e022a248c13b065a531cac14461a106118484d4027804e0f641ee8655089d02ae22589de804f055422583db07be291c0138a31148a28fc4658557146e5a8450380ab0b2e23b4490807f0e020c9c9f3872906fa0dfc36589c52bde265a055c3db07ba0f7c26d8580804f27944f68a4702aa112c2488955132a009c3358a1b1196155c03f8973064e522c47686870155009e22589df148e12444aa802708ee1d4c2c583b302aa155c2cb88e90b8623ea013c995076605542258a1b119625cc380884b004e26324aac7530b160ecc0aa844b07b60f741ef89571196155c4ac894f0e0225fc47d88e9149a11dc26d895492ff19ac609895492cb421c85484c3216d20e63308d5e8aeb11642ba45bd889614ca2bbc7db0712522ca1295708aeb0f641ed91230986442a230c4c32149112e0aa857708960f6c1ef84612d4227b42bb83dd09b616043f085750b7a5dd42cb897f0ab6009c4b245bd8fc216242ba83d907b60f741ef88ed11d220947a58069107225fc4b885bd130a25e41da86070cd64cac987853b11f520e62ba83dd07be3064501883926564c3c29b857d267126ce0f6974c88c311844f1458188e211f451345758aea3422230c581003600a409485070a6211824bdc7ef2e3511861ec83df2532118427e45818aee25bc4bd858113da26cc4a68483089627ca4d9c3db07ba345c01345818aee16044f6813d07b20f7c3f081ed27aa5d34365908892f70c846a18b4c88970f641ee86550afa112a414c3db07be1bfc41445778aee27f24b4c9b308fa293a2bbc96f0aee01fa2e1c3db07be1bfc380842a8aef05544bd84bb0b8a00a41ed83df066607ac4f692110b86262c47688f50aee20944668921111a2794496855906f60e044e7816f12d2278cb5082f3292925a63eb813d1c865c5cade96b52b3a1b344b4497b937a275c5a689af02aa25bc0f596e9111623c44f685c3a916156490889e50aee262a2dec5c50b6a170c2de83db07be1bfc380897b2d4225c24e0c33502a926f61db807e937302fc39549b388e218dc51449b1866248422bbc57716c5269e1ed83df0dfe1c04502499587b60f7468b442d87ba0f7c2164983870a520a4b9c3db07be2804b508a1c929f0f6c1ef894e92d300c407993bb103222ec24b84192d0d20a638088289073181c50346efa60e23aa248c2d100fd122e51b954b12b111862e285b5235a1bba215c9cd2d42278a1fac12f12d10c662f097c8830b1c3418c4055a53a104495a402392e6006c011808504620204066805507b20f6c1ee81850bc200fc1078843102610ac20883f5263910ae02a83db030a00fc06683d907ba4bcc1fad6bf08190f3eba4840f08364c120c2d1a70822473a098c1312311025604a8184852b16342c5849a80ab260c01483d900360f74964919700aa12ec14a9085006e02441e782131086204c77a43cf8b8a0f642ed85df25ca5a44973429593060f641ed92bf07ba4b241ef92d9232e01547d88969097617142da83cf07b20f7c379969108c20fe44f183f50916267202ac3d900aa4b9c14a9197130610ac27b89de88570f640fe89730046006c7d89111085620ec70395da88570f7c1ec92d901f21ad41ee92c907b64afc1e788bb092e0fdc3fc8091210901561ef83d925b20a5407c919707ba4b241ed92bf079e177c215911100aa4964248820d04924b8a248c3df07b24b6435a8841121a59cc971405587b20f7496483db257e25cc1e78d3f23d60154842848f83fa123a14ac3d9079e0f6c95f83dd25920f7c96c9197246a0a5497385df03fa171401482f305ea5a840bd89e313ca) (ReplayFast.packedGroup 6 0x158c578c55d19952bbe65e85911577156465d40f79bf2382425f84c91bea03dc6f34a8f951e5bb46e5828f1c612a3e5788a8f15760e9461a4abb95de2aec2ae8af119ad2aee55d8af195de2a3c2c885630aae33441d28c3295df164465d8aef19862a3c1d28c2e95df156465e4adf98d215646314ad18ac6155c63b4abb8b22332a55ccad10ac62b7a547c555039e07540d74a8b9dce14dc7894a71827a26ca535c5d10baa3902384c6a90d563a9459a8e648c8f1c2438387cd0c8e577a527c57d0dce4ac2442c8050276085462f8884949b1f6ca784a4b8e0a3c7a523c6450ca2172a522c0f3098a125a521cb970ac2332a520c7592f2128fe3858742947b178c637406580ca3f8251cc1f50afe28de50681aa819303240154a35864e3d7a519c46b1f110aa60b381e7055128c60798498945f1d643d24a2b8f9a1f0c3a04a29808a0404271812e944f17ccb1d4a25a71a4eca00dc01b1bf9288e00d8b4a9443006c6e44a1f8036380a438c01b10e1287600d955a9437006c6934a178036351a28dc01b0a35285600d8c0a8ebb006c3ae4a13803652c20bcc01b02f110e600d8438941f006c8b24a0d80365522505c01b2dad1ede00d87b69413006cbad46478036191a22fc01b08bd27de00d89f682db006c0b649278036249a0b5c01b02d5281e00d95d88def006c37b40bb803602ea502c01b2bad280e00d94a49403006ca1c49fd803653724f9c01b28e127b600d943a93cb006ca0249e380364fe24efc01b27e5051e00d814693b7006c9c149d780364dda015c01b0055172e00d85ca939f273c13d94f2939f458413f902e937b26f49b849cd827a227a4e3c7730c7927161578605854e18124dfc28f0522422a4dec28f052242f24ddd3e11f2d1b3e367844e936b153c45b495183ce254210cc32d04311f763ee8e3a8f770edc3dd49af818220ca4d3c759275926962ea8d789343149c67649678fd24d42361c6c312cd1cae339872a93331d64ba94997806e2aea4cac5dd1a0921ee2f0887a932317546f0498d8fd23482007c00f1bdd262e0078e9e930f003c6c84985801e3c124bfc00f1e0125e60078e6892eb003c7404973801e38924b8c00f1b8125be0078f0892d3003c76e4963801e3be24b0c00f1e19257e0078ebe92bb003c77e495b80360084a464959806a42ca4abc1e7170d254e0f892c292a31f6c811494f8b8e2a3a10bc1e1042d04de1018136929b00dc93c4949876e2bba49ac1e11571216e2dd885a925f09e453848f1acf64142442c3332f3120a61969582900b0c9444246cf88aa15ec220463781824e6a2e2c00f1d1d16f61a089768b6b07dcaa04597856a11de3e181cd079900860108c5b1291008623b89a1040a0334010825a88ef0814103935d0b2e316c2da85bd08ee258423c8a248b7b081482945b598b6290c167895c88ef165c2da847712b916d62cb848308f6288223bc47712a5165e065867d1009160613d828f208915de0f38a6a8043006401080808aeb0d0404344db8a1e32b2245d6b51c025a1a244c7310e6e1f4a22ec8f300764ba222dc7cd0f861cfa215c7090bf9020e021808287bf157c2b485651ab10f6e1c28cae826341d4954818d21fd04ae0a587172f36559203fc07f1f82106494b407f882610447e5402980361b8437495d6803727b409889af00fe117422d801b059a01fa00dc01b0052275cae089a4805312244b7812b08b61f9401483db07be517cbb6813d0855122605f802902565d1403496f7131648441bf89fd1072273a098c1310911117622d82d1129904c622d801b058e04c422e4489a086116a22ed15508b504ae22d847d090204ac4af445b8036482c4f9444b868228b2216c34104b10fd63f887fe87bb494c92e84191f650f667da84111f790d3e209841f24cd00a6014896e82f71fc4a7541498fe21d02098d5c113ad04ae1ed83dd08e611f468b8a2282271f243d340ab883e484a014c07f064a273403f832f0642243c4d240278e1a0c72011c7db2945006e01385bd0036195422583d907b6008c2068cf10d9e0a3c0988a30804f112c29993730045006e4f683db07be006c01389cf02aa044c05589fd0ac62934476892100521c041a7832700fd00a61ef83dd02f6280c2e285b508961bb44c281550fc227f405581130ac6293447589172db61d3c3be85330255006eb5080ab0b8a16d422586ed0052006c29683f48257008c14d91d28227009c22583d907ba0f7c0898a0d146605ec5178c1314362f6c1ef83dd02f628ac2ac83d908f211dc4ab8a31089e18c432c89bb0aee275c1ca954a822717142da844b0dda044c0a4842d08b6103c262844b0052006c1ed812b2245116e08983db085a17142da844b0dda0f7c2079300885b0524089844b0052006c1ed83df0986133c207812b223905264ba844b2e7205242e285b508961bb40aa83db07ba0f7c216934926021164296850709b615d2216c57b022605242e285b508961bb40aa84c508b61174244842c88b715541ec83db07ba116476a9123034e113c950863108b6290451e847908ee256c51f954b0cb2275c1c489be88b7116c007853b0912122c4148a4b0fc250242cb448b801e0f6c1ef87d72db624d449788f111f61c044d3847908ee522c4a789d72a96122cb508a068227044c4ba857b08965ce42e285b508961bb41ec83df25be))) (q (ReplayFast.packedGroup 6 0x35fa0edc38b2985073e018804b039e11243e887c50d3a086c77f81cf0062076c02543d1ac322d820ecd3d3006e58620e7c0051d525c3c74b83d1039e3ae438480310096164c2ca85310a561c6c25d84eb09a6379c75280f3016e174436c8915117636e424b848f006a0fbc1fb89d90ff1073e0ec8593039e14ac754448f8122023c58941d98062012c0ec800483b7139cb764005800a35fc2478e1b016e076c70f84191aed123e6a5800589be20bc002406b8062394402540059afe00c4025806b000a13ec6dc84f52dd901ae6bf84df00d6157c75087cf016d01ae0358db903b602dc6de84151b8501ae0358eb503b602dc20c8ed280d700cc9e9829d10862074409806b02fe0004056800d00e60462035c0310096164403584e7088602dc2c287690842538430b8ede80d74f4c4218813103a176c14e80330062012c2c888010ed2161425d84d31d4a0f5c07988071d36123cb5f806b023d201eb828e59123a3a82400d3d3107e4f7c2ed8bab29c2396430b97051d35137e018804b1ade137c6c384431b1e157c6d488071b25137e4008d6f09be20d444c8845051e5a52400c0051add137e018804b099e13146d684df1b2d1f3e2108d868aef07846b8455f8062112402544f9aa0215da25ccca507de32821e8c3d107a63a5a11ec4e70a55076e018804b0b26165469d84e70b5e393a06bc4f501ad076627995ea83ab178c5a641cf8062012c27484f31d5103de009954c80a313acae54031806203dc0e784f92b3602dc02884bb03aa384c73d85d5047907560e7959b006203dc27880b7047e2dd20e7c031039e164c2988031039e014458c80b6806300c40ec8bb90f9e01443e2874103aa02dc07b84bb14d627040aa87251002390426a96811d71076601884fb03aa054c05b80f70976566c11f81d909da135c25c970f03b6386c75285d501e639340c68db883b702dc07b84bb0ba65a040ed44b9816e03dc25d8d871aee174cb404241994e32a42ac8cae83b300c4028855f1ace02da0eac05103b239ec05b841f1b0210440ea41d980a203dc3e285930f9e2c1c42c40318062566c05b8241046e03dc0ec84fb09f213c45b141d980a21f3c0ec80312b36085418e80b7048208dc2ea80f709765b54afd884301d6207425c8d8b0d7a2eb2018c0b7048229b412480310f9e01443e287410baa03dc25d96812c923ae2536c031016e09042ea805101ee12ec73d8e8b007e5fa444c8845048e58da018c05100625c3c5478e7d14da3a0a547cb3509f603dc05b82410baa12ec12489911086207408e818d151e376259ac0f70f9e01443e28741016e13bc58cc80102a900c63e780510f8a1d0401880b71b0259246d64b0789da5bf2545c3b9171d29b620a80b68483090401880b700a203dc25d8d771c26386c5458e4114da36c4002818d2ce6303448c4a8babe638c2120c0b7006235dcb8781db8822387a0ead70f1cf900c601884fb039e164c2988031016e13ec0ea8a6b039e014407b84bb0b2220045ac8b5f1c623ccc2ac922917b1075605b80f72b3613c41208b74839f014407b87c50f9e591c3a0403180a203dc3e287cf021e2a2c58380312cc61d02018c10f15162c1c59a81cf03b2014401880b701ee12ec0ed859303aa14c47378e8501e2047c20f881d1d522464b888f330d5659ca583c0f7177220bc75284ed1e252a2e0348051021e02dc2c987cf090e2ee4acd8241160e14dc5458b191b322d6a58cc0b70b2614c458c84191d8d2a2e07b882f1d3613b45454b0780a2566c10a859104be2c1a5dcc05101ee15543e285930f9e1d0429884fe976b4e6445d8d729487290c2b3855917292eb66f480eb05e6362a5d5c2872d152e1e17d82e296eb38c407b84f916c703dc25d83191d51216602881d503b607640e78e848abf076c0ec81cf03aa157a428c0410251014602885550b22165442882551a46563445b485180a2085405b88510832014410a8851082a364a028c05116c638c2028c0b700a203dc42c84ed1af52d8e6b5805090b3014442c82370b262d8c39d853096c7175407b84bb2d023aa25a6c6270f3a0a843314b4b986630d42ac8c3a84cf3274006826696273a6cb828e58908f18644234a6d8d521aac5368e2c95df0a6c1068841107e24349ef86db0b564e52547c0f7021e00ec1088841121a2a3c26a8dca951f03dc25d85550b2613fcb298dc680a301446a24a6d966a383a11ec2372d01014672380b714d608f45478051051e29b2028c1db039e16540288e26951f076c0e7859500a2370a536c0b701ee12ec0028037031a02e44218e4d10265be246ac5d3007a0f8a3e5d3bf007a5aa22afce851b36054c6fc4319ad3e0c6207bcb1301ee1f2c2f3855f098238e23e5ca6d0abf03dcb788a8f0abe3a94265812d1be9157e07b96f10bce157caf68df48abf03dcb788e0b11a903de3e287cb0aaa157c07b87a28abf2a3c2af8aef1771157e2c883df0abe155c2ae8bc88abf16441ef8bc30ac62ef207bca8f0b222c4c07b8b4d1696157c5b183df0aca19546aa4b638b2211c45de455f8aae15742af8bc90caa2f125a5cb4b0abe16442ca8bab0aca34aa5a6cb1301ee16442ca8b4d0abe15942398d2a969b2c4c07b8a8f08e62d2e2c88595175a155c5d540f796963becb778f0f099a03da5a5c4bf1e1d2c4e5478591197a32ec2ad8b9095f3) (q (ReplayFast.packedGroup 6 0x73c012814c9a77459c13f90369a730b245994d2b8f420eba693c0210c4e0abc5ed410d821a256a691cacb139d34866898aa3059232fa689d73719b60b24557436786ce026c6c14d1186ce073a687cb61059237ea685c78b0f2e0772684c3451a0b1cd439e81dc99b33364a194cf3a7a214c2678c90715192d261968b4899db139c2284ccbacfa4182653cca720e9230e46194cf2556104494d4c9d9cb64892055cfa5193a02ac7d34c9d8822104c7d744a18942558263bcc771f9632747e24c7798ee4a7c20b92aa98ef327463b4ca7a5524a8c87f85ad2549327620a84211f851e9e505874080ff01fc3d3928c98ef106494d497da16225f48424581a7361602637c3c5078e0734a974c638bfa277a60fcc1f20e90a4e33d829298bf28acaef4c5b858e577ca194c1f81ba03547e24c0d8fda1a64057806d13e61b7c5154bdb9822198a5ecc7eb0f492f2e00f8a0e974f149c6564ad98f8e1efc3a045819f123d2a149c7cd0f8602bc0368621138628843a0428d8b0202fc073828d204e2f64149902f08361054814902b00ba30341b74293851a2f6414991870b0202fc07390270836460c222846b082a461455ac05d1f120dba2c0c28d0b020a4c81b902f083610542109029205622d47a748cf842a29fc56c8261043e0c844678ab49593178c5118c0b0cc51606146918d230e2f2c5ed428d851a0a44147858120fd1e9e94f841f1f851606146828f20fa41d4146828f183e555c2c086270f4e09e4b9e94870ca2106c8378449088a41eca6b907308422b247aa8ba70a6e0fac26a9076983f0a34147907d20ea106c20a906f20e230362228a328f4f303405f828f051a008413c907d183e369c15d87c30f9202bc0368a010dbe1e9c2249075083641ba60fc28d051e41f460680bf183e087c83e8e7720ea039c34982551bb6416a60fc581055e091c606828f051a033483a80e7026a0d6a609c247048a3f2a608ca0b07dd303e3f78d94981b3034aab828f051a2b2c83a4c0d851e0a3483e828f051a3034837844520ea11ac7c4841520e13036606822307c21754123828f051a104420f90711eaa2e9cb2e962b28d25a02606c28f051a104420f9071026a3d52605c78f0b291606146858097b7461c2108f8697b3463414990369797106c20a9183116a46125dcc4f10de12ece2f09674975f11fc6544badadbe1d142f18a0a975740dc392903a974f33c45e54b7581fe00aa457c057115d2d8e2f384e11c392d865518a57022e299a5afc68d26752cd64ef87a2858f376c59a82c7153d2d6e3ae88f8864f0c9c0aa4b599632210a5a6c9db0a492cd616282c91955152e3ae854a960f01645834b19806a207440996fa9627587c1054b0790e60202524cbaf1a162922550c65912852a3e687832519e51de63bc8777268505ee557817b195d2a062ef96d494db06342ed97888b470a3c2d149e58ee627924d8c279050226c4a204a6b851e29b22d1ca6d0b4629aa308c5ab0c22126429a844094db0374407c037101e289a535c0dd0122596c5134a458d1e271a513c0372d7d27f6251844093cb1ee401b909c93b32a8455449b18eca5c0a4a0d12d264e427499a89412375250e4a184731c79250e65a847d196523e6315844090331d742a845ad81e6063401a8bb5103204820ecc09103b1099e2eb861707aa14dc35488f90b5a22944608266928303cca11491d98762dec6158c3513622f3a0bbc1770055244e9088c7a90d740948be818d218110f621e854c8d9b05dc0b9c1730055166e2d486cd0c1d00be017965e82f70b2c1688bf519b605ec0aa87e319ae11fcae288ed104a166c1bd83b9166e57444149209021e32440c5872b03522e722cdd689166d05ee16882c519b605ec61d4471867e33521adc35b08fa11cc53e8601181d0d6e60f8a7f08e2180460841678ce2543a008c75303ce166c47488d112260f540b3853d11d620ac43c88ed10de0ecc3f08e6b1cce0d741ad96d30122045408881372bf2250c462801110d656bc17148d5a8ce189c22748bd84e605dca8d82b890b3179400d40ef8ad203ba15ec95b0579018e031805f039d122e267803b0bbe084409187b910761f5c45d848b105d20d608586c72d5520be3548a44900f00d40c693ba87ef0fdc403913d0992443a403c4bd097e445a1fbcba722910f2e9f887f32b1a0fdc31683ca861f0c4418787090136073a400c70d15011f4e3a883850add1f462ef803b2b86508448d88452da91f3e3e685f70c6e10223e5c5db041900160028a268913001424447c5800a5cea3c4c0051bfd1d5e0028e2a8e8700143c44709800a3792360c00511791afe0028bb285ef001417b4467800a119a34ec0051e8d17d600286be8b2b0014b914593800a5d4205ec0050179164600296ba8aef0014360455f800a55fa082c005020913ee00289fc89eb00149e544df800a1d5a247c0050be90fde002894087df00144f2421b800a4e720eec0050fa5073e00281dc83030c84126416b83ea05aa077c7d72ea902de505874280cb0014032840880d7001410287830f1e19242fa85ca809700dc01a90c0806303bc0c08120800b35fc2c9852b039e02dc2ca8593000a5b9c20885d300d613ec01e8d7f00d200c402584bb09d2134c46a8ed91d8a224444c88950d5203cc45d881f121a59cc3e58a45277615dc36c406b80d6) (ReplayFast.packedGroup 6 0x52603b94bd0291278e0098bca829301dc339950f029126f662c87130b951c66598832d19151c1e648832d166d0526146827907520d8438380770ce60524350825903ae26f434f4149851a09e41d4836904ea1c6438380770ce6088c10f822115ba02040218a390292278a55cca9f14ae0c9454d414980ee19cc51c80210ca2291c55c86e11416052255cd433199528e662d906a93c719cc0108591175a50cc6a349bf8a66424429549bd8f821fc480e8344929f339c5a48d1c8e0f01dc339950f00ee52f414682790752096c10f80770ce609841b48d09044600841a295df0fe20b1c39f8707148d233e476886f10b7055459b95af19211f4655c85570ab22b5a3ccc5f50a051d8ea6587c32e351c46010806d0cee1c265108a2a8d831d8c2e5462f800a4ff2316c75d18d515e62a097028a2f5c0c2bc84548a2314ac3f5909085b31e640ee4239899e1334970416d800a1022057c0af222a3df42099120815f02bc20f84111ee502be7b88419221502ae7db92750832498a04dc7150e22172a03bc021051a09e403b80ab015e026c12c8261044608840b68281138a145c11c87f305824f04040862d008607743838d890f5a18bca3382d90a3617a211cd06b156608e204dc0ab00ee026c12a83c1aaae145a04dc07726e602bc1a0827900da557414683bf015601dc010809b28261b043e884ef09ce06ac1f38a0c8137096c03b8281055a0224ad48223015e0d04055823105b226fc27684e7013610640aa85110c0e01cc467409b850209e41a0806d051a0efc1e0809d0136073c28a87ad0a2f2b2c4f843c1877e0f0431687090f46145c68883ac8d831bc469089bc8c571d740bc855085b3343c09682d88a2334e452b445f804219ec33b851b08b505b606582ad159640020a6c62b03b902bebbf80ab80ee09e45ed814d01562f6c03b80af04b2087c0b641b7836e5dca0b6d06b2b5227c43498dda815f01ec03e80bf00420a3413c82552aae5d646b680af00da28049c5833f129e216c0fa86c1147102ae5ed807704f202ac0a6cab32b8201b46b6822315ba56a4082d06b2e425e5a055cbdb00ee0a3413c8cf11a2602ac0828273013a114c2c183a8820b02ac0fa8bdb004205b403b807b00fa02fc4f19373140614aa055c07717b633c4689810504b20abc111828d04f24dcc0558273074d02ae010862d091217a41d780ab074d041603b8bdb19e2344c03d80bf00420a3413c8255067e5d646b687cd0f9202bc33d86771402253c0fa81cf020a0094139814d07520bbc5108eb10a221b22082c02104f209546b680af14021f243e680bf00f601f44eb845f020a1b2439d9372929f008413c82551ada02bc50086770cf61f34aab8d13051a0ebc1d38a21129e3ac2689c021051a09e4b9694cb0446087c56e87c9015e280451586bd0dbe5992678cbdb00ee09e40368d6d0446087c56e943320d52f6e0d9825b00ee2b241578261017e0a3413c97eb2dee0ebc1d393730eb63412564caad1f1228624dfc0770fa356a4044841f137e5e2c81c42d985b2402414b90d4858f1ccc39c81dc815709d460840778462008413c807701562acc1638bdb04b20a4c11182211a46189c1568ac904f2348c14693c10102360c0208043072e0d8444385cd19e21c6c3f98745212232b42958d51097631b4ac08acb22365b643e89681246533c611c8ccb999635125edc2c7015601dc118828d04f209541a0955700da557404082b71ab2010c1cb9615110e5c642e685e318da344c56596d9051e5a0484142c7a91e02ae03b80ab04b208845ed94c917b6350c05582590442087c11180771abe09e401082930c4e0ab4564874504f2020416380411aa20db4287852719e12f6e010827901560a4c38c82590446350c5f0865b17b535466a5828f20b9352e8b8917f082245ca6a2d061051e45da665cd45051e332c8344d45a2e2106c8bf4d43aefe02ac12c822304f20084149828d17c2350c2f28663088a1e2c3cb846b1a8a3e24b36828f2162423c20a909c9a8709e4146802101560a4c12c822300ee087c38c878b0f2e50cc05f802118ba0db462c865b0035349e84690830822428238cc2791aa20a32206c40d051e473c8cb8411234d10f66b6953d057502ae03b80ab1a965dfa055c07704aa09e40368d6d2efd01de146827904b60984111821f044202ac1a083c1077e01b40d980770bca348c0108627110e172c3c5839718b2350a03bc279051a02ac130834100da0efc1e0825b0442087c1118077055a10f41cb94410b0110f613c828d00ee0d9c15681cf0c4e01b433185b3087a077438c85171add10f61b383690c5a50641d68d43002a00942bd81ab087a127409740ab84b60884111826104f25fac05585e51a4e039c69140ab851a02ac6b38077051a09e46b883a880ef2ab47c480769ae302ac14683691a0a35be4be828f1ad73e4c8e7841f232d359e3c587971acd02ae157867d27fe01de03b827b0155359e68281dd0e1632b49b14d5f858e29926acc099056d355631385ca9aa353d41d74d4bab8201ec03e80bf00420a3413c8255067e555cbac8d6d1b4e5cb43e687c3015e28043d0879d1d62253c1d381f50356157c09796a70d81253e03d807d004209cc1b089d7129e503c2954d23955a348a6a3d17b051e41926a2c0bf0042196c00d8c590a61350e15683671b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f472a4bf9897637ea13fc27f1b3d14fe3ef853e8f230a743c849f7841227da5adc44716b626d20dcd3d1045606e2176c2ed06e92f6e97092e7099a444246ac5c111a91b3e36783aa97974abc94784cf21fd2f0e22784410ae611525bcc319259d03a6a6980e89473130451c92de936f0a9c1b082aa929f091c93a47b7936e1eda280c39b23ca140232bccfb129d137e32b84de96cf5afca9d93d896135a3c710852b0b765c6429249f986820eaa442cc2316123054603815916e50f6e1ed8c9290e3276c290466d8fda21c434c866d1442116a2bbd46b0aee52041fb46398f762fea26fd6e30fda137a074d4bd01d1137ea8b887118be137c51040e996f227e40748065290e53d49058885043e18e2442c06529ea2de44fc920b0b0e03a45b38aeb18922212008c55b002126f64de81dc96f3521c5bc825501cd2efe8ab820a871730ec1c58c2a95d72bac58d4951870a2542590c32100ca27f2575cb11164248445754b7981d22c2e0328bce93fb312461a488598a631ec62288851616314a15fca0b057e1e0c0ee40e9a97a0504074491d93fa172a34ed1892c424a4a1b2c3650d3903a6032920b2a1e08c405f80e903ea24725b7c06518692db63f88b6b8d3e0506032814087170e2c5bd4b498f921ea2585d47918f92ba67e392b508424a9a571c4cf098e4a4248ec91d02a92b768bd928104963ee21e8c03707a126761ea899c959315746384a7588323e3a0bcc1790a9916b626085ac94df56e45b7414783a2027c0a34a5b971e0e245ce438387062e3a376c5e30dd90df61be83871719294e0a3802b039e041c18f4a198fb6518a4f1cb09180e0c945fc492f8aca158c5bc48f18b2a1bb21e7d749079e4afc20a92e290d300f480443318662055224ec49d116d0cc619a8331164d12be25781329093155c5e14803a936200c210841d24b9200e7d9841b1f790a260958530850f0a1c7c182891f0d0a1e143829b1f45200627686f08533428c8e0829925591f5e817829b20e91e662d785bb0dd91d8e2108f8a8ebf105420b8f968e5b33b49c547118d56470a360cae916d62dccbbd8b6c84a7473c1298f928ceb07a453745f98c4a4e6a212c27506c2103604d831e879716543cc43c183ee5a121dfc7df0e590ea63f087d71ac10d9e1bc875f0d810c465799330861f0abc12b4007800e159c2ac8bbe85b321a4afc42c98ebe0de2162d2550e4a4b5a15fca0b0e7d0a5e875926f20c249a42d69272852315f44df428f952e5c62146c8f12db2296c8d5427b8fda1a62119c5e31bd6198a117c65b0c92026a0a5c5952ae9052621d939a81130d043d340778fe62002036c78d05b1019603b808900ca01b4a62808680db01dc032808904f208bc04394cb2e5a07e43b1806d0cf64fc456e406581122ab4148807704f20224119827b0fde0a34556878b0296017c33d82bf077e0a3cbac806502910a3e03b8089046609ec3f7828d0f16052c147805e84f709ec044807704f224cca65972d051f5c4c0a44233846609ee044935d155a3e240a4c27b051e09fc69d814908323e0a148c291056e0ad433d8a5914310a460448ac884670ea4044827929965cb46d08ac882971fbc044828d04f21e2c3ce880100da0adc15c81dd039a0c441e641058136077202fc2b70572017c56b408980ee022409a82c502960a3413c8105052201b411980bf05760c3c9b9853127a20d84212423384f2103200ec01d13c5041613c828d00ee0b1404481350296021c0fc9521020a0f2cbac84f52b260b2411982971b650b26ad48bf10d1a2122082c2c500ee54840a595a9068e04120adca4f0e990226162814b051a09e40ad829100da19d413c828d058a056c14881b3029601dc04442918fe6264c40093f106ce0d840fb87870759056e16281b3029601dc0ad82c5036601dc0a587f30ffe0a449c083c082b709e403686750113056cad480890c1a181c164807314fd10360368675125d0d9e3f993f1067a47ec2c9430f877e0c3a148d5a905220222162c22f02961a6a148c2c508325f04148902a858b0a3c14b95a92e1a0222161c7eb0b250afe33d8710852701149c7422f80ee0afa0a5c28d02961e743c5879704f20d9c31380770042195432d82c3072e360c00e8025018608bc3e6806d0526280422d8ae3077e0bbc0e793a50d9108be01081dd0576026c2fc822e858701dc0a58655057f5e3415f82c31955052e0a595210589052e0a583a980ee24ba164ca5305922c2a0a5c2c504f202fc6d382af2a1e09e405f8da7051a0d9c16281f9039e01dc0d99615110e04d4a2c85e51006052c298840c86d329d452942c5851a09e41d48369075e189c03b8b490ca253d45ed8bcb05892f6e33980210fe2282c0ee4bcb8692021c12642c580ee0a3413c83af29ea2f9c1628a72969353d44994a75864a29d256bc48f045d299618881dc829340ac13f915c80ef01dc339950f00ee0a3413c814914ca1ffc3f683a894cb052403b828d04f219541d44a3989960fda2bbc3f7099e51aa13dcf5104f634ecbc78f4e82930524140807702924d7410f82230aee2b74532920b286515de51c814900ee4d7410f8223295e074c339802104c20d143f88ad706f215dc5234ad78f8e38bc3114a3980ee05249ae8223295e074c339802104c228e431183791a0a4d82311c6230ebe172a51cc65100ed) (ReplayFast.packedGroup 6 0x357e31e93c50f951b766ef883e87bb185ca7043d988aa1b74227434f87ba0d3c1ec4d5980ca5cd26abd09b098a404a6a3c0650b0d05b6295816d0a492ebe5d78a9e94ef1e1c2444a4d8276293252aca7714a91bbe7718b1a80471f6c377802294ef595c54446d797ea2f945f786d716d10da61b48a769a1313ac2c2425784ae318a67ac69b04be19646314949aaae5c0a052c0a512922e3a0a3c1d7028d29760f18a5c94a307c40f38a5099db15846ab4ce78dc61bac2e544b18bea12c2602cbef17ea2da469a8be495bb049437b43238646579a36ec4370b0917de7c485f68daf540463545f7a5fa1014a2b85f70639169660285a51ffe106c7e945a588421074971425384a62b72194c6dd0b4a1b5a191c329164e0c8c5914329865e0ca46434c6380ca09345e74c178e165b7a129c24304a5270658689c1179d2fae09f82f486e71fcc73a417386e60dd4139817290930f7c2b1884897c332641c08cd68d831ce42ca86c097ab444489b84bd227d2c2691c92330822490247cc455089e151c47c45c18b82342251cc57d08a924760c68b188faf04ec67a429f9d7a318a138c27100550a6614c87d7053a0a7c8c347118e2245aa360c767058d145e07c80372d2d069628b844e834306940d081ce8cdf1d6496245fd828235b20a1c13f028515de2d7949686570554195815517c60cb457f43f78cde17f21f2c57707ee133451c433597ca0f945f7432b866a0caa306cc35223e2c3223bc39f036105662f187570f06198a09fc1070206073a05ec1550c1a58d2042c0872cfe02f40218d67010e11dc05e804302b2110c09f95f3010a5bd436082a7055635b475e8d6e827f02f423b813e91e733a45f84477817a11140ac40bd88ee02f22a1d737187502f64798543036a02f4198832100ca115404388732bce2f3c3868027054e0aac4e2806d1add02f60ac88f30042150c043967f10e602f23a0c7eb0e8102f609a81b5010e1894198832100ca111cac680bd270a446caf38bcf15fe2da4013865f2b02045c115891d17d123ce09a8c5d06920d0c6ac873b010e59fc439828d05f204d4032854318da02f488d88f31076210c9c68863112e5bac9df923325a64aec185824712d647a24fec79d2ebd266652b8b3109062cca428c6bd0de918a628d8a210b090536314814c8b6b0e7c2da47ad94e62fc42418bee8e5b12ac6d742eb85d60c7a2a1cce7128604d4ac044b391f250dc2c944a98a8212ca0acc15908ef523c04343e597ea25445b4435b9c3232fa117c22f139907663d6847708d105660ac83210662076402180852dea016439741d9889e021cb3f8873017a05641988321004204d4032828d0486076488d8bcf2bce2bfc5f3802707722f84a7a822b11862da4150811729962fa428d8a2a83b3056409a828d0486021c68b887306620c846738d5f089a021c066813500ca0d6c5ea87cd145619842748b08836b093c12191be82b301946af8069095205641f28043010a5bd4043950b0e5a1b0482980cd0b66351c0ec81b510a10f96254844e82b312a409a8d5f19ce113c0218085010e542c396805900ae22bc360967f0b6650fc155947b06f611441f285552d6e14ac0ac8525133212da254cce70042357c25480430bca11241f580852dea021c277816b115e250c82986c10cc2150a360c1410039150eb9682a104d618e409886c0895304d462e8d5f19ce04d40438beb00d211342548d730692149c42844a9810e0d2439a89cd06861cf4010813500ca414ca7a89fd182e12ec29585852d4212a42a18cec982f01941469621182d35ce5f78bf117d22bfc3f2940329ea2da205ed50b017a021a5f5cd171285103e2079120939b19840a0874290a32fac5f78aff139a2f9a05ed449017a21426b8ccbf19460b345f4472f9b0a009caf34679adce58a433c863686630cc457f8be70666055209fcce719d204fc3974d6fa9ea09ac1d5438d871a0e1c6574d618dca0fba6afc087019a04d468b8d611abd359e0fc84f50109358667389429abf019499991bb213a3444985494f929e45da6acc135079d35463f995a09a8f26dc17a432b86562c8a6a2c79b0465350e38687569a1f00fc6874d3b8fd61e9a69cd2a9213e062c89745498a925602699d0af031644fa60bc24725a507668bb906124ee076493448d5839e0ab401348858b7216c446a4159a7ce22141668159182d34869719141099e4d5a68ec5ab140921a601c88689a1f00dc01d900e8d2f00dc34b4c018f8e1efc39f4bf78f9a343a05dc0bb1ced15e6227857908a92c0e5818bf7064a3002689c5e507d52d762ea978882b3346c5e28b5d02b23582688c09107a10afe3f582be9a1f1f243644d098b66198a48ec4471239266e6ba899a99f7249c2364cf194020aea676c48f143d339e07480869897248c9c99626944717541238c0690b3008442c459b8ba2166a035c65b00d50aa62ad82a880530084014409587a60252189c7550625006e010801a92ab0084511437d86fa312a018c03500611f8e3f18954943b578c50e4ccb80ca34ca50dc5b114352816032961293db008450247df804227b2169c06505a50b6e03282da85af019416b43a98fbe0ea2635c1e7276922f606188bc948f0084523447b88f653024d0c1451341316e2c6952298931f7cada43138f8e0c4a5dbc4c7176d301e032904097f7)) (q (ReplayFast.packedGroup 6 0xf3c39d83451bd6395c20695750aee026c0e886b906c60dd446742b18fbe0ad40e982c884ff09ac1ed41cf862e00b60d1819f09e9007619a81cf04aa08c40a482790c620c8400e82a1056e5cb415a866500ae0c5c13f83b70aea0cec5f9883301020bbc016828d18da083c6038155107620fc431885f05a6120488d8b0905625baa13fc33504aa0074150972d056a015c18b81cd03a6555c0e78231029209e413f839903560de419f883301020bbc016828d18da083c41d8841271a24342458d811286446c26792bb2dba47a21bcc3cf05120d1213fc33504aa0074150972d056a015c18b80c303a60adc33d87c92aae00840e782310292198413c83ab06f20ea419f93c710660204179802d0b662d6c1468c6d041e20ec4218813112e21ec34e9081258e09fc90343a9866a095400e82a1056e19841d5867b00420d145878a1e803b0cd412a95570292198413c82a304da09ac1d494f5003a1f0cad084f911860cfc41982ef02fe073c118806906420a34636820d10762104431890d0916572c5658be122362c244c680f12dd65db422e448b8e3612ecae18acb1611007600e8317091513e61e782552aae20cc1a2828903624d9c020812f057613643e49519116d0ea61d4948f119d0ea61d48341119d0ea612a9557119e553c034832106762b2c0aa84f907521eec461911b0c0e062c85048cf87b6230a43dd3bf2236103e20d840e9067005cbe241cf839e21ec8cf85d123351ce694a831923151a769cb938d12464814b6e91de86c70a841b183aa891706a415d4149866a1ce40a4436f913a108a0a4c3350292021412a8d6c82930cd40a4808504aa08c402e866101020104245873b0aea09e42c0836f2aae09ac15081a915960f6c5e5869c8917122c19a805d010a095433085772aae1022245c149066a017404080410a62143c29985030afe122a40dd191090211f4554448b866a01740a48081008214cc25d808504aa08c41f6866104f20c842c09557054209ac565869d1ade0554303934122624cac969848b237d1eee5768b972eda2e2a0a4c149066a1ce633e94da8d8309b44ad469da51e263c8c3436d96f246ea0a4c335010a09546b6836c818b00ac062814886db0cd4330808504aa1eec1a0869d0c9a1ce46c4805d06da16041b7826b0b2a075c36095772d1d1a7602e80810082017413c858106de09ac15081a907b64adc34e47bb866a017433087bb0bc655d42bb86b70d760204204840b0082148469281d710651eee19a808504aa198402e8081008209e42c0836f2aae09ac1508acb0352055427c8e530c0e274a2f9c5f32c511cf636a820c8e6b02fc010825500fa01ecb96834504da294a32ec5d510350cd607383348c970a842c04079806601e20bec5312f9a05f219ac3350542233a20ecd870f76106c20e90068b9319740d84581955a1722063cbd1018e032c20343558fbe53fc4ad433592fa0cd46a88ae7119e16944be873d0e6a1d5c39d83351aa23d2c0bf802104f2096c32582ad055e17ec6568f890b02285c22394df06a925f62d2833512ca56843e1955d0a662b746d34965af9e0d221aac341046205ec1aa83411b0208c42878d79039e25921aac97d188635ac1aa81cf0eee5e2406a8ffc866b0cd415148cf955a3d2c2e4c5c91f125dba436c6311b290cd6330863104d621b47cc83db06820cf42a48acb16fe0cd2436c26b0cc2098c3188da9119e3e644368d971add233e6d4826b0cc2098c318825b067608547cc88cf10da12046b748cf82aa36441d48d63070a233cad34da984d619841ed8f989b4f15fc23b4da195522abc53389511539188e5218aae86c7188c1b182e906f1367e6c9810c95cb063c0c89012919f2b944a888ce9b3706a441981b09b2f0b3c6cacbf3066924be4978a6e9b271f7c253895a9ac72e2c57697f7172d256e4ad82b495b70abc37b4ad395b62b4a676cced1ac52b960f3859e95b72b942ae8ada9b23321459297f7193121b65578aa914ce21b454e4af9a13e03547f847298fc21ca232ec12f01fa06ba325c64b0cba096c151821f068a081c11182af182125960bd8d8107ca35e4096817f15f22594bc48fd501aa25926c7caa9171332a41688cd295bb049c56e4ac799465d1465e4a69971218e456382cf14d117265568f890fbe585c15a440da7b60d9e6f5840d0689043615a81d303ae0432175c5c905d508961118221143e53fc37b4177868a0c2c11282270756197c50f836729fe05da1b1c1d106c60c7a6c5cc0106f1359622f895b05710bae3ef82b503ae0bac4ad47bb9fb2108497743db8f760f6cb0044fda6d64f1c27e40c987521f6c3f28d64818b03140644d87adc24d02089c7c30225232e3e088ca9b0b0054b054d83a5a64cac26193409b032a8c65182d1197d35fe28784b08a9b06445ae41cf90f6177c2ea92ee82fb5cc42a6406193b605f4015852500c2073a6bccd7f1af246548cf4d7fa3ae5cac8cc4d7ba77a546255dcabb198530562ab856319a129be5378c149ae71f046b94be197c232a25e4c1710a992ef65e4855d177913e66698b9919b613e464d4d79899212f48e54d77807240ba6baccd7172e0e1464c4d738f8e1f344de4d6f9732336c1c28c9a9acf055461a8c2702c62c323aecbe516d20dfc5f345538eba154a481c90302a92dce2b48b72983f307c06e80df1ea9) (q (ReplayFast.packedGroup 6 0x301e04280e689b31364afb41b3810a06ca5fec041036521a6687886897ef0a8444347618ec2315239ec5df0e791d860748760969b14ac3858b4c97c3177c1068bd19082243436c95c30d5248fa5e6c0e912852d268be898f24b529be264898e925f1f0c5a448658742303a3e2c92f14dd1b460438c62877703a453941978da2065c1dd453b83ba0c343e24523806e083a21ac61d0a7628c4432843487ff0ffc2914bcb979631e2532d5570cfa29925e5d74518a92f263e08df6977b1f845de4bc7873e0aaa5e0cbc1202e34ca5e0d10120f206349594bbd8fca31fa528c5e5003905de3cb878b14a1027e04f81769763470c9a1829d21492e0e99d909f053a46f25bcc41921192dde0aa80e9184e30dcbd98b0c96eb1c2c758450b8a1631525b9c68d05ad2d6e5cb811716612d163498fdc853f1e8c958829e967b17bc10e4b3b8716310a3d2c7c30f921e92589c00508151a7634e8b76961f0814033802a95f331e43038c7a84fb09f4578c1a316f52bbe6b9852495cb1b9cad5438d8c0e5d3a193c32719190e2e1c6838a95b7007415341598f8e1efc0ac4ad3a50e43cc0c6906895775f7461b4a8f99fa2e7c2b08cf694d329a48ec85d723b529a62ea85d10b9e477234bd5a50d2d297634097d094b7078452e4a53843e555a1c6c38d14b5294632489bc833f067c094462f8c5e0aea38ac71508cd253e59d8b44836b06d44a7492f925e2dcc6114a379fee03548524a218cb2007250dca211416119a184c13b0611285e0f480e084e309c465447998f3258742a94a0f9ae614821afc16506bd28369ac815487070e0c57c40fb825e57dc07d4a038cb2018a098c131254d274e59e8bfc936b03cc2608e4c8d8b1b1460a8af119ad25f697c8ff108324ce233dc67b151d1eee3ba87ba895f008467843658f7e0d920bac175095d22de1ca94428e5b0e5c6da4145828a1cb2424c021143520d61048b748fa3081c6aa4789804a1e22212c207084902263f9808884cf12fc13347bb8bae2bba39ac3b518b506e60dc92fc86cb1f241b246c9976221245de46678cce19a447b46c5957632f234ecc1d0ab6308234bcc7d18e215845c14227844e287a22ec45d178e2f342ac8bc08cf70ccc671465d878e0f143e195d48be35ed46f841478136051a089c113138513ee1d48191031e402a27cc037162513d6b0a85c10035129e32b8a5f090629220d7ca0d035d122e61d8b7b0ace30d2092c127024a00aa22ecced0ace156c6ae41a3834634e2206d7bd186d0ea6871924d031a416a1c1c0df01ba3d8207dc0fb0a490c6e9b29260828f051c18d437d82820ada1bcca9318f20b44629437783da2942083c2f305e2041ca22437586fa324c1c18c2a86c701946274355843e4bf2175c4c3191d09c60f88a9e84830b149694225ae4e32aa098d12d264e03cc8dd909d0cba4cca031c01d00c60bac33082b3054211145568acb06c60f9c13c80c30bca04c41ba824107320d54138822506850906556837b07562f241908acb04825d146c74375906a364a098c01d00c60bac1f385e5026200843268a0b088a0a846cf8ae704460dd450f84d5094e3592112c02103f608921bac2a1021a088c1128a1f039a347c364436384f20d8c061409f813e133425f912a86c705ec6c085631b1d0c7e2ea8a6a85d7007433084450566018c2f281b105d612ec151827f063e13541748ca6863f0ba495342eb87d60a8c13f8c1f063e0ba62358aca8567112400e408380b6020a138c30b05d21f7a112c6610542088c1108a1f146e0eac11294ff056609c2098c349003a17941a297b702620a8412d804305d504c6330801d0892111403181b12f9e010c04082a3115e09fc56592ab026205543038b98863f04c4533422d8baa0634ab441cf839e086e01a803b205d073e86580372025068e572813082ef027c99484c7225d030e98691bd24464cf4696912e813f44d499784c12679018e00e836309c613bc031809f06860d243868125008a179422d8c010c9a2874b7980210d92172c11686f6813f027c031801d06c6138c2778045004230041a18129091a1c3407d86c9063e08ac50f409f8692018e00e80450436018c07f81290732073c6a7956680c7086c150801d088a01141b184ef02ee04940cf81a3013e018c12d409f80424f0427d40638042018c01580c3013d05de15086610042553c09483ab04b603f46c5817684370074022821b198213bc222848d01fe08c413c837504b60c5c02488af00ba2b2c8dd92f723e24cdc84e85df0be21a5a1bac30b2d560bbc362837686c72eec00e421b803a11242f28a2904350b261108ada8437011410d825b2a9e4f0441993670591086e15180452bda0abc10d812504421bda10dc2a3025207ec156821a866b1f4456942c9941e2fdc4f641d1a6624cdc25f9326803b0cd400e808480ab0154949414984d629a200ec33504aa00741ba82c9003a0cd412a940b0f8635b200ec3350592198400e8341278255d435d86b90d6e05241e7941b0a6214940e881d7299a26d2164c36305920cd412a837585425cb21b1c021059200740a486610546189c1b1873b079d0d8e2f1833504aa0d14206809b03961cd2164c01d0bc60cd412a81490cc2008416493c1079e1cec72b85e3068a37ac20686f101365de40e881cb14050b26010801d0bc60cd412a81490cc2) (ReplayFast.packedGroup 6 0xa5e0328bc08183039c042807b00fa197c15081730f9e189c103967f10e6030404d901d13ee479414b801d121d0a5e22483eb2ba6123427f40c190e60214118865f054209e40b987cf019a189c0608c711b3e1114224948f068a116c31b8bcd2376427499992a70a9a4cc2060cd4f010a52ac02d8745141a2f34060820713da0abc37b8d6f095a283a139c7451ab21d220b9c0e702e653d413987c3055e050433e8c71054209ac6cf8bcd14a2502c222844907d65c2456484bb07b6329a139c08500fa02fca7a82bb1a9e09cc150831b0bca11142248ac9052d0c6e0428173017e0aec6a7821f04e60a84135843f044608c403294f506362ad4467431ba9ea1f3cac08d6f2c5626bca6f831b0d8a04b41ed83e50e710c6e29383db286629ba139c17329ea221c2f2827306365602139c0bf010a2ad4a478a8b040e535422682732c7e275c3b284ab094a14aa18dc173110e179404280bf0576087c6a78223046201ec03e806529ea1f3c1038631018e2ad428a962b135e537c0628789291e077c28989a106360e2c61989d91875144e29985870976122c5a44173817e1f3c31382070cc2050415d8d4f02e617942228d3b163611ac4398ab519c905ce3e78627040e144c04280bf0cc2050415d8d4f12f6087c111807b00fa019410387431a161d04299858718ba2ad4b15846b2aa2140c04e875b106a05ca289c65b16350bb628980c680371d6c33e821d1a160bb400d4a8b9a560e2c4614a6fa49a492c9288a6f22dd0a5e073843f0c6e1134a3f8bcd2e1212ec0d18ca715160a5a27dc1a300ca2dea1d4c4fb0752419c0c590f0963735cc5058530863731946228b1b18a60c9418d47cf99f2178c605888701ce021403d81d51b3e1114af595f31f3a57a425d88731b5219e43e7852099f3039c0ea8cf9088a57acaf98f9d2bd212ec5198da99a2e2f340984cf981ce02142f18cf904461f4267cc1d501ce021412a843f0bc6302c443807d040e1aec35b826b04da0abc2ca87f70e6e21c406394f507b60152605c5e30c4e081c3c78da90b96302c10a82af19f1302e07385e3040e189c6d48ce707d6172c6cf8141181536a62f185bb0f1e1e0c2478da884bf097c1984da9817e12ba6cfc01d18e1365649386368f2302fc4f647719f12096239acbc30a6518ee31d88348c2343e420d91048b4f169c8df85d32325169e2ea85e125a508de8bb898f24a90876aab85fb2b01036e89a80db1b3e445a06dd01f1b2a3dfc86b8043229a036c11882372dea436206dd13501b644a48a6831f21ad036e222914f01b6110c8a440dba29a435c123914d226a1a2c6ca8f7f21ae0a7401b80432b1210543c8883b108620fc89185ab0c321854309938d1176204c45c93df00ba438431e8207013a1dc48a2802b01d6036c1f585af2c5258ac283913d0936157424b40db8b56169c25d84d5227a184424b849908ae141c2b085590a72121465680ad01a2036c86c80090e6a08726cacd952299367e20d914c9b2f08c40424d95884244d25bccf5b16f242822c8c6710b211c3e22d959880a320cc028462d8e1e18b262cc1b126f22bc24ecc74f0ab2286223ac47513b106ae0e981cd0355102e2f180670bf6102c2898409040a1cdc3ab85cb0d7219f462c4d9389e25d0a4edc9db15dd001e003958a98fb107c7f64c51878a31441e3431b98fa0c6c9444c7d98fa49ec261925a98fb4d9425f925695a305a4a5f4ac989de04b207dcd9309de0fac2d796b701f614aa3b0cad1159231f2147c0e90ec103ee020828f01f5364e41995f4812700f40494d8f985a2a146138c3719fe30c20cfc0c72b0103f607e819e87931fbc0fc83c88a1b055461a850d186105760ae8b68996f32dca2a4d8b8d52385a6c3d3d31086204c41d9399006e185c048843329c202b429a8dec9af30f3cb8c85a49adf32b4ac0451d9ae614726b0cd6122bd35963a296489ac3359490e8d61240e106c90b4d6b89da5d0a6b2cfa91aca485a6b0cd61243e57cc90d4d61a092485c90e80b91076105445d921b241e358433c90dd0a0e143c90c84c72c713596210921c9ac30114277938b0b5e485c20a8421241e3ea4b8c8a970259330601b82490daa16aca7046c7808a13bc660410b82161b1c28784d52895357602093889aab355492280dd20b135569238d55249245b482c82471ab702e45b9c83f10be2dca6aad16d248e091c2ea8d55246e491482c844514d648f26aad247083649126a7c255010934e6ac48791107a169cb264d3380ba149c33c8080937b26f45894d2d80ca29366138c3b186a2a145268b0c99fb33f468fc1412a1d33f660397a499e31d441c28e3699db13c4ae54ce3965605541998ca28a5b0d242964c8f8f4a09ea48fc7c1123d14b6198852d0e912cd62dc85b113f62cd263fc86907c531c612c808498b72b643d14523806e58bc29149c18462021412646d58bbe1b5410847bd8e7655e237fd60d2a765a2a286cb0d03da1f8437f813d18b630dc4e0847d0a1a5c5420c87bc93831c6c4e09735161a0cb45598c2698b71f84586871b027a03a45428b0d08fe01cca78860d1382313e559973496770ebc59d4c0f981e0212621c065185d308e6ad8258984309846314bc183622f045bd4c1fa78e1d94ab6488b840a35821dec88b077922264448825183b04f4ab94c15810a318a607c2550bf9)))) (q (q (ReplayFast.packedGroup 6 0x258c12589710b1616242e984a912fe132c0c681c12d8d12a612581bb0bc61e6c26e961d0822107c4ae895f130e1cdc02e850f0d862c4a20cc97104961314bb888bf1182229446f8895285625bc2c585891bae25a422397a112fd092e4b881bb13163e742f3800f130a1324af5938b130e25cc00b841912ba092c4af878912c6138c4bf8449088612a44b744e3898206342c5858910f615b44b488e5088a2114ac4896e899306ec2c58589097613cc270897f2f52258a254c64112d10a563cd84e909121bb2139c6b501f20a520ddc1bb12e1071647088950c9d06ee402896112de06ec4bf8973053a071400784cd031a2d64b6641c592ba1dcc264898b038a258c27182730b66257a139c1c512c61dcc264898b09c6581c4c28419130d06ee4b0880512de07144b1895d09a625cc139898b0376003c080854112d212a4287895f082226122a0c58f11b509ce221827312d106ee0e2896312ba134c2eb858b0b1a0f849df84cf117a224444a85411a5e226c431890d1a6e25e428796eb2b86257c0dd8b5284e7163cb5988ab108a20540e28963006e0a74b66962504e6003a0e2c1c5131619044b4856b088625fa320c58f11b625ca0e2c0391c7d06ee19681bb038a1ecc45086412b5e1064ab7427382fe09ca46dd6b32d9222aa450c58f0b1a2ac244cc725198121ee048858f0b1636ac46d48059142262c4ca800f0b1e162c44c8971012210bc455881512c2177440284c3007225744b1806510f658944c3817f1ab9226644c8968932b228444c88bd12c1236e2c585892f41025e44a818d012d22f64b88969131617742678804914322644b085e512e225a4450844912fd22862c585891bae229c46088e11142003c26697a0914357b427184bb1b46258a44cc96112e22264222898a9133261445089951132211405c89729143111c4bf44c98b1616244ca84c917b921ee0488dd7275e00ba402cdd711425b1a327d69d12e5190e46d856c872b0194b30420f8bb62dcc10741ad811e02446b0416f82de0e540d645fd8e4a590c4d24389803a0aaa15fc64f0c860afa1c3c3211b8904fe09f8c0684db087c537413f84da297c010813f01d201942fe8c6718ca087c23e974518820c9458a413f876e2b541c3837b117a04fc6178389198504fe0fa80bf2af65bdc09f89d6870f2e441c38c2e84db21ec13646cd8e123042136c0bf287e29d41108223100a02fc52f83b70042039c03e8d4f04da123436683aa84db09b43a096b70e891b36a7d826b0d9a28ac153942d143d29d652f83b72aae2f345378321158d201652f8a75043e08544024a7594be0edcaab8ce3179a2b1a537c0bf1ada5e7c15a4805965605544028c888d7f18c43c840e38d7e01040714a5fa91e328a4d8d581136124a65ef8c251252302215cc141057102962c380a514bd12be11184ae94b745d48bc853722f92946be382589427035449d4a0f916a096a3a1d0db21e243b4805874321d103067fd80db01823dea364cb7b03ca078c5444173994232ac6438cff194902ae0b980aa87bf1b24ad883df1a82159c69e49fb8ace079ca9493f50331232e26588ca82eb00944fd86f302ea11024fbc4ed2a2927660eb8ab6820f041ca3a44afae5212ba4ddca0129951b06a99860e83c3078466e4015802a1b024d7c3992a3d1e464748879135d09b637286df0f21050e05f802119aa087c0a1826d1ada275c18747b7843e335413687b68d83009436041db8ace076a248c1e9092126be9f694a086e30f6c1b8838a847708c4042823a92b727ccaef494f995a26845874611a20a43fc4ad894f21f2184420a88b521f5256e2108f6e929f441420d90fe9197132406d4611891a43fc30880e91196441c032868f220a10842e78f6f22020214af98231201a253c221895b21f9253e06d88cb220e440c3d5918e9197232c88248cf98b2196456548cba202232c467894f026a08c422290fd21fe4034af980db0ba2256e53590c2929f3dbc21090fe919f43ec20a90fe9197184487f487b86f61232438c13d298e3072434c6a9098e03ccb52437184d60dc40e98cb6906b08844ad47d78e4a036a3e7c841121a362a2d9d5ed0b66514a33dc67b129e2d423d8c7010e5114a628785288f13143cb2c47639ae621c23afc4e10f611d0e30f9429272659aa072c3b50e0203921ddc3bb14fd1b8e26786e28e7304f43eb471395c64422286c50d0b951bde841818b251d08e65ed823909964d4a0c7c18f031642da371c5dd01e21aacb4c4269a72e218c35582688b8f1d4c5684207840e2802286c5c70a19194e19f808487ff1c4c1ff462d87c221a22dac1e714b515363298a50803703a400d416dad6e05b21b3ce5706cd144e1f0887a835f00840d7450d8b7618b2256c57b0b6912ae21b8636894b1b9cb28448d81d20aac00d82a2882f33c4a548d34863756b401087ed0f461b8c5094273808a138ca4c4177937605dc3af876282ef29d48d1417382e6499c20b8fbc82e710542108fb4818312fc7bc401b81ce03041398887003605cc3e7831b010a1d141038259055e05dc032850c8037039c042831b018205cc3e7801b091a05044d7401b84e61f3c0b980c101ce0c6c443807d00f6044c465801b091b2f34062c7451419006e05f82070c6e0314b3f801b28810c6e0608c0f01cd09cea4780c102e6039c3e78c0f04e5) (q (ReplayFast.packedGroup 6 0x430469c871b20090c3687784e721e20c3448588452b124302252d0f3084243aa0b7c1f702dd0b3667e84a5059a03a4272c065186d0b3627282cd161513960328c5300ca2f4c23e84b3810a2dfa0e0c1170aca0702257c0850b4912a62be8532894b019470a42bf857e19b224ac47d2fd9114e39984c90dbe1b94500444184620214220833d04991106118854908821fcc3ff8453046206ca229c231010a114a220c441046202141188c0708a72b2c5bf44418cb22db21f4d20b07d20c841e086730882336434c44418cb20c841e0920b1ab11006b2e825887d30fa43f887ff0cb202141908c6287d30c841e08330874f4cec3ba933c874b4c9c99b84c722590c6e4e989e284f7195413d8b0106350e7632d86490d99011e0968046862b12fc369430f8d261a3c85c42438486576a186c06514890c2e0328a1285eb19f42c094db061d07d60748ba115ee0c945d440e3825a07d407140a9819a06b4054415d82ba2bfa179c7c70e162c4a178d2cf2376394c4c742e78bb62a043b986dc804b009472b42c38ce210dc200850f16e10a06956918720ea0a646c392a284bf3d6406e8fe4840f00ec103425387d23832104cbb5101a5892103ca811086207441d88bb0f7216842b093ba805b010418b802d025105d60aa8d910e32358c69a8706829b1b9436f8a01058504ce1358362820b0cec04240258f3a009437287930f0e04142c986050d7a081a082c0250dca104c3cf87870f3a12940a686bd0f264dacb8f961105e64f1c6d7839b06c2005c00f8b1327163e7caaa8abc804b053435e80252c220e5c08286f3068a3182082c6bd004a58441b0814d0f3e1e7410486eb09fa26ec0824025804a1324186831509ca1af4a03879f05ce05d437584b5026600942648315061a1be40a687930f0e1b2c1d2839b07420bd400f8b1304a620cc12f874882eb00942648315061a1be4173814d0d7a501c3cf87930f3a1e1c3658175020a1d7c09984e5074a0e6c1d082f5003e2c4c129c0e918e22d1c12e8253169e0cc434e92810c0e24a20bac0250d7a1bcc2648315061a0bc4272402585ce1e7435e8175020a009437982f1028100963ce81050d7a501c3cf86eb096a04cc14086bd05ea009424a845285e305341cd88d70a0105d617381750d7a082405f8491140e14b40fc839717d505d63c986bd0f3a1e1c104890f061605041cd88490e2a29945038175142a113a173c717099205349db91e505030e6c0a0414d85020534af980e6829b0b9c3cf87930f3a1e1c35e8453029a1b9438685930e763cdc6cc414d8f260b9c35e82090a6214cc38b8f2b0dd613240a6950c85cf1e7c3ce89a90a6658441cb96090d7a0bcc1cd879d06c20b9c0328025073a0d2c3cf8c1f278e4dac3c384a50912555424a874285cf58441cb87930f3e1af4179801f278e5c7c3ce8787041250cc25286e50912249c0b642818f3a0a020bac79f0f261af417a8afd02e90a06082879f08a9041635e828105e20b9c26483150bce1e4c3c38209020a14ec209844110920e9a220c3a109c90b9e35e828105ea00943cf8afd09510a0614086bd0bce08244f9827a8503110400b85e727161104173839b072e0d841bd86e709da0a042c3840d19d22f2a254c5e70412249ca1b845088830e6c0a0879f0d7a0bcc1b085e70f261e1c10485930992041459a831507ce0af20bac025088212cc2d88174892b1af41048455286e179c493449180422802209d41329ea0084abe8413092a02142488c63069219b44994491a82612a42099765092a55f4a7a8021181a24ca209c4a908261e6c3ce9367092255f415c44918952104c3ce879b0362178c3c1878f09221af49b587150fa11246209862709521e0c3c7957d004255ec13b849103ba281c6c244918c4e178c3e686b7095e1f42007c00f0921174e007887081cb003c07245c5801e29722c7c00f27711636007877a8b17003cae44589801e57922b6c00f11f9071e00781c68ad7003c4044541801e24f227bc00f127113ce00788fe89e3003c47d44c98f261e1c0ee4413899209ec20944e598e2095a271c7eb0c92196c3d344c9aafa0502254c58308261254ad69284892b1954209441f8fd6316a209d57d08251066a32862e882753d4a09836284e7006ca65424b949e1b9c3a0423997b608e4465913e838b019458641c18fca24fc42941bba1421a34851409789ae1e2201ccdc50259003e12581bb0072003c04b84f70382092c0e283e1089e07144b781bb0072003c04b824b12e2340c4b18273118a21144c284c9083e257c4c38da5046256244b941c192f203fc4c2841f0381071620981c512c5104e04b84a91309071601c80970376003c5c0897909ee092c2c5858d01f21ad424d895d118a2114b0281bb0e7626144ba95c712e5025e01c800f049606ec2c5858d0b12025c4b78413038a17143ce841912e6258cb4e88911176124c24a96930d4603ac4bc968f26d65bfc27893b70eca35320e2c41312fe092c4b8858b0b1206440e2441989ca1aec51e441392fe092c25e896312ba00e400781bb0d76514c4af84bb0202104c0e0d5cb130d025e12583e129cd00e64b8824b0072162c2c481c112de10644bf84cb012e24aa20cc95d03822614264895f037610644b184dd04961aec1f0850f2c96113a264c411049507060e08984838b07142b641c18832) (ReplayFast.packedGroup 6 0x7b424a87d9019212a4190839302aa181c64c87511d1a32cc33580e519160cec0d944fbab8203242208bee892b12a40648eef19ad07b606480e919a503262548eef01d20c8424a80c903da05545998b370c0e3a342468b29072606cc3358b2506761d440728b2283db07b42548eef01d2125406483211d1a12341c9839f02aa250c27197730c0e3124bab86310e0206cc19d8b8b190a1e44648449589521f541c98d51067a570477780e9092a2ccc59b8aed164a11f420b449583da138c24a88ed104a13ec29485390f2218c44a8453997ea516c64845299716516c5b444fb97ca516c64244e39732326c66d84c592a21afc63544a980ca12a4ae08441179d12a60738085067601a403280e9186e30d423e860c894f150c617446994a2021a14bc0070c0e1172089c113094d068e2ed8d388227068c0898445008622bc2468080841322bc58380810c6e345c6ca8b170be5068e089865912864a9c254811309761114224827909de135414b8611255241d495181a3254a00d410442979542044e22484a9052e13bc0898469128612ca234c113089212a414b84ef01d212cc03288ce82270a5caf984490bca11a4338811288d3111431b88b508d10a5e22484450bca131427d82971f3a044c27144fb898a250c95344e3915e18dc18b44c5898a112414b44c5a54e03a4222883716e201949bc44b3836213ea254c0431062129e6db869b00ca0aac61b423f8f9e2a02005c863271a0bec11f8c7300162cf2252c231096510862f685eb1d8222cc27943c98bce1d7a035c59500d50a463c184a4845f299c5578a9d2e6e1f4a052c2e916fd026e010822f0f425d7c2c1857d0caa196c324866101361084010879b1a76129c29980a52139026e3ca879b05221e6c3a286490cb6198421087a1079200844e6809b1a8d108603c84a900421e6c27143bdaaaa04b4186416b82d60d76299807882d70214b7180e902d62dec1c583af249e1a341abcc7918aa484464041bd837a054473342db81d230f45888ae118a90896378973701b507be17f84f080f301e493880dd20c901e611293cf24b207bc940927103d601940a08693152a543c34f95850fda2a4c222807915322dec22481eb24fe53a42ac8a90844b07bc940927103d64a0c345869b00ca2a520f7c0e9044907ae0f58fb904f245ec0f780cd18e24a044cd90650baa50d405c8b5d23fe210c41f801b1172217c9ef92831a1a0d5c31e82db1f1248449388457090908969e7822524b107be0f793d686af4a04932841524e10896832928124e21a4c06e8225180e266c53f4225a0ca07bc9388bcd04da0894941426d888a11aa112d27103d63ee43a4804327162f34b71816b25021a4c032822512124f7431e926b0ed210dc221800724fd089622b80dd00ca204c45488b900025acc242926b086e110c93f855b199907be938928103d63ee420a88b524c907ae940842124e106265b08f0705a237ea081c189120a18541ae4027956632ac1d88355198e087c59981eb027a040c5cc826d1556019461b9557004e335465a826304d602d464d8a6102ca0d740e387af077905a6677812d0c21040e13684e5004e040a0a1c41319b5040e5598cab166607ac1aa8cc72afa050c66a8cdb155609ac64d8381111224b2013caab14a632d405a8ab3195607bc66a826b19360d546638263043e13142098cdb070208941ab815502d206140138ccd23ca040c2bd8d7a898b2aac5298cb5016a2acc65581ef19aa09ac64d8355198e098c10f8b9914c205941abccab07622ccc112813d02aa071c0c2887d06ad050e5eb8142861701941668c37161a2acc0458c2685c701cc59342458fd6269a08dc2ab059901d603a9746823358f454040f5a0ce418c8368207204902b65af97812e4a1a349a18207265902367f584591fc5007e00f944a80f32e14544402f8ec22b7c632400f8bae0ca436c87730d524ca2006c0f5214a00dc5d893411ba64d0cafe871b001a115499b94170235003607a90a5006e2ec49a08dd3268620fc9ef9597262657f4421881310764e347858443267a0034017804300f2036c0c6893b015a03340678009011a0204007805b167a47e203cd33700f2036607d812c805f4d0c9a080f5214a00dc5d88dd3107e4f7cacb931308864cdc99e884310263fdc017830b02fe2b2406d402fa686176c5d890a51fee28dc1229788801b429499e8bb1006e4d0407a8dd310862074409802f01b60634056800d023100be5d89343214a4cf407a80372682374c421880b102600bc346883f27be18f4afe869b08aa03642b4933701f62bda06cc0f500f24d0c9a0868d05c501e69a084ef01b24d62017d0a51fee28dc017800900f10b8e34d8b5481b34d0c8529589064200dc99b883f27be210c409881d107622ec27784e709aa347406c411ba14a4d0cac4806501b64b5c4c784bb098a4cdc99793412bfa4bfc38d852881b3036c99780f300ca3c2c99e809f031a24ec51884970236033c06c85390ba50b6616c82e286bb05940e3887d06b914ee3228bac8a5b0d041664501848e1754360420981e6082227ec035031a0822252c78f03b90c36879830d21ca106c875430d894a3db46cb830d094a3db487990eb082a22d4873430d894a3db487980cd061a43d400d900b21b651dc860430da1d643bcaf980db0b9e1a4c805830d07d6))) (q (ReplayFast.packedGroup 6 0xa4710816c851f0994a9080bb069a3714147434d8462077c044828d17660f3a144c0650462077c4c7808884cb02ec7a58087068200520efd5210176206a0a8d11b081e0a22044d2d31e9602ecaa7911b210602240a886610d3636fc51c8dfa82a301940a08b7b199e063461b92d11b7e0d5c04d4089a106019405d83cf01120b340a08b7b0dee06341d792d12a1e30dc3038dbf2b022acc0aa82951b1e1fcc1a090908113022434d8dbf17321bdc34d80bb1e960d341538015010a136409989f88113534c330865f0c9a1274ac08f4b079e0a341238085017601641bc828900ca2b2c95d90831d3a0f4c0448aab166632d45cc83f302220284ad1408981762b2c00e8c5d0c623d2c419828d00ca091c46e884110ee20ec9cb8021079e181c343869102aa127c1db95bf0b7a0e4c0448339066e0a84b7f8151193a2c240ef82ff1b420194067826506a20d4c2c7449f8312243c2938ab905a212e224ecf4b051a091c04294d3003a317405d85d500ca05fc6e29581121e2b2c6ed8ab921061a1c34882d10a462e24ab58ca0869b0f3c146824729a636fc05d845500ca37ec5fc8a3909d2134c40d8cd309c631b416289b717c10a2688d910b082a44520d0c1a108a902ee7a580850462033405d801b04f656045e640bb85125604227809d110a11544398f4b010a01ec1e797030af202ec5e1854702da00543e18d04851317641468f4b010a08c403280e9019a09ec1538c37061e1a3ca1a920c81773d2c04296e3089e01f41e78885013a15e45e18b4d017509ee14685a7193a50d46934227810a3d2a05dc3cf18ba3d2c042887300ca09ecb71807d044e0a2425080bb2e69089e298853310e6021403e96e318e20a2425085250176127c113943285131f34139427b879e21cc62e845505125e6c3e0915a802b0f3c7a58d4f2b020d3413d80bf003a212400a873484f70d347a583cf1a9e12740a0801d278209ec299449d879e3d2c9e095811a9e0adc4428735069a0fde00e830a851f05541478362869b56047a583cf1a9e03a41a683f70d424f04299853103ae2764bcd849c8b6703cc29b8bb50c85139603282d11899101e0b287510b1d00b6419802c880b1fcc848400d801a470a191c68d09c907861918078803f101420385bb003d066ea19807881bf0cb40f040dd81ba035406f8d530335037608b821702ae0374411882b033516c615382cc8b0f1c640aa458394161d1a2bdc72f066115d65988aed0ace2cda2b0ccab0702326a011d7370ac62bec3da80228ab32d5c1928cf68a9340d485b90192152092411f45438056088450e453981920b6a294c7252385049e3f5812682d702fc0b5406b8f1e01aa103c4bf040d1436009883486f318b41bc42458dce0912285c4d50b65090e0328242872b00cc1ca44d9819215d21d2c3a5128110d61f08c7e85170a2c37f44018d121712179c5b70f3103de358843480b3021420080210a0201040428321062e016402e84d901ee104c51082f30c8a194457780650a62194c526450189de344a27dd0cb049244c2265d04f261d12f62659147222a12f489d44cba5ba132c5d242958f3617040ac829489d703dc00c863a817b021406480bd00ea032440d8ff289531f6cae241ad902206b213ec1b104f912062408c02892b222c3a04019808a125400c8a210082006402282ab08aa59c42d244958082093424a8019145a3714254886d0082125402280191b8a11549fb85a4892b125434d86590031125602080e709522b9a15fc5e90a1909ee4249557178506ce2f78500824f1b9450d407f8a4e28fa00cc0bf0082125400c97eb05990066166804104c20cfc12d82150642019427d812716f612540228019021e142c03f8b3b02820afc3a681b30df2078409d978680ff0104166825b09f6049c24a804509d6149c656807f04f60d8a03fc38b075e01fa285c14100ca05acaef865515d513ee24a804109f602fc096841312ca0b3419f83211a5913ee16684a98082098224ac2cd008209840a0950f059a0d045fe82da88bb44fc9a991cd2dca4b8221dc43b007e00dc841443b9aee464a1f8c44d089e026c2c2404b861a012c01d902486f3343c8148035218907ae29881ea835b03340d680a686af52f4185c0bf059a0bce0e2834105b70554147c06506162a120f6c84b1619071605f8362836701940d98a8682d70194ba58b1c827f01941bc40bf817e039a071c7eb195a0bcc4459090817f05ac20981411ada353c4bd806900ca2dec0f68215017e0b344dc8273038a092c09f80e3161a04ec22e41c580ca2dda0b5d48f02d60a3c03281c502820b344dc83f103da35b410a80bf01d20194b7b8b7b06ae5ecc641891318ad05ae0a08d6d1a9e0b341478065038a26e41f881ed04e605ac034806507e204ec0748af9177a5db416d97df179a5f4c54b850a82d701940b5928a851f07140738495059a57040f681411ada26e4139807d1a9e0a3c5e686370c0210ec4a7428f82760334166823100ca0a3cb92936d03760c9401b8bbf05a50a3e03480e918f23154147889e892b02fc07180e7027e07b409d82cd2b8205046b680bf137209cc03280691a9e1174a1f8b7a88bb019408b830d051e1bbc8a5821683db0b340a089b900ca309a0d9cc3d05a2311a072c0c9087d001e003845d15e6188c0459209151d0326254848d09f6) (q (ReplayFast.packedGroup 6 0x15345f88171180e0c843188a030d9613b439d87f702aa23c43328694813706bc052809b08920b3433085e5180e00bc0318f9d02920a843ef82b50d7a06ac15883aa82930a8c63b81b1029102960b88235059a16943308449035e301c017858100c60a841358f9d014a2ba20d7c6590599069e0d88af082e30b346038a210cb21114174416786ea1d6c1c540e58ed20892064c5b506ee19d205ec7eb126d02960d8863880730394aab402f802a00e41a0802f01372884166402f805e005401c8341010a032422280a5002a032401c8341010a3f5c5394039805600be32a8015019219641908065059a0cec526402b805600545108538805700bc0fb8015089200acad08477073e1f0c00c955d035d00be00a80bd002a00ac5108449088a09e4064802f159600e47c48a0e807308c4064933323764c2c84e9331187e1754291818d2a9e44b2017c01504da2882015c539002b005404d86610cb619244fe975f12f61fbc3c58021182a098412c8833278200b402d848f0056172c021806502820f2c11c8c2e802b00e4017816702e200e40d38015005e06964438aac82e3305401c802f034a05c41e241a5807200bc0b883c70f86073401c802f0c9a197c23682bb01cb4e0465681b9276d00e62d785b90b7e07940728039182a16fc2dd85af02e20f141e381cb039a1f041ff81eb19f617ec18e832a82e30a8455640e5802a58543fa85bf0b5e16ec21c4039805e305432c8c07159616fc2dc85af03ca05542bb9358805f00e401784ae807300bc22285e50892301c0108c150cb219346e28a1f159607940428a0d0d763e742a58c03062100be032802f088a35e2017c1a504c200e400a802f1a3e08ca01cc449007100be00a80e504c2069cb71802f29ae20640e48171075a0f12017c25900b6020418b80430a0a00bc22e40e5adc6069c0d2801504c218c407480e512f601f403d89c32c2a198c1bd86250c6e250c0ec844926b218ac0328c8318f631d4bb48b1e83b303a4b0a89c30cc6189431b8d78834f069400a82610b5e17942f186510cb600e40d38e8d1af1069e6bc8065186e10349ac8c8318f611aca6f95510fb210a463a88b70e9e0aa45bd41a5834a178c3a241a5ab7e0734b3780210fe6005413081e50c4a18843228d430eae3624385846f00ca363a00ac64d0cbe005405bc02103c9005613081a5007202dc12c8dc50cbe198413c844d002a10dc746802d13fe34941ef845c802b3e2400a41a584c2096402d96e31b8a197c3308659088a11241f580430412250c040971b2cfe1efc2a881a4816f0f1c3df83c5039210fc6e286610cb2098405b8445089222d42a881d9159606969998297266102de21f82610072197c330865918e2016c18b8d251036031201cc0b7088e00e4b3787f3010a00841e681cd0a7608c46e6939b034900e60d3809b0072111ca9096151a8a080403282cd0462085c1e194150425085e118971b0427103417842018cba35e20d3c09b0042197c32681a72c0607942bb820118a2192c28e4201ac52021a0f2c7f30b05069e04282310072523c32c827910360bc201cd48f007215fcaa785a4807300e40d381e4816f12ec05b80390402069e09681a72a6a0c2a100c4bb016e079609681a7287900e65108038816f12ec22381e50f42080432c864d0cbe28841cf8585042656dc3f981c9004202dcb0189e90aa5084e3d084bb0de201e410983c31ca6505440d421382aa5c6c40d93548403347c10081e50f4258542e082132cde1fcc1e681cd00ca10344aa8e5284271e8425d8abf00ca30dc72986931a4108060f287a10192347c2e0852d283e01942068e5283cb07941008d1f061508060f28447013628ec32e96151af1079625d84470cb2198432f8a21087e37144bb83c507e219740e48acb05e6394a0efc459085d0696565836c82a34fd40f2855b2d3502ee69480d50375022699c838316be0eea043d581002b0104a6981412b32005462e83e90082534c0a0869f0fda3d2c1e780bb0d3601640a88065010e02246938b7b03160ebc4614089a9a64de2020c2270462021c05d83cf1e9601a4020828d0112095402d821f18ba0c5c03283790416210c4098acb0266349c41994331bb62ae417782d11612321c6508173164e0bf43358527171236043f282172c4a55aa044c22704b20c2c05d8f4b27820104442808704d600741c481a50d9d010604481df18ba010462e8227010e33546a341df81763d2cb85837c808302ec7a58833044e0f3c190804102a233540ef4041862e010402d82bd19da28aa0efc28d0112021c05d8065186e090c2f88a55107632742729397124611ec45688e90e9604fa044c2271e9602ec419850d15b6335462e828d062e054413c8231010e2b2c64e827b0b4e5ebc41d93971246022433d8a490cae05b633587e52ad5022605d8acb193a09e47a58227106614342d38231062e054414697af10764e5c491827b04020a9c32f80210c9a2b6c12c82230b961a8c62e8661010e11c45c48ddb05a226344ea8ca10cce55aa043c0bb1e96021c14781df01763d2c16080650112553c0a8803d051a169c1098843112e05b42898c6c82db0a3c13289771e960f3c05d82c1051a096402d95bf039a4f043f9873102da1324236859509120d3425d8288869b5a3c47c416dab7e07340e587f30f9205045169581138a) (ReplayFast.packedGroup 6 0x1c9400f88ab114e228c40f8815121a24040188121023a029cb39832901da07a406886a50d4e1dbc2cd81c70d0a13ca00fc5e52e1211141f591c92372010c20a91a51a6622d4074801b22c63e0422b8d30800711240038003206e40948048bab206a40ec81885d11b161aa412940038892001c00190b701b641b485690bb0a6e03cc2ea89911c9a20ec0c793991176044cb1388d920aa355400d862705420d849e082768007112400385df003e406c1869019202a1c943548537062a245448d88bb108a126400188e6803f177c224800701ea007c85a87250a91007e540883d12022104486883b27321794103909b21561c94b3983290ed21ddc2cd81130cfe11cc5fb8f81209900762f297090a021124222801d2132425c8169095040e404200ec5e507d612ecb84850108921114003801d003e014c0469119224a1054893408d8bbe2a04420890d011a4c5493693210e4a362a046c20704264bc420a930880a7036c9919325045a4c6200fd1af234210548db401d8bca0fac25d97090a02112422288b50036033400e894d1ac1007686491b5236200d40c680f3035900062248445003a08949af817700a602342ef82111086000400f8fa9050a025200fd35f0bbe0844421881310764e6400f80f7050a3eb40c684cd0b5a4f0c7d5810b1f41007e7bd8f6b1f02187c22b966b003e3de207bc523144e0e0c0c68234812b3fa47ba84cd12390006112935f02ee007404685df0422210c4098449088a025413c82a11f92148c12f8000812b001c029826d1f12095a046c449088a400c06d82271fd5014e0bb801d088a02340bb8225003a11242228053012a3fa42668f74812b177c04a84cd14d63fc204ac5df0469014e112935f02ee177c108883b2732007422484450472090c04880531ef63de47bb8f730a6e077a029c09107aa177c1088843103a20ec9cc81fd000e00c41248fbb1b3a3f7c7f88ff908b203cc9dd823f01ee10c43fc8095030e1c7c391861b00a6163a124c18d00ca2c62121cfe91eea081c7f34239844a4d7c0bb85df0422210c409881d003a112422282391fd23dd412f89588473177c003823914d63f6a11cc091090e4d7c2ef821110822434421881d10764e6411c8fbb1b3a3dec7f8803108b210c421785ab0c36187429e86d911061c7c39184f28473177c113823594d63dda113c091031a019427c4177844a007422484451f1a3da47cd8f950b5a3e4426a84491f2a3da4266800702ee136c12e8be8844b1794149408d9fee02342d18fea803b179414984491ec2007426a88311ece3d3c0038f5326be11247b0801d09aa3d342668f5b002e3d8c2ef821110822434b3986a3289610542878f568443001c130421780ae44c2109d325224e081c98b42098492263a0f5c655191d0526096814883b3165c15b41a99ace0caa0c9ca0907dd05e607984fc819322141534099866207aa026c17917222cac551807302f22cac0648aa3009a32f465f809919721d2c47688cd06b62acc359950307da0ed409e84830b1602d4ac08cb0813332fc04c817d859e2fa204cc483165616f455987390e9623b447588251056055c1bd806501aa2c140c98165192a2fcc1cb8c68809b32f402685bd01322fa2026caa3165605e4064804d0726310a026cb91197e2cac1bd804d19860e84621404d89061f9438d85672a5223a447588f510f220ac48b817d192a05943a889831a6a27ecae78ac3285e277464481150222570c2c68915016601320bed52911d221e419e93d105ba573c64a417982f207dcadf8be882f308c404c41718e020cb4394409b80ca33aa04cc4411ae1015e8df93412656081c99c401d9e9a3d747b382071e9d001e00386730136543c905801d2f6e4d7200ec0070136482c339950f02e20074bdb8098803b001c00e80570136482c339950f0ca203a41a297eb0e56087c18b81d7084a06a20b8c659000d015e04d80570442096a02bc057000e026c12a86a0803b001c32c801c814b088caab401d800e19545909521000f05c41fb8209088a0ba400e8209014a198404d83f70892388401085e3088a27a42a59743000e096c519897d1fae0cd2052c007003a0fdc04d84ed088a029412d400787ee0074104802102e2178c1f5809b0cc2010c12a800701022c1c02b802906cd05c6104800706c5007e26a850f003d018e0fe820322d50076104800700c60d8a003c2091036026c1a08155042614cc298817106760824010832105b6153400e82b30cc2193414984d5088a0f9c58d8477042e0e0c0ec800702fa05e4201854a842f2aa454d8aab14ce1c041c6421381360d040154171805e082404d93c106820084298853302e2153400e83e7116a5c2432689da8413006c04d80e704aa5cb2100d0cb202644c4a3b90de8373184483a92a3255216b495241af811605520b8c09b068214e20a4c90302ba036a04dc1af059a00741008d6b0136301c0d782cd003a05c404182010a9a0a4c1598445146619845bf8063029211dc0dc87c516f213540ec4201835e301c04d82cd003a020c22280a5946630fa04dc08502e206bc11a8c0701360b342a6801d0cc20acc2228293014a11dc6b581490f8a13540dc8a372eee076480981e5840e426a0ecc0d51fca3fb42d68f768373298c53e8567150505260328383237a4ce49868d11213d029633081af003a))))) (q (q (q (ReplayFast.packedGroup 6 0x114418918700c641d4956829d1b6e357a031c00b09de3e740228831255a4abc3b992a908860a02027d343214a4c4c1ee91c280173e74062800b1f3a001c99b91bb266a0a6c3ba8ce91abd00ce3bc83a68017044c5744009810212940048f9d0066002c06240339452002c06b84ef1f3a0114418800d0526173406c80650d360984073808917e24db405d81bb2e4a29ecbc484bf0ad24cac44c932c801701140038d3f145200cc2779671025a0a4cafa85af0abe51fc79e89b100161a6c07382ad0826001c15385b1094e0b041b140339f3a4cdc00393350bae34fc7f791bb19d20e5441f885f1fae0b5a004c081001200cc2778f9d17760032019cf9d266d002e0038d930019002604084a5001628a400386cb008a013c03180e309de59c4096812f02fe157c004916b0e2246fc8a991b9238229a48de85ef07ae12fc3b98267235e034429a80332002211c8b0403380665c0a068c5712d2500ce232958080130114277812f01d604b451480070642043c00491f7267e4cb499d9243214612fc01b80d116565a5c3908303136632f2004c17f145200cc8f7932b2136562414e8008806700cc81e80ed23e500ce0bf80332672427c5c19589001320ec27c8009144900ce25f877301da1ee401980fb1eb503b63b984bf006e1ee2071ca29000e46ec99a80d7264e1b2c99881d113c9013e5148007008a03fc3638365266647c48dd9327266a17440ff85ef01fa035c094854f266205fc84e877304ce00dc985828b12924882005c6cb0102002c36380c480171b2c04084a514520314277800b00c649048f0922f22d6415c91f85d10e4a17bc01b83d70d521b542fe821110762eec47b86332485002e36580c509de28a41bd82030d56002c73f91e322ee418493a926f0bde177c01b83d701f20844b4b883b107e2eec181886311ee4f7c93b8d8d0c32185c14e9269144a110c004804f24e6040c27c400b8d96031451480f50e4a03b40aa818501c640f401b800a81eb46fc8fa90a126560bec28b40ed8e4a05540c2915301c70bec12c8be2801713bc5dd85df042220ec431938d001647d417d8b8712d64cac28592fa80171aac2ef82111086204c41d872500161b54725903d23ee1dcc14e876d0ed6068c8f98681088647b44ce88db0842289a068c5df17a2084200ec619003902e627d830c812b023c4fa95e081030204a6992d3010e0fb40408065210602546df800724aa160412782a1251e464c2d383b9041a20fc42f82d301aa3f4409a824f07720194106883f10be0b4c15086910c0e05542de8b892b8a0dbc4764095a5a6034400384550aaa0c8404080950462420c8c9838901720b541bd883f076e530c42f8b8905ad0346040808725a6420c2c080c7012a08c492a835523260b541dc928f05424b5459f81a2814f038c1934095810e04d45f882511fa1020605382cd01024b540038261012a016c05f8316814f01940538b7b010202540a0910d01a203b4acc816b022e4b3c0438cad0a4e02fc54640ed80ca4b54003973524a9034606880a701024b5400392d3012a0814166814100ca5a141e295bf079a1e5c2e09615005e03b416285e3157e0a5426b83fd25a2152c34b40ed81a20b34adf815481a34b4c04092d5000e49548c9910d1322210443b8095059a01940538b7b0462050406883b72a1e07e407a8339066e045c17c92cf01da013407bc527195a021a07ac2cd01a21c6c55980ed81024b54003925500ca06a2068c0a7017e07ea053c08125aa001c92a83e9038a104c04092d5000e0b341e082c1046609040aa4095859a020496a808d800e0962040c63125a61a6c1914053813a555c39a40498fca5f8a018c00718e1007e2c284dd09d2148200ec28304d1000e22484450bca001c000850107d65c2425d801d0006024400f803700a6177c024830d042220ec9cc88bb010244ec89891470d5214dc249842f0a0e116401891208103177c108883d12022104486883b273259cc39285ab0b521aa4307843108e644aa024c001003e014c28085e52e120fac25d801d000602441ea80430892001c540883b1086210441e9399103a204c4868901009202044ac80cd08d102062ef934b265249ecb3987250b5616a43078473086101265408841121a20ec01b81fd000e1aa410380f30ff2012404080cd0036253490096732455014e28085e52e120fac25d801d0006112406d8053267a16b499740538a021794b8483eb097600742228003003e1124029831f2761014e28080db006e02442f283eb09765c24224800700a64d3493e934f031a264441d88432732204c47196ce80a7140406d80910bca0fac25d8449000e014c9ad9289132220ec9cc88bb086616ac51840538a0216b406d401f803a14042f2970907d612ec0018449003e475c06d85ad2395007e04884450bca0fac25d97090a02112400f90d12196433486986a90a6e014c45388c10926141c0188415218d014e280844921a21794b8490cd0a6e432c217962708b242fc863801b1169007e22285e507d612ecb848449000e007c8ea917d237a471c39285d10d5203cc6c589151176105424b91a90a0e00c633c88b4803f00d404885e507d612ecb848449088a001c0c6801f22ee45e452d85b301e616845da88bf101a22940538479085d007e0c68035012217941f584bb2e1216b48dc8e292392) (ReplayFast.packedGroup 6 0x17ec65680512a1e5664ac286590586291c2c880670d7a13a49e89433001a01945a54067804a01f407480312b0a164402884db00ba0c5c281844708d50146042823100d20362018c03100f9009632c80e9000e1b44003802514a617da012c025000e28ec074808d0bf6019c6568f89182e032c13687fd0b4a0084003831706d650cc1ae4025a9a600940038c14804b08840038e332a1e02346568025182e4edc3258d4700f100963258f890ce21464685950f000e01441d7400da4e6496c20d92868007009403d400180020034003807b01d209b423a84a5000601a41308074801b1114074800700f60314235847480030034003807b138211a41308a7300ea2fc457f8001090100360478445003600344a185811a2d023e01b84490bca221cad9844504da023c40d827d06f60674053816f017e179444389ce817f18c461d8b4b18662a1461a8c290ea607c450c40a7889211142f295b3110e206c13e819d06f618c46918c37187630cc5428c3516f61d3c3c0408facca2b2c13e407b80f603a4003808388d201f60038659184101ee003807b09da00542248083006e01ec03e844509c212ec0d8881b06e2329a041c08303aa01f403d84ed02b200bcb32408383aa01ec2768007002a111403d84e1006e00842f2800707ce19340a3808f18460f9c041810c811f01ec27680070442078203ec07b09c213b401b879d0976206c098407b80f600dc2f283eb04421e7422280210892001c5b189e90a9609345398bf517d22fb42ae838280f7111401b8449000e06c403d866116c61bc44bb82a3103609fc0dc407b806e112440d84b280a30fa403c404b8bbe08fa022c59d11d620ac476882500e606f40478157019e162a01bc0cd01d202fca7a800d01ce523c603848d00fa01ec1188bcd06f6115caab867d043a2ab42359581033e01140288d4f059209cc1318429095600dc02584550aaa038c16b8861117212149f38a49014e26841ec40e388fa4db407585c70ab100de03282d310ba20f4071830f2e4a00dc10540e39752340468d8d190ab6171a025c0bf001a039c5e6867d04e6301caab8d4f00a20114246837b00d2523ca7a80e901c6012c0758ce11a0e2d0c09d87e90a8903ae23e936d16820c9466f40e381c611f49b68b9f064a2bd2071c0e915ee2f145d081f51599012e05f800d01ce2f3423584430cfa12ac1398c0700fa2ab4aab82c91a9e01440cf9581043a523c025847d26da2d1432b85591b12268424a95b0809702fc00680e7179a11ac221867d180e01f455695570592353c028819f2b02087422b8231291e03a4066806505ae218442e88b9107a121407182ed0096149c24a8cbf290a13145b2404b8a662924277886b0096374c56940e381d2038c524807881c72684af5874481b357cc00140ad815a015a054c00707e9023e4a981bf1cbd007e3898610801b039c00f84a500160204066827900860034224801b0bca20c42228201097602a404790a1129a4892047c279003e0204005800d0892179422284a5019a006c1008043106212ec05481cf011e374a054d02f237a46bc0bc91b92e1246ea047c01f00160204006801b088a17940038449039e09e441d88432732204c054909f2126418482596270a6e426caf497091aca4292006c01f0102129400580cd04f2023c85191c1267e44cc5ae85d5031a203c006933a811f007c04084a5019a09e4047844301b242848df877f261d036600f8081011e110c00581cf019a09e42e780d9205e46bcb928b6681b309e400f84a500160362047c01f094a002c0668279011e038c84f8d5b2379038e13c801f001602040719725205e0334865893b102a242c4e391c32be646ea071c279003e002c252808f01b3073c066820e81af57cc84e408f819a42848df933914da44c200fc0e71b2e039c042807d07c2022400f800704aa113c8e8843c803f0224246808500fa2c1c1f08c712dc6023c7c48cad0bf62a5c2c08e8d01d209e400d8885089e115421b879f0c525c0400f87f7097639748ad8236811f5b8c24683e104f202247c48cad0bf62a5c04784eb0b02006c44285e908aa0afc6b982c927d2271403681011a121d8a047c3e1011232b428385a7011e10d44c788912386432c45d882f05e2136c8dc408f9f120f8425d8e53137e136c29987c30fd6027c255858481130f84043406387560f6c30840518cfa26e2027c12d061a2d6c65e40458cfa53f2019cb312e8a2c9a006c4432621002e0048081008a12947ce800b09de20c4031800d0066110c14c805100661dd48e190a51b0e4c4a006c081094a002400584ef008a20c400682990112035c04084a50012002c2778f9d008a018c006883105320224221804f0aaa0a4c2e6810f0f961eec41d883f10c622ec9ef863f0b56184c30b86150e7a3b6c987871b0e421c742b684f70d8e231c469923b0a62134407c85071c9253e424d4089808a13bc418844300a3428c8e0933f262202441e880cd00a24da2006c063001613bc7ce80451062114414c8089001a4d0c99d91c1132e064442084f91102023c1c7922706960aaca20400d801613bc02288310532018c00680d7a37e034634d82ab064500367ce804509de20c4044800d2b1221044408d5f29c216ac14985cd0e7a0344303933881a30644bc482d10721022681790a30376357a031c00b09de)) (q (ReplayFast.packedGroup 6 0x48c0bb85e710a2264c094405f9b9a1d1c02f826f023902be0428c3e80f7021405c82cd109201ec6e682b70576074c0e681d711aa02bc2f39362815f02dc0f0407ba41602e400b82cd1092049c39b80db010e2d8c09483cd0396065200bc08501720b343df87c90d7202bc42482bb039a075c1e680170856033c2bd85e7069d005e90580b9286202bcaab87c9056e0aec0e981cd03ae23543df83cd059a09ac11d8bf1010a381407b89f7002e006417b807b017606149b640f7a41602bcaab823b0f920aec0e981cd07da1efc1e682b703ae23545f8808510062c0c0c2831b11623b0206dc4ed0a4e031c04340afa86202e405784ed01ed02be0b780db01720b347c4804b1b8a1ae44e086f50bce0214096815d015d05be06d80b90d720b34556826f04d6537c3b340dba4160b3451681288173012c5158ad924160b346e28a2d17e61fcc220807700be098c04fc1791809015e5f28bf516d227ec5f7404ba41604a201dc00d02dd003e007821703f608040fe400f8172003c8de91c3237246fc2e88d8b12322074403801c801f02e400781b500ad003e6cb85d50172027c0ff803b11ce21044868843112e1754025800f265a0074b63808100a24c9a05cc0db225e44c489590cb0172174418a891b108a073c47341fb83f646fa100c2170baa07fc392926f040e49ca0ffd32f267a26d40c6801c83fb1f5c18641fb8a5245da0a1c561028634520fcc925166507d666d8cd7166e086464840838b8603ba010c02112b500de01b808283cb00dc23441938042064a026c037009900b601b802c83bf00dc4cc4059806e016209fc037027d01d601b807483ab00dc1174189806e06220e8c02108a506fe010839c826700dc099414d804205320ddc0370d9106e6010829e836700844de41ad804234ea092c021024906a601b8270824f008409341a3806e20ca0cec037103501860108060832300dc6c0418f806e0dda0c3c037175d061601b836882f700846734179806e1eb20bbc0210e1105be010866c82d7008440c4159806e2ae20abc0372a9d054e01b817a828f00dc5b041358042191a098c0211af904be0108a1e825300dc57341238042146a08ec0211415046601b8a78822700dc9bd410d806e2b12085c0372781040e01083ee820300844ef40ff806e252a07ec037128d03ee01b81fa81eb00dc55140ef806e2a72076c037155d03ae01b8a9e81d300dc54d40e7806e2a92071c0371551036601b8a5681af00dc53940d1806e2a12067c0210b95033601b8aaa819300dc53340c5806e2a9a001c5e7000501560898054817f32b412c409d806e22d202ec05d011300dc18b401b9f0e02247e2809d00360aaa044c03101123f1404e801b06463f32053c03117e1006e00d8082813b3f1404e8fcd01ce020a04ec0891f4618647e2868b050e304cb344097801a4ea400687ed1995023e35686b109e102363a2841f0afa1442044c0370062206c9554083801a206a029c00d18bd00fe72284c3099e44aa00ed09d00a600fc04183e1003a031c293850f1656118439d808f122100fe01f80538112020a01fc03f026a023201fc083205e0f8400e8231006e1604063850f213600fc12c891100b60c5c0919012807f020c1f08007089e2214488825500a50076041902f07c210ec01f801d20c20ccc85086071445007600380a7017e429484e8097214641d43ba808305320f8421d902f0ff620fc9ef939f21261784420890d05d6426c421881d1076218c01082ab08aa05042698d2f20ae1b8c00e901320960064080809d0a85025e05f909d018a3d6c8528007010640bc2f083e1072a11544219671112e025a062c0a7213a001c851803f0e36020c1f0825521421a6c227832315b6032402940bf800e020c1f080bf08aa507484e40bfa142001c06890a2814f0214046403fa13a00fc053873b02a9029e032909d011a023c830902f01060824850408f81064284208908d00ba020c638803709b60c5c6ab403f811a00fc042808307c210ec8178007214209544f8903d037606ca01fd0a1011a4274830902f010642942ee803f134a10444218841211a225c486808f2c5616eca298097a77e404a047d0a501060f8484d84610da5023604183e11221020e84e800b21060234af98b792026023484189f7002e025c84d80f3214240bcaf980831eb5023681790a5214212940059013150220ec45d9083011a177c420890d10d2426c04780bf0a1e2de40538051214502fe5408841121a177c25a90572d46570a053c08f094a002c8098a8121062104486883f27be565c8498443213e1dcc08c83290b56181c173408f8016404c84184cd213e112485184a51502110c849883f27be565a046c4a52106139c26a81e5213d020e8418083094a086c473883f27be01a45bc89f7002e025c84d84c1213e110c22490932b2e428a041d0830106035c7ad4083a13a420c10d85e7094a13b485085d511ce57fcafd883b20c222ec3de9057011a14d4b4980832135023684184ed0bce4284aff90610f7a415c39d84a50436239c41d88bb13ee005c6e7909b0a5e57e2041c153213a418439d83c880fb1d4407740678cd22512018c69b001b01f4006803100a2021a018c00701d2003404183ce804b1e0c247400d801a001c01280851f1233d2012c00d000e1dc2006c655004a001c338807d0062) (q (ReplayFast.packedGroup 6 0x4c00f80050002012c3f587a30eb24ac402180410896104c00785e90206009411181b8804b009429380c6804b06440968d7f07c9003e00280010096107c006837b0082067422583210066104c3f58ac9001e0274063850f004a5a9c5634025818201cc01c974501d5003e00280010096107c19f83210082112c209800d06f606744f780012b02003c01c85272e8a0092025c043001a1e340368d050e160964656823d010d010e00080051d7a01042258413001a15f4515819d00020dec190800f13dd010605484de803f104c0008c3501a211fc00f8b6d0389007e5bd800d06f6001404b8397068230dc614841f0fca05942aa89570496555200ac1172905003e09681892f01003600281eb002600341a08005000e2f642098ae50f560674007844305020aac0b3400f800a00340038bd90eb6104c00983410f56247c75893f715ca1fac51787550a5603ec00a8191033a1e940078d7f010d00561a080070346042c25b80610322010c1558375003d00360028001017900160068015000a012c020943126063082020c00d00430d040094015801a014453b873b12ed003600686df0dca00542488488802b0014006873b04c2093401086e708261e1c3ad875d02ba1842006c001001a1e1c08d86e5001a0404002822304b50036025800500021fac3d486e5029a0744130805f1841001600680050e620a44af9804b08a900163e4800d2be60014043400d80a21b9437383eb0096005420986e7008204b4006804b058e068c1898bd5097a00041fc868d1bf5010637286e7286200141f58086800b1fac00297191b120102025c04b0f0a1e7c3f5805103ba12245748d8900a9014636f86e50921012e37286df09221e7c3c282c700961fac1e3404b8f0a1fac0ee879f00961b9408e85930dbe09d4083404b80421e143f581dd09121e6c373841306ea04d468a818902c1008620986e702590036373802103221b7c372800c8043025c026400d801a0082023c38500f901063728192807f12ec072402f80022f1a015c001240500960b980ea803b09fc1c54015801a1152007c081083a360c2618c7c801306345c540038aca06f406e40018002003400a80070006002403282cd02822aec11882591f120074012874509b6032c0078260804b3e2400685e30349007600382cd001a098402c802f0389002600180090002003400a961501962962004c003000200540068007001209647c4801d005e00942f1806502322aec9ac401d803a000400680651576050400180070012096426d8f890462005402c800f800e00949cd85e3088e003a012c00d0cc6270c2fc401d800e098400440038006000400a800d00ca2aec04383e10bca1124005888703560ae2001c0650002003455d82cd000600542e09615010e21641f08449039a002cadf83af034d000e000800d15760054b0a958100820f8422285e50892002c44381a7000613d40e9816b0d2e030a00ac00700120984000800d00ca2aec003800904b20094324865b003a104c01595810082014400a9359023100ae02d806900ca30dc0a083ed1e5e06cc3f78119027e06ec5fd402580020504035401d8012001c3f582590cb619240df8025035900261668001803a0004003802b007e28b49ed8cf328362ee44008dc5001a2fcc043858104c60a846378155033a08540ba83a91ac50006006819d0056001c0aa801d007e14cc25d8a2d1b8a09e44e081fb131e0204005805100020984004403f808e00ac00e800d000e19843fb8259121e088c097803f05ea021c0289433015500fe118802b003a09e4006814b0bea08840288059033a001c0408155007e263c0fd4047801a04a2015c02b002500e65c480e28057001c12c801d00562e9c043805104c100ae0158087000e096400e84db195a17ec2059091025e2f2400382591f12243c5cd826103460bba015c0071a26098200ec01d0026001c130801d000e079412c805b011237343a285e3001a021c7c485fb0b02032c2358627054200a40988447016e366c0c48bd503210076006802b000e066c32f801d015e001c487401d800e17dc48780070c9a00e2004c2cd0012098c135809f0cfe0b34004826b00ca1b5a004c2cd14222ab4702804717e2004c16685812e42021c8df922507c2002489882a7003a4f6c22284cb2681011e15182cc802f0e7c5b440138096004c19e87f3059a2fcc6a8808500ee005c9b193811092555c03d8733015a02e40ee8595057621943b381d7028a55dc0238a1c8173004c03b82cd241611045f88d51000e117c0ae812d2f0102b603b8085002e031c9b1407b8e7e300422d870b083101de009804b08821cec03b832117c62bfc09d844115fe482c5f88075159d005e0098017067a012a00bc01700f6004c003920b059a35442208bf101721cec56495812f02057425d84e709aa250c05640b9a4161104009800711e501ee009800724164e0411d8bf1002e33a41668d51241608ec5f88013000e2b2406397810a4e057200bc3430027005c05c82cd00261b8437484910912012c3f9898100bd004e90581290026005c05c920b059a371451687f308820f340ae812d13d22fc40e6807b1b9a26046dd407b8fe60f1c244867d2ece076415097808027021c00b80b9015e1cdc03d80bb15ae004c4fb40bba416005c05c80af0e621cdc23384890cee) (ReplayFast.packedGroup 6 0xec00d80650046034461382d1000e2acc16640238096002c38d81e70036013c02880ed032e1a3401140518016006c019817f00a61c6c25d86f100a2006a027c04b0076006c019800b145a013c167805315fe2acc59140538fca2b040e0404f8076002c00d87e501d2036419d80752805012e00581e7003600cc2b2975d11ea2234000800700963d7c1688026809700cc00581db010d00ee00581e7003600cc2b2975d11da24840bf87e50076013c02a804b1d120c8402940558036002c0f380330aca5d74476892102fe12ec38082f90e3604b41958347077e0c34304815c80a71c6c25d801b0066002c51681630de2014601f8b36809f002c0f3801b00661594bae88ed1242012c005801b0fca01948238b0c8097181c00d403b80161c6c0f3801b00661594bae88f5111a23b44908001000e1f8c51a82d1006e00ec013c02d06fe03ba00dc033004e001c032807b0016006c028804b07260e7c02c809b00b9012e032807b007b000415540398b7a004a00dc027000e002c02b81f100ca01ec516807708260c840aa805500ba1f84bba88ed11de23d44128817003600e4a2f815f0386062c50b403980ae034c03880a70676016c06f81830b19006e209805d00ca01ec013800700aa01dc0aa83a100ae002c036801b01aa3774337804a8037009c003806500f601dc0aa83a1145a006c082807c805b0e6c016403180d63352013c00b076e015c032807b00020b2c053802700625d12013c3b70642009c030403186f600c4016c06b054900460028a4080172dbc01c803d005a32cc0058b310022013c5598586809f002c1908a2d19ae013c5cb95bf0b7a1fcc0e6839319322ab413194a110fa20b404a8cbd005201fc0cf404f870e002a01ec0e303d22cc2016c0e3016a014c335800b06422fcc64c80111b8a2e5c5168cd71aea1f6404b875102ca0ecc016830105fe071c5be402d8ea20ecc2a0808910fe0bf4ae7400b801600460298bef059e038a005c00b00a6038c01c8ab30682322c0d78b308017004400580e300e62cc2008c0990022055c01683730071004604c804f00d200441868079007a023a04cc05301c60554168800700a6038c59880850116025e5598c8a809f025c25d804e812f12ec1ae404f809e352401c408f801e335c034801100a6279c4f580e3000232f42938cc51662021460e813d0462208446483e10bb21f6418c83e31a9645fc8c08e1111220fb42ff86810c6623dc0478508812b0d2c3b48b971aea02460b289348113078c20340778742003201fc4bb025a1c6c01f81470ed201dc04482cf0291022625d812d0e3600fc5ad8563031e5cdc39387011566022203bc4bb025a1da403b408d964a045c5c640898d662c8a03bc1550c0e01dc01f8050810f010c02840318062050a040c03103e901f601881f8809b00c4026407b806230da03bc0311bf501b60188168804f00c4013406b806204ca01cc031007101860188dda80bf00c4094405d80622e6202dc031191901660188c9a80af00c4066405580622cca029c03119a501460188cda809700c4666404980620c2a021c2d101d90106018817900ad00eeb9b8152806f00c40e2403380620672012c0ed01c6032469a80ee803b0e0407740118022002c92e9171048e000492f868d00622fc412c80651126021c03c805d09b602fc18685072f5e20fc9ef883b11760c3492b80f324be1a348b88065140a18f4afe85ab0ed21c6c24b84bb0de2241a008c1e500173edc01b8fbf1f7a1a2c130824d014d001e01880eb05c607140948cab195200940c381a90002167c00588ed1942227405280cb17362ab41318007171e56041f6842307c233a428a81a10555001e6498cab030e06a465480eb1a6a32bc003815517f60fb4ac0400b9952061c00080eb003a32ac019816d0852113c1f0800b00225e0200ed4bd003a00ec5c7401d82fe32a4905801c807700c4019c187195200940d4859f01d623bc40b80b501c205fc032800119560b3c0b6809109f25c92012c0eb0fc21f6c0aa8007195d00760c38b27195e03ac254807302aa04246438b8f01d601946158673045219fc2b39501192609ac9ae8aad043e08ac042801306620d24204936f02560262008c031171e00740128cab0fca03ac2418b27168e010464980112ee5009665580eb09062d1c0328caf0ace549c008803b1925007607581c319561f9459394f101d602d4650867d016232ac0e28aad29f6009400e83ab0065009607580b519422c9c0948a53004a50ca008c8ef102e23a445688f50766059465587e501d6120c5938f0709764fac2b5858d059e32940a78c8717ce0c1450b8065043e05545ff818b2aae004416e8ca10272312c23d404180ca20e4615403b985609ac00082a680672d1c6548b2701d627544e88caf022a044400f8c9300ca54e4615401f8ace50344758917105623a443c84830fb60ecc60d95cf02ca06643a88d3501421df43558137007615aa003c7eb003e001c0028a41082600cc096800f004a2dd422d84b1074a1c3c0ef4033801e00ca01dc0b3012900ce000815a804b1fac009802500822daa012c0390826044c006837b000a11fc000802507621fa416897450642014c20f8555008a2e62012c01308fe01cc002800f007600941908744804b01e419f80491955003e032800e803f0004002808c801f)))) (q (q (ReplayFast.packedGroup 6 0x20ac474887903e21f943a881991836260c69a95cf070a2b0ca1780a301e25784170885710aa2074486811f0db2003cbfb4011800a2fcc005801b281a23ac48b882b11da21bc47481f1000600cc008802702aa1fcc2258d512b7e01341a081cd005201fc018870519922e4c20b8c96806300145f9800b03e2006ca0688e911da21bc475882b122e00440138155089635442de837b000601341a095bf039a1fcc014807f00620c24101803d19922e4c64b89e105be00da01ec00b00365034476886f002200145f981f111d223ac4158917004e05542258d510b7a0dec001804d068256fc0e687f3005201fc018813b060e0c241da88cd0fca00cc525803d008a2e7201ec0f90016006ca0688eb122e23b444e88e900061f94019803d171a57742c48073036e18d43408093084d00f600581f100361f940198044806f5034475882b03e2007c08a89828063002c00d940d11d6245c41588ed119a07c43f28b25166e2bb459695dd03321d444c18a4b0c6a028c5db856e804f0014019800b0e025fdc4b6802f003600cc38d800517e6364400580011ac6008c9d4885a804721e43f281990ea2573c60d8589070a34d429f942f0d56019a008c215085a08541da800b00365034474800300660554380800f000a555c5f980030016006c3f28001164a2cac594866b0b1213c459b87530742219459c8b2e801f1c041da940d11d6245c476892110de209447487e5065a21d460c972f02e2411c35580f100de180c6f1884f109a2074486886702421b6c17284011835001603280d1161a01cc032801b01a200141678bcf0046001c0198ab30c1900160118007000a0dec2de82cc800b00140328c3b0062009c5bd871b161a002c068801b00225034475882b11d221e40f889ab135a000c0078c33006e30a4ae7898301e2066401a801e806f000c0328c2f0ae6034400d800b29b2535c616842902d9003e3198635281a23ac48b882b11d22344456947d1cd61d3c5d194e5006a0444050942f1b161aa448a9399117623dc3fc96b1092e0fec760400580ca009c5bd800b01a2006c008940d11d620ac47488d10046001c0018c2f00020914002800d001e30cc396837b28fa30a4087860b0afa121c27f403180ca002c068801b0022503401987e5004e2dec01180070fe62c34475891711da21bc0f88c1b18520b342de95bf15660dec0e68c272b3e05041da813b18664f24022950680230044013c023000e00cc03282cd00920b0401340118046001c0198065001600045bd848b0ab61fbc6198011059a0124013cab31acd008e03280d105a2006a00ac2cf0035000e00a82cd00ca00540018b7b0016008c00382c128262acc0aa8c3b03da309a011c01b00ca005416880d0802b009c00089af004e104c0118155002a001c0058031010603b2011c013004e55f401880ed0046002c00d8033002a001c0f9975d11d6245c474887907621f9401e837b0732530c07783210fba1d4434184f1006e0d64131803b99aa056201bc6f906420b7417f8c3901d100c600d801500570b440034027803600540038003007500560138155002600bc0018bf3171a01940138155002a2e743a8800b15da008c00d80c9281a23b4466882503e216f4559834106f62e2cab1813b0d96147c2638a4b080a2e4a013c00b000600bc576802300360324a0688ed124200cc1678b6915662e2c6b1884b065a1ec410a8b9d0d9600ac432401983ee0e7c0d880190b91008e00184bb001615542b18557006200dc0138023173900de00585630006006c003803700770b4406440378036001c20980428063002c2b1800300ca2dec2098c3a804f4c0c3ac84131729008e25686c4802b003403b83a316f5000e00581e7003600cc2b2975d11ea22340008003002a001c0ed888f05a200dc010c027010d0056001801500ca0344011815502fe12ec005801b0fca0ef45868341280601c45e7401580460554010817f0976008c0aa812d17e601dc001800b03ce006c01985652eba23ac4158977061a0dec04684170029000e190803b0006001c00d84bb05a205fc0968321028e0564031803100bd000e190803b0046055400581e7003600cc2b2975d11d620ac0bf84bb007e2fcc4bb837b002a000c07781471305005664f8015166d000e0238ab300460554190803f12ee0dec5f9800b03ce006c01985652eba23a443c87e5000616645918b2516520ed40b287512b9a19ac0f7400380460554190803f12ee0dec5f9800b03ce006c01985652eba23ac4158aad04c634d40018b24808f008c0aa8321007e25dc1bd8bf30076012c0238bf4809702140c040478016079c00d80330aca5d74475882b15fe02445f2403f864200fc1bd806501a2002c2cc8b0c807f008c4bb81548077008c0aa800b03ce006c01985652eba23a44688065000200343f5800f000a004451f803b00ee0e5c6198c31126230a201dc00b03ce006c01985652eba23a44688001000e0b4401b802d018a039c49880ee8047012c01183210e3605fc01d810d0e3612ec00d8a2d0de200fc076403b809e012c01183210076002c0f3801b00661594bae88eb122e0b440038a2d15662fcc64880471909013e02580230642002c38d81e7003600cc2b2975d11d6245c0bf805f145a2fcc0ea82cf17ea011c5f2404b804600ec0328c27059a019438d8c4e8047) (q (ReplayFast.packedGroup 5 0x1400180f50002354400380d9002603bc0088321065e056406b870d2b0e1eda009c005000226ba008c009001600146a880072afa03b41c080332e89003e0aa8009000a00cc005800101b2003c003968906f6104c15280ed04d60072007c009000603d401b800480130014005801b001e1554011801300120e8400880150ace005c5598341171605540458574802f00140078023002a002c2b38009002e006a00ac023001200141d0801b004e001400785550046004c00483a1173a2fcc64f81650766004400581f100662acc1a08c9102aa15d409d9775021223a4069856a8023008c00280090742003c000855500260044019800b00322e742ad8cd1003e2acc00a8c9102aa058c59b401f8046001400483a10062006601180050012003c00d800b0ace006400bc2cf002d00660008005001e155401180131486002c2b38009074200440198ab3171600540aa81630ae90056adf81c9039a128c014979313d900260078023000200142aa801300222fcc00d803300160a941318009145a25dc637857502aa085416797f7180a2acc64885671ac500462aa80050006002c5c8855b0ace32ec0088cc280130c84000800500460a94131800f0aaa004c5f9801b00660024332892f055e15d400a8155059e3014559801b0066002cbba88ed124207c44c48073104e1dcc040401580020014152826317e600cc2de823b180900260118039000a000401182a504de098c0078555001200f43d58865068e08ac0bd400982aa0c84002800f0aaa008c0098bf30016006c3f280330aea0b3cbba8c0511da2acc41292092ba220a400440139aa256846e2839f00321f0caae8add036100463ac9302801f006c015800f002600fc0028bf30022003c00a8aff006e2fd45f2899f1346002c00d940d11d620ac0f8804116d2028c4c183850222007a01fc00f0036000c0be4011800a006c1688dd1000d003e007801b156600aa007c005000600040078c89002232440118077145a0d1c01ec3a12822073496295ab0eaa1bac4f640238056006a008c00b0036503400789cb11d6245c41588e903e200143f28033164600440aa82d1000e2fcc64287510a7e00f45c580230332306c69a86fd0df6251201ec0050006322401bcdc52b421f0c9ba955d024a369a008c01b001e004401b8b8b058200aa01bc00b00365034007801113962724475882b03e20014168800717e616f4642837b1306044401b401180360b3c5f1400f803600ac0028011001e00c403b8347145900c600d8027859e2fd2007c0050022118c00d800f059e2da2007c011000a2fcc005801b000600cc00782cf17c9003ea0688eb122e) (ReplayFast.packedGroup 3 0x255c31a86830b1200d4ae786af2c8203c440688630e0623da00ac02f0009003e00480330016001c00a80ed03b6003c0644015800e0024002803300160004209802d019203bc1bf9744801b003400a83b70016002400780c903ce001400d80330002259c47a888d242200843f3400d802a0edc0068009021900560038009002a03b46e88004802b002c004800f01920014019800113f64e84077400d8016002400780c9000a00cc00680ed13f603bc0098bf3000d004e004803300160edc0ed805f00d60c8401d400d8012003c064800301ea0014019800b000201dc0068245000e0dec06281511cd5003e00780118012))) (q (ReplayFast.packedGroup 2 0x400780150192006403b83a10cde055415280c501b2098c2ad8d6911da23a4412887911a200740778753296e0d7c305818b01be29c416c401d8006002407a80050eb64b1200cc015000a00049d08017801203b400d803300160324a9488e910f2159c00680ff01fa1f9403280ef004a05941c28cf10c32) (q (ReplayFast.packedGroup 1 0x1400380110192004c00b4001800a002c1908003001203d4000824b021900160058321000a28b400c400b801a000c00480f5000a002c00d87e50066) (ReplayFast.packedGroup 0 0x4800b000a0434004800101da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36276 : (runProg 6 (evenMask 217) (s36276,get4 s36276 0) p36276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [17, 40] [30] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 39] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h44 h70 h76 h82 h87 h88 h90 h100 h102 h104 h112 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s36276 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R Z6877 u44 44),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4440,Z7430,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,Z5260,Z1809,Z1809⟩,⟨(R u36 Z2657 36),(R Z6160 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3602,(R Z6993 u70 70),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1080 24),Z4782,(R (R Z7679 u44 44) u116 116),(R u24 Z1080 24)⟩,⟨(R u36 Z2049 36),Z5416,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2860,(R Z6467 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R Z7123 u44 44),(R u65 Z441 65)⟩,⟨Z1351,(R Z4926 u76 76),Z7786,Z1351⟩,⟨Z2186,Z5660,Z2186,Z2186⟩,⟨(R u63 Z3025 63),(R Z6639 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z676,(R (R Z4106 u76 76) u112 112),(R Z7236 u82 82),Z676⟩,⟨Z1504,Z5083,Z1504,Z1504⟩,⟨Z2393,Z5984,Z2393,Z2393⟩,⟨Z3203,(R Z6748 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3432,(R (R Z6901 u70 70) u82 82),(R u65 Z26 65)⟩,⟨(R u87 Z949 87),(R Z4634 u112 112),(R (R Z7469 u44 44) u104 104),(R u87 Z949 87)⟩,⟨(R u36 Z1837 36),(R Z5308 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2727 113),(R Z6203 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z249,Z3661,(R (R (R Z7019 u70 70) u104 104) u116 116),Z249⟩,⟨Z1111,(R (R Z4818 u26 26) u90 90),Z7704,Z1111⟩,⟨Z2113,(R (R Z5534 u26 26) u90 90),Z2113,Z2113⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6544 u104 104),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z484 u26 26),Z3860,(R Z7142 u116 116),(R Z484 u26 26)⟩,⟨Z1394,(R Z4951 u76 76),(R Z7812 u116 116),Z1394⟩,⟨Z2238,Z5751,Z2238,Z2238⟩,⟨Z3082,Z6671,Z3082,Z3082⟩⟩,⟨⟨Z707,(R (R Z4198 u26 26) u90 90),(R Z7257 u82 82),Z707⟩,⟨Z1541,Z5124,Z1541,Z1541⟩,⟨(R u49 Z2509 49),Z6016,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3223,Z6780,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3493,(R Z6930 u70 70),(R u65 Z63 65)⟩,⟨Z980,Z4708,(R (R Z7615 u104 104) u116 116),Z980⟩,⟨Z1923,Z5345,Z1923,Z1923⟩,⟨(R Z2779 u38 38),(R Z6232 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3703,(R Z7041 u82 82),(R u79 Z335 79)⟩,⟨(R u24 Z1194 24),(R Z4855 u112 112),Z7737,(R u24 Z1194 24)⟩,⟨Z2143,(R (R Z5570 u26 26) u90 90),Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R Z6576 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3884,(R (R Z7164 u44 44) u116 116),(R u15 Z531 15)⟩,⟨Z1438,(R (R Z4998 u76 76) u112 112),(R (R Z7831 u104 104) u116 116),Z1438⟩,⟨Z2326,Z5846,Z2326,Z2326⟩,⟨(R Z3119 u116 116),(R Z6703 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4298 u112 112),(R (R Z7276 u82 82) u104 104),(R u15 Z734 15)⟩,⟨Z1645,Z5185,Z1645,Z1645⟩,⟨(R u113 Z2534 113),(R (R Z6075 u70 70) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),Z6829,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3550,(R (R Z6975 u70 70) u104 104),(R u65 Z127 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4750 u76 76),Z7651,(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2002,Z5395,Z2002,Z2002⟩,⟨(R u102 Z2799 102),Z6348,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z375,Z3746,Z7081,Z375⟩,⟨Z1248,(R Z4898 u112 112),(R Z7759 u44 44),Z1248⟩,⟨Z2170,Z5595,Z2170,Z2170⟩,⟨Z2994,Z6607,Z2994,Z2994⟩⟩,⟨⟨Z618,Z4038,(R (R Z7195 u82 82) u104 104),Z618⟩,⟨Z1478,(R (R Z5053 u76 76) u112 112),Z1478,Z1478⟩,⟨Z2358,(R Z5870 u112 112),Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z6727 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4399 u26 26) u90 90),(R Z7325 u104 104),(R u15 Z759 15)⟩,⟨Z1712,Z5207,Z1712,Z1712⟩,⟨(R u49 Z2551 49),Z6120,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3270 63),(R Z6853 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R (R Z6884 u70 70) u82 82),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4468,(R Z7446 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z5265,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,Z6168,Z2665,Z2665⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3616,(R (R Z6998 u70 70) u116 116),(R (R Z193 u76 76) u100 100)⟩,⟨Z1085,Z4788,Z7684,Z1085⟩,⟨Z2084,(R (R Z5514 u26 26) u90 90),Z2084,Z2084⟩,⟨Z2870,(R Z6484 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z450 65),Z3816,Z7127,(R u65 Z450 65)⟩,⟨Z1367,(R (R Z4933 u76 76) u112 112),(R Z7797 u104 104),Z1367⟩,⟨(R Z2211 u44 44),Z5706,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6647 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z686,Z4128,(R (R Z7243 u44 44) u82 82),Z686⟩,⟨Z1515,Z5087,Z1515,Z1515⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5995,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,(R Z6754 u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R (R Z6907 u70 70) u82 82),(R u65 Z32 65)⟩,⟨(R u87 Z960 87),Z4648,(R Z7481 u44 44),(R u87 Z960 87)⟩,⟨Z1871,(R (R Z5328 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6209 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3668,(R Z7023 u70 70),(R Z270 u38 38)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R (R Z4822 u26 26) u90 90) u112 112),(R Z7714 u104 104),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2121,(R (R (R Z5538 u26 26) u90 90) u112 112),Z2121,Z2121⟩,⟨(R u49 Z2920 49),(R Z6552 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3864,Z7151,(R (R Z506 u76 76) u90 90)⟩,⟨Z1402,(R (R (R Z4971 u26 26) u76 76) u90 90),(R Z7819 u104 104),Z1402⟩,⟨(R (R Z2289 u100 100) u112 112),Z5825,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R Z3094 u44 44),(R (R Z6679 u44 44) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z718 u70 70),Z4212,(R Z7261 u82 82),(R Z718 u70 70)⟩,⟨(R Z1548 u90 90),Z5145,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2515 49),Z6024,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3227,Z6785,Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z88,Z3500,(R Z6938 u70 70),Z88⟩,⟨Z985,(R Z4718 u112 112),Z7632,Z985⟩,⟨(R u102 Z1967 102),Z5350,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2787 102),Z6264,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3716,(R Z7045 u82 82),(R u79 Z344 79)⟩,⟨(R u24 Z1198 24),Z4878,(R Z7743 u44 44),(R u24 Z1198 24)⟩,⟨Z2153,(R (R Z5576 u26 26) u90 90),Z2153,Z2153⟩,⟨Z2961,Z6587,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z3994 u26 26) u90 90),Z7169,(R u79 Z556 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5008 u76 76) u112 112),(R Z7836 u44 44),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2338,Z5851,Z2338,Z2338⟩,⟨(R Z3123 u116 116),Z6711,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4369 u26 26) u90 90),(R (R Z7280 u82 82) u116 116),(R u79 Z742 79)⟩,⟨(R Z1655 u95 95),(R Z5189 u112 112),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u113 Z2539 113),(R (R Z6083 u44 44) u70 70),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),Z6835,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z141,Z3560,(R (R Z6979 u70 70) u116 116),Z141⟩,⟨Z1048,Z4756,(R Z7660 u104 104),Z1048⟩,⟨(R Z2024 u104 104),Z5402,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2811 63),(R Z6423 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3758,Z7110,(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1274,(R Z4904 u76 76),(R Z7763 u116 116),Z1274⟩,⟨Z2174,Z5605,Z2174,Z2174⟩,⟨Z3005,Z6615,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z634 15),(R Z4058 u76 76),(R Z7200 u82 82),(R u15 Z634 15)⟩,⟨Z1482,(R (R Z5059 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2367,Z5938,Z2367,Z2367⟩,⟨Z3177,(R Z6731 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4406 u26 26) u90 90) u112 112),(R Z7355 u104 104),(R u15 Z763 15)⟩,⟨(R u102 Z1757 102),(R (R Z5228 u26 26) u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6136,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨(R u63 Z3274 63),Z6859,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3376,(R Z6893 u70 70),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),(R Z4498 u112 112),(R Z7454 u104 104),(R Z888 u26 26)⟩,⟨(R u36 Z1821 36),Z5289,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,(R Z6185 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R Z7007 u70 70),(R u1 Z201 1)⟩,⟨(R u24 Z1089 24),Z4794,Z7691,(R u24 Z1089 24)⟩,⟨Z2096,(R (R Z5520 u26 26) u90 90),Z2096,Z2096⟩,⟨(R u24 Z2877 24),Z6520,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z460,Z3829,(R Z7132 u44 44),Z460⟩,⟨Z1376,(R Z4941 u76 76),(R Z7801 u104 104),Z1376⟩,⟨Z2219,(R Z5734 u112 112),Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R Z6655 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z691,Z4172,(R Z7248 u82 82),Z691⟩,⟨(R Z1526 u26 26),(R (R Z5108 u26 26) u90 90),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6003 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R Z6758 u82 82),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R (R Z6911 u70 70) u82 82),(R u1 Z37 1)⟩,⟨Z970,Z4664,(R Z7573 u44 44),Z970⟩,⟨(R Z1894 u38 38),(R (R Z5334 u26 26) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2753,(R (R Z6216 u44 44) u82 82),Z2753,Z2753⟩⟩,⟨⟨Z300,Z3684,(R (R (R Z7028 u44 44) u70 70) u116 116),Z300⟩,⟨(R u87 Z1171 87),Z4827,Z7722,(R u87 Z1171 87)⟩,⟨Z2130,(R (R Z5559 u26 26) u90 90),Z2130,Z2130⟩,⟨(R u49 Z2929 49),(R Z6560 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z510 u90 90),Z3874,(R (R Z7155 u104 104) u116 116),(R Z510 u90 90)⟩,⟨Z1412,(R (R (R (R Z4975 u26 26) u76 76) u90 90) u112 112),(R (R Z7823 u44 44) u104 104),Z1412⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5833 u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3100,(R Z6687 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R Z722 u70 70),Z4264,(R Z7266 u82 82),(R Z722 u70 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5173,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),Z6791,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,(R (R Z6943 u70 70) u116 116),(R u1 Z101 1)⟩,⟨(R u24 Z989 24),(R Z4733 u76 76),Z7642,(R u24 Z989 24)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),Z5367,(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u102 Z2791 102),(R Z6276 u44 44),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z357,Z3733,(R Z7049 u82 82),Z357⟩,⟨(R u24 Z1202 24),Z4884,(R Z7750 u104 104),(R u24 Z1202 24)⟩,⟨(R Z2158 u44 44),(R (R Z5580 u26 26) u90 90),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2977,Z6595,Z2977,Z2977⟩⟩,⟨⟨Z568,Z4004,(R Z7176 u82 82),Z568⟩,⟨Z1464,(R Z5034 u76 76),(R (R Z7843 u44 44) u116 116),Z1464⟩,⟨Z2345,(R Z5859 u112 112),Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R Z6716 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4377 u26 26) u90 90),(R (R Z7285 u44 44) u82 82),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5195,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R (R Z6091 u70 70) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3260 127),(R Z6841 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z158,Z3578,(R Z6983 u70 70),Z158⟩,⟨Z1057,Z4768,(R (R Z7668 u44 44) u104 104),Z1057⟩,⟨(R u36 Z2035 36),(R Z5408 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2840 127),Z6436,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3762,Z7114,(R u1 Z414 1)⟩,⟨(R Z1283 u90 90),(R Z4910 u76 76),Z7770,(R Z1283 u90 90)⟩,⟨Z2178,Z5629,Z2178,Z2178⟩,⟨(R Z3014 u90 90),Z6623,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4072 u76 76),(R Z7228 u82 82),(R u79 Z648 79)⟩,⟨(R Z1494 u95 95),Z5068,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2373 u38 38),Z5959,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3191,Z6738,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4411 u26 26) u90 90),(R (R Z7378 u44 44) u104 104),(R u15 Z767 15)⟩,⟨(R u36 Z1771 36),(R (R Z5232 u26 26) u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2610 49),(R Z6144 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3295 127),(R Z6865 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z6897 u70 70),(R u65 Z22 65)⟩,⟨(R Z939 u23 23),Z4544,Z7462,(R Z939 u23 23)⟩,⟨(R u36 Z1828 36),Z5297,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2707 49),(R Z6195 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R Z7015 u70 70),(R u65 Z232 65)⟩,⟨Z1093,Z4798,Z7696,Z1093⟩,⟨Z2108,(R (R (R Z5528 u26 26) u90 90) u112 112),Z2108,Z2108⟩,⟨(R (R Z2907 u88 88) u116 116),Z6539,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R Z480 u26 26),Z3848,Z7137,(R Z480 u26 26)⟩,⟨(R Z1389 u95 95),(R Z4947 u76 76),Z7807,(R Z1389 u95 95)⟩,⟨Z2229,Z5744,Z2229,Z2229⟩,⟨Z3068,(R Z6663 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z695,Z4188,(R Z7253 u82 82),Z695⟩,⟨Z1534,(R (R Z5112 u26 26) u90 90),Z1534,Z1534⟩,⟨(R Z2476 u44 44),(R Z6011 u44 44),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3219,(R Z6762 u82 82),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R (R Z6915 u70 70) u82 82),(R u1 Z42 1)⟩,⟨(R u24 Z975 24),Z4692,(R Z7598 u104 104),(R u24 Z975 24)⟩,⟨(R u102 Z1900 102),(R (R Z5338 u26 26) u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2774 u38 38),(R (R Z6224 u82 82) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3694,(R (R Z7034 u70 70) u116 116),(R u15 Z318 15)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z4838,(R Z7730 u116 116),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2135,(R (R Z5566 u26 26) u90 90),Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6568,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3880,Z7159,(R u15 Z517 15)⟩,⟨(R Z1420 u26 26),(R Z4980 u76 76),(R (R Z7827 u104 104) u116 116),(R Z1420 u26 26)⟩,⟨Z2302,(R Z5839 u112 112),Z2302,Z2302⟩,⟨Z3110,Z6695,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z728 15),Z4284,(R (R Z7272 u82 82) u104 104),(R u15 Z728 15)⟩,⟨(R u24 Z1617 24),Z5177,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2530 113),(R Z6064 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),(R Z6824 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R Z6970 u70 70),(R u65 Z116 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4738 u76 76),(R Z7647 u44 44),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z1978,Z5372,Z1978,Z1978⟩,⟨(R u102 Z2795 102),Z6312,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u24 Z367 24),Z3741,Z7067,(R u24 Z367 24)⟩,⟨(R u24 (R Z1207 u23 23) 24),Z4891,(R Z7754 u44 44),(R u24 (R Z1207 u23 23) 24)⟩,⟨Z2166,(R (R Z5584 u26 26) u90 90),Z2166,Z2166⟩,⟨(R Z2989 u26 26),Z6600,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z588 u44 44),Z4028,(R Z7186 u82 82),(R Z588 u44 44)⟩,⟨Z1469,(R Z5049 u76 76),(R Z7849 u116 116),Z1469⟩,⟨Z2351,(R Z5865 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R Z6723 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4389 u26 26) u90 90),(R (R Z7290 u82 82) u116 116),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5203,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6100 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),Z6847,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z162,Z3589,(R (R Z6987 u44 44) u70 70),Z162⟩,⟨Z1076,Z4776,(R Z7673 u44 44),Z1076⟩,⟨Z2039,(R Z5412 u112 112),Z2039,Z2039⟩,⟨(R u127 Z2849 127),Z6455,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3769,Z7118,(R u1 Z426 1)⟩,⟨Z1341,(R Z4919 u76 76),(R Z7778 u104 104),Z1341⟩,⟨Z2182,(R Z5647 u112 112),Z2182,Z2182⟩,⟨Z3018,(R Z6631 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),(R Z4092 u76 76),(R Z7232 u82 82),(R u79 Z659 79)⟩,⟨(R Z1499 u95 95),Z5072,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u102 Z2382 102),Z5968,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3197,Z6742,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4415 u26 26) u90 90),(R Z7382 u104 104),(R u79 Z792 79)⟩,⟨Z1783,(R Z5243 u112 112),Z1783,Z1783⟩,⟨(R u113 Z2635 113),(R Z6152 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3317,Z6870,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,Z6880,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4452,(R Z7437 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1811,Z5261,Z1811,Z1811⟩,⟨Z2658,Z6163,Z2658,Z2658⟩⟩,⟨⟨(R Z190 u100 100),Z3613,(R (R Z6994 u70 70) u104 104),(R Z190 u100 100)⟩,⟨Z1081,Z4783,(R Z7680 u44 44),Z1081⟩,⟨Z2050,Z5417,Z2050,Z2050⟩,⟨(R u24 Z2863 24),(R Z6468 u104 104),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3810,Z7124,(R u65 Z446 65)⟩,⟨Z1355,(R Z4929 u76 76),(R Z7787 u44 44),Z1355⟩,⟨Z2187,(R Z5683 u112 112),Z2187,Z2187⟩,⟨(R u63 Z3036 63),(R Z6640 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z677,(R (R Z4108 u76 76) u112 112),(R Z7238 u82 82),Z677⟩,⟨Z1508,(R Z5084 u112 112),Z1508,Z1508⟩,⟨(R u102 Z2394 102),Z5988,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3208,(R Z6749 u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3433,(R (R Z6902 u70 70) u82 82),(R u65 Z27 65)⟩,⟨(R u87 Z950 87),(R Z4636 u112 112),(R Z7470 u104 104),(R u87 Z950 87)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5309 u112 112),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2731 113),(R Z6204 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z258,Z3663,(R (R Z7020 u70 70) u104 104),Z258⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z4819 u26 26) u90 90),(R Z7705 u104 104),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2115,(R (R Z5535 u26 26) u90 90),Z2115,Z2115⟩,⟨Z2912,Z6547,Z2912,Z2912⟩⟩,⟨⟨(R Z485 u26 26),Z3861,Z7144,(R Z485 u26 26)⟩,⟨Z1399,(R (R (R Z4966 u26 26) u76 76) u90 90),Z7814,Z1399⟩,⟨Z2240,Z5818,Z2240,Z2240⟩,⟨Z3084,Z6672,Z3084,Z3084⟩⟩,⟨⟨Z709,(R (R Z4199 u26 26) u90 90),(R (R Z7258 u82 82) u104 104),Z709⟩,⟨Z1542,Z5125,Z1542,Z1542⟩,⟨(R u49 Z2510 49),(R Z6019 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,Z6782,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R Z6934 u70 70),(R u65 Z65 65)⟩,⟨(R u24 Z981 24),(R Z4710 u112 112),(R Z7616 u104 104),(R u24 Z981 24)⟩,⟨(R u102 Z1955 102),Z5346,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2781,Z6244,Z2781,Z2781⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3704,(R Z7042 u82 82),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 Z1195 24),Z4856,(R Z7738 u116 116),(R u24 Z1195 24)⟩,⟨Z2144,(R (R Z5571 u26 26) u90 90),Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z6579,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3885,(R Z7165 u44 44),(R u79 Z550 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4999 u76 76),(R Z7832 u104 104),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2327,(R Z5847 u112 112),Z2327,Z2327⟩,⟨Z3120,(R Z6704 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z735 15),(R Z4300 u112 112),(R (R Z7277 u82 82) u104 104),(R u15 Z735 15)⟩,⟨Z1648,Z5186,Z1648,Z1648⟩,⟨(R u113 Z2535 113),(R (R Z6076 u70 70) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),Z6830,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,(R Z6976 u70 70),(R u65 Z128 65)⟩,⟨Z1023,Z4751,(R Z7653 u104 104),Z1023⟩,⟨Z2015,Z5398,Z2015,Z2015⟩,⟨Z2801,Z6411,Z2801,Z2801⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3747,Z7107,(R (R Z400 u70 70) u88 88)⟩,⟨(R Z1259 u26 26),(R Z4899 u112 112),(R (R Z7760 u44 44) u116 116),(R Z1259 u26 26)⟩,⟨Z2171,Z5600,Z2171,Z2171⟩,⟨Z2997,Z6608,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z619 15),Z4048,(R Z7196 u82 82),(R u15 Z619 15)⟩,⟨Z1479,(R Z5054 u76 76),Z1479,Z1479⟩,⟨Z2360,(R Z5871 u112 112),Z2360,Z2360⟩,⟨(R u127 Z3165 127),(R (R Z6728 u70 70) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4400 u26 26) u90 90),(R Z7336 u104 104),(R u15 Z760 15)⟩,⟨(R Z1737 u38 38),(R (R Z5222 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2572 113),Z6128,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),Z6855,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R Z6889 u70 70),(R u1 Z9 1)⟩,⟨(R Z885 u26 26),Z4484,(R Z7450 u116 116),(R Z885 u26 26)⟩,⟨(R Z1815 u100 100),Z5266,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2666 36),(R Z6172 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z194,Z3618,(R Z6999 u70 70),Z194⟩,⟨Z1086,Z4791,(R Z7685 u116 116),Z1086⟩,⟨Z2086,(R (R (R Z5517 u26 26) u90 90) u112 112),Z2086,Z2086⟩,⟨Z2871,Z6492,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),Z3817,Z7128,(R u65 Z452 65)⟩,⟨Z1369,(R Z4934 u76 76),(R (R Z7798 u44 44) u104 104),Z1369⟩,⟨(R Z2212 u44 44),(R Z5728 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6649 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z688,(R (R Z4136 u26 26) u90 90),(R Z7244 u82 82),Z688⟩,⟨Z1516,(R (R Z5102 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5996,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3212,(R Z6755 u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R (R Z6908 u70 70) u82 82),(R u65 Z34 65)⟩,⟨(R u87 Z961 87),Z4656,(R Z7483 u116 116),(R u87 Z961 87)⟩,⟨Z1891,(R (R Z5329 u26 26) u90 90),Z1891,Z1891⟩,⟨(R u113 Z2743 113),(R Z6211 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3670,(R (R Z7024 u70 70) u116 116),(R Z271 u38 38)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z4823 u26 26) u90 90),(R (R Z7715 u104 104) u116 116),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2122,(R (R Z5539 u26 26) u90 90),Z2122,Z2122⟩,⟨(R u49 Z2921 49),Z6555,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3866,(R Z7152 u104 104),(R Z507 u76 76)⟩,⟨Z1403,(R (R (R Z4972 u26 26) u76 76) u90 90),(R (R Z7820 u104 104) u116 116),Z1403⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z5828 u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R Z3095 u44 44),(R (R Z6680 u44 44) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4257 u26 26) u90 90),(R (R Z7262 u82 82) u116 116),(R Z719 u70 70)⟩,⟨(R Z1549 u90 90),Z5167,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2518 49),Z6027,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3228,Z6787,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R (R Z6939 u70 70) u104 104),(R u1 Z91 1)⟩,⟨Z986,(R Z4720 u112 112),Z7633,Z986⟩,⟨(R (R u102 Z1971 102) u104 104),Z5351,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2788,(R Z6265 u104 104),Z2788,Z2788⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3718,(R (R Z7046 u82 82) u104 104),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u24 Z1199 24),(R Z4879 u112 112),Z7744,(R u24 Z1199 24)⟩,⟨Z2154,(R (R (R Z5577 u26 26) u90 90) u112 112),Z2154,Z2154⟩,⟨Z2965,Z6588,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3995 u26 26) u90 90),(R Z7170 u116 116),(R u79 Z557 79)⟩,⟨Z1447,(R Z5009 u76 76),(R Z7837 u116 116),Z1447⟩,⟨Z2342,Z5852,Z2342,Z2342⟩,⟨(R u63 Z3125 63),Z6712,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4371 u26 26) u90 90),(R Z7282 u82 82),(R u79 Z743 79)⟩,⟨(R (R Z1656 u88 88) u95 95),Z5191,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2540 113),(R (R Z6084 u44 44) u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),(R Z6836 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z146,Z3561,(R Z6980 u70 70),Z146⟩,⟨(R u87 Z1051 87),Z4757,(R Z7662 u44 44),(R u87 Z1051 87)⟩,⟨(R Z2027 u104 104),(R Z5404 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2814 63),Z6428,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z406,Z3759,(R Z7111 u104 104),Z406⟩,⟨Z1277,(R Z4905 u76 76),Z7765,Z1277⟩,⟨Z2175,Z5606,Z2175,Z2175⟩,⟨Z3008,Z6616,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z645 79),(R Z4060 u76 76),(R (R Z7220 u82 82) u104 104),(R u79 Z645 79)⟩,⟨Z1490,Z5062,Z1490,Z1490⟩,⟨(R Z2369 u38 38),(R Z5942 u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3182,Z6733,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4407 u26 26) u90 90) u112 112),(R Z7357 u44 44),(R u15 Z764 15)⟩,⟨(R Z1762 u100 100),(R (R Z5229 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2596 49),Z6139,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3291 127),Z6862,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,(R (R Z6894 u70 70) u104 104),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),(R Z4500 u112 112),(R Z7458 u116 116),(R Z889 u26 26)⟩,⟨(R u36 Z1822 36),Z5293,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2701 49),(R Z6188 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,(R (R Z7009 u70 70) u104 104),(R u1 Z206 1)⟩,⟨(R u24 Z1090 24),(R Z4795 u112 112),(R Z7692 u44 44),(R u24 Z1090 24)⟩,⟨Z2104,(R (R Z5521 u26 26) u90 90),Z2104,Z2104⟩,⟨(R u24 Z2878 24),(R Z6523 u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z463,Z3830,Z7133,Z463⟩,⟨Z1381,(R Z4944 u76 76),(R Z7802 u104 104),Z1381⟩,⟨Z2223,Z5735,Z2223,Z2223⟩,⟨(R u127 Z3061 127),(R Z6656 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z692,(R Z4174 u112 112),(R (R Z7250 u82 82) u104 104),Z692⟩,⟨Z1528,(R (R Z5109 u26 26) u90 90),Z1528,Z1528⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6004 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R (R Z6759 u44 44) u82 82),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R (R (R Z6912 u44 44) u70 70) u82 82),(R u1 Z38 1)⟩,⟨(R u24 Z971 24),Z4672,(R Z7590 u104 104),(R u24 Z971 24)⟩,⟨(R Z1896 u38 38),(R (R Z5335 u26 26) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2755,(R Z6219 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z305 15),Z3686,(R (R Z7029 u44 44) u70 70),(R u15 Z305 15)⟩,⟨(R u87 Z1174 87),(R Z4834 u112 112),(R Z7723 u44 44),(R u87 Z1174 87)⟩,⟨Z2131,(R (R (R Z5562 u26 26) u90 90) u112 112),Z2131,Z2131⟩,⟨(R u49 Z2930 49),Z6563,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3875,(R Z7156 u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨Z1413,(R (R (R Z4976 u26 26) u76 76) u90 90),(R (R (R Z7824 u44 44) u104 104) u116 116),Z1413⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z5834 u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3101,(R Z6688 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R Z723 u70 70),Z4268,(R (R Z7267 u44 44) u82 82),(R Z723 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5174 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6043 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),Z6819,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3519,(R Z6944 u70 70),(R u1 Z103 1)⟩,⟨Z990,(R Z4734 u76 76),Z7643,Z990⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z5369 u112 112),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨Z2792,Z6280,Z2792,Z2792⟩⟩,⟨⟨(R u24 Z359 24),Z3735,(R (R Z7050 u82 82) u116 116),(R u24 Z359 24)⟩,⟨(R u24 (R Z1203 u23 23) 24),(R Z4885 u112 112),(R (R Z7751 u104 104) u116 116),(R u24 (R Z1203 u23 23) 24)⟩,⟨Z2163,(R (R (R Z5581 u26 26) u90 90) u112 112),Z2163,Z2163⟩,⟨Z2986,Z6596,Z2986,Z2986⟩⟩,⟨⟨Z579,Z4018,(R (R Z7181 u82 82) u104 104),Z579⟩,⟨Z1465,(R Z5037 u76 76),(R Z7845 u44 44),Z1465⟩,⟨Z2347,Z5860,Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R Z6719 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4378 u26 26) u90 90),(R (R Z7286 u44 44) u82 82),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5197,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z6092 u70 70) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6843 u44 44),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3579,(R Z6984 u70 70),(R u36 Z159 36)⟩,⟨(R u87 Z1063 87),(R (R Z4770 u26 26) u90 90),(R Z7669 u104 104),(R u87 Z1063 87)⟩,⟨(R u36 Z2036 36),Z5409,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z6439 u116 116),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3763,(R Z7115 u116 116),(R u1 Z415 1)⟩,⟨(R Z1285 u90 90),(R Z4916 u76 76),(R Z7771 u44 44),(R Z1285 u90 90)⟩,⟨Z2179,Z5630,Z2179,Z2179⟩,⟨(R Z3015 u90 90),Z6625,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4076 u76 76),(R Z7229 u82 82),(R u79 Z656 79)⟩,⟨(R Z1495 u95 95),(R Z5069 u112 112),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u102 Z2379 102),Z5960,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3194,Z6739,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4412 u26 26) u90 90),(R Z7379 u104 104),(R u15 Z768 15)⟩,⟨(R u36 Z1772 36),(R (R Z5233 u26 26) u90 90),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2632 113),Z6147,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3297 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R (R Z6898 u70 70) u116 116),(R u65 Z23 65)⟩,⟨(R Z940 u23 23),Z4624,(R Z7463 u44 44),(R Z940 u23 23)⟩,⟨(R u36 Z1830 36),(R Z5303 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2712 49),(R Z6196 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,(R (R Z7016 u70 70) u104 104),(R u65 Z237 65)⟩,⟨Z1094,(R (R Z4813 u26 26) u90 90),(R Z7698 u104 104),Z1094⟩,⟨Z2109,(R (R Z5529 u26 26) u90 90),Z2109,Z2109⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6540,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z481,Z3849,(R Z7138 u104 104),Z481⟩,⟨(R Z1390 u95 95),(R (R Z4948 u76 76) u112 112),(R Z7808 u44 44),(R Z1390 u95 95)⟩,⟨Z2230,(R Z5747 u112 112),Z2230,Z2230⟩,⟨Z3071,(R Z6664 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z696,Z4190,(R (R Z7254 u82 82) u116 116),Z696⟩,⟨Z1535,(R (R Z5113 u26 26) u90 90),Z1535,Z1535⟩,⟨(R Z2477 u44 44),(R Z6012 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3220,(R Z6763 u82 82),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R (R Z6916 u70 70) u82 82),(R u1 Z43 1)⟩,⟨(R u24 Z976 24),(R Z4694 u112 112),(R Z7605 u104 104),(R u24 Z976 24)⟩,⟨(R u102 Z1901 102),(R (R Z5339 u26 26) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2776 u38 38),(R Z6227 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3697,(R (R Z7035 u70 70) u116 116),(R u79 Z328 79)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z4845 u112 112),(R Z7734 u104 104),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2136,(R (R Z5567 u26 26) u90 90),Z2136,Z2136⟩,⟨(R u113 Z2946 113),Z6571,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3881,(R Z7160 u116 116),(R u15 Z518 15)⟩,⟨Z1425,(R Z4983 u76 76),(R Z7828 u104 104),Z1425⟩,⟨Z2312,Z5840,Z2312,Z2312⟩,⟨Z3113,Z6696,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z730 15),Z4288,(R (R (R Z7273 u44 44) u82 82) u104 104),(R u15 Z730 15)⟩,⟨(R u24 Z1621 24),Z5178,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2531 113),(R Z6067 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),Z6825,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3545,(R Z6971 u70 70),(R u65 Z117 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R Z4740 u76 76),Z7648,(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z1980,Z5391,Z1980,Z1980⟩,⟨(R u102 Z2796 102),(R Z6332 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z368,Z3742,Z7070,Z368⟩,⟨(R u24 Z1208 24),(R Z4894 u112 112),Z7755,(R u24 Z1208 24)⟩,⟨Z2167,(R (R Z5585 u26 26) u90 90),Z2167,Z2167⟩,⟨(R Z2990 u26 26),(R Z6601 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z589 u44 44),Z4032,(R Z7190 u82 82),(R Z589 u44 44)⟩,⟨Z1470,(R Z5050 u76 76),(R Z7850 u116 116),Z1470⟩,⟨Z2352,Z5867,Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R (R Z6724 u70 70) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4392 u26 26) u90 90),(R (R Z7291 u82 82) u116 116),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5204 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6103 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),(R Z6849 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z173,Z3591,(R Z6988 u70 70),Z173⟩,⟨(R u24 Z1077 24),Z4777,Z7674,(R u24 Z1077 24)⟩,⟨Z2040,(R Z5413 u112 112),Z2040,Z2040⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6456,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3771,Z7119,(R u65 Z434 65)⟩,⟨Z1343,(R Z4920 u76 76),(R (R Z7779 u104 104) u116 116),Z1343⟩,⟨Z2183,(R Z5648 u112 112),Z2183,Z2183⟩,⟨(R u63 Z3019 63),(R Z6632 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4098 u76 76),(R (R Z7233 u44 44) u82 82),(R u79 Z660 79)⟩,⟨Z1500,(R (R Z5074 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u102 Z2383 102),Z5972,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3198,Z6744,Z3198,Z3198⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4416 u26 26) u90 90),(R (R Z7389 u44 44) u116 116),(R (R Z810 u76 76) u112 112)⟩,⟨Z1785,Z5247,Z1785,Z1785⟩,⟨(R u113 Z2636 113),Z6155,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3318,Z6873,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R Z6881 u116 116),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4456 u112 112),Z7444,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z5262,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2661 36),Z6164,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3614,(R (R Z6996 u44 44) u70 70),(R (R Z191 u76 76) u100 100)⟩,⟨Z1082,(R (R Z4785 u26 26) u90 90),(R Z7681 u44 44),Z1082⟩,⟨(R Z2054 u38 38),(R (R Z5509 u26 26) u90 90),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2865,(R Z6476 u44 44),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z447 65),Z3813,(R Z7125 u116 116),(R u65 Z447 65)⟩,⟨Z1364,(R Z4931 u76 76),(R (R Z7788 u44 44) u116 116),Z1364⟩,⟨Z2188,(R Z5689 u112 112),Z2188,Z2188⟩,⟨(R u63 Z3037 63),(R (R Z6643 u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z678,(R Z4112 u76 76),(R Z7239 u82 82),Z678⟩,⟨Z1510,Z5085,Z1510,Z1510⟩,⟨(R Z2397 u112 112),Z5991,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3209,(R Z6752 u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,(R (R Z6905 u70 70) u82 82),(R u65 Z28 65)⟩,⟨Z951,Z4638,(R (R Z7471 u104 104) u116 116),Z951⟩,⟨(R (R u36 Z1843 36) u44 44),Z5310,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2732 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z261,Z3665,(R (R Z7021 u70 70) u104 104),Z261⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4820 u26 26) u90 90),(R Z7712 u104 104),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2116,(R (R Z5536 u26 26) u90 90),Z2116,Z2116⟩,⟨(R u49 Z2914 49),Z6548,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z492,Z3862,(R Z7145 u104 104),Z492⟩,⟨Z1400,(R (R (R Z4967 u26 26) u76 76) u90 90),(R Z7816 u116 116),Z1400⟩,⟨Z2241,(R Z5819 u112 112),Z2241,Z2241⟩,⟨Z3086,(R Z6675 u44 44),Z3086,Z3086⟩⟩,⟨⟨Z713,(R (R Z4200 u26 26) u90 90),(R Z7259 u82 82),Z713⟩,⟨Z1546,Z5135,Z1546,Z1546⟩,⟨(R u49 Z2511 49),(R Z6020 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3225,Z6783,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R Z6935 u70 70),(R u65 Z70 65)⟩,⟨(R u24 Z982 24),(R Z4712 u112 112),(R Z7617 u104 104),(R u24 Z982 24)⟩,⟨(R u102 Z1956 102),(R Z5348 u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2782 102),Z6248,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3706,(R Z7043 u82 82),(R u79 Z341 79)⟩,⟨(R u24 Z1196 24),Z4857,Z7740,(R u24 Z1196 24)⟩,⟨Z2145,(R (R (R Z5573 u26 26) u90 90) u112 112),Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3886,(R Z7166 u44 44),(R u79 Z551 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5004 u76 76),(R Z7833 u44 44),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2328,(R Z5848 u112 112),Z2328,Z2328⟩,⟨(R Z3121 u116 116),(R Z6707 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z737 15),Z4304,(R (R Z7278 u44 44) u82 82),(R u15 Z737 15)⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5187 u112 112),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2537 113),(R Z6079 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3251 127),(R Z6832 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3555,(R (R Z6977 u44 44) u70 70),(R u65 Z129 65)⟩,⟨(R Z1044 u23 23),Z4752,(R Z7655 u44 44),(R Z1044 u23 23)⟩,⟨Z2016,(R Z5399 u112 112),Z2016,Z2016⟩,⟨Z2806,Z6412,Z2806,Z2806⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3749,Z7108,(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1260 u26 26),(R Z4900 u112 112),(R Z7761 u44 44),(R Z1260 u26 26)⟩,⟨Z2172,Z5602,Z2172,Z2172⟩,⟨Z3002,(R Z6611 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z621 15),(R Z4052 u76 76),(R (R Z7197 u44 44) u82 82),(R u15 Z621 15)⟩,⟨Z1480,(R Z5055 u76 76),Z1480,Z1480⟩,⟨Z2361,Z5872,Z2361,Z2361⟩,⟨(R u127 Z3166 127),(R Z6729 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4404 u26 26) u90 90),(R Z7338 u44 44),(R u15 Z761 15)⟩,⟨(R u102 Z1755 102),(R (R Z5223 u26 26) u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2573 113),Z6131,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3272 63),(R Z6856 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,(R Z6890 u70 70),(R u1 Z12 1)⟩,⟨(R Z886 u26 26),Z4488,Z7451,(R Z886 u26 26)⟩,⟨Z1817,Z5267,Z1817,Z1817⟩,⟨(R u36 Z2667 36),(R Z6176 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3619,(R (R Z7002 u70 70) u104 104),(R u1 Z199 1)⟩,⟨(R u24 Z1087 24),Z4792,Z7688,(R u24 Z1087 24)⟩,⟨Z2089,(R (R Z5518 u26 26) u90 90),Z2089,Z2089⟩,⟨(R u24 Z2872 24),Z6496,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z455,Z3823,(R Z7130 u104 104),Z455⟩,⟨Z1371,(R (R (R Z4938 u26 26) u76 76) u90 90),(R Z7799 u104 104),Z1371⟩,⟨(R Z2214 u44 44),Z5729,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6651 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z689,Z4160,(R (R Z7245 u82 82) u116 116),Z689⟩,⟨Z1520,(R (R Z5103 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5999,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3213,(R Z6756 u82 82),Z3213,Z3213⟩⟩⟩,⟨⟨⟨Z35,Z3456,(R (R Z6909 u70 70) u82 82),Z35⟩,⟨(R u87 Z962 87),(R Z4658 u112 112),(R Z7486 u116 116),(R u87 Z962 87)⟩,⟨(R Z1892 u38 38),(R (R Z5332 u26 26) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6212 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3680,(R Z7026 u70 70),(R Z272 u38 38)⟩,⟨(R u87 Z1167 87),(R (R Z4824 u26 26) u90 90),(R Z7716 u104 104),(R u87 Z1167 87)⟩,⟨Z2125,(R (R Z5540 u26 26) u90 90),Z2125,Z2125⟩,⟨(R u49 Z2926 49),Z6556,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3868,(R (R Z7153 u44 44) u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨Z1404,(R (R (R Z4973 u26 26) u76 76) u90 90),(R Z7821 u104 104),Z1404⟩,⟨(R (R Z2291 u76 76) u112 112),Z5830,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3096 u44 44),(R Z6683 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z720,(R (R Z4259 u26 26) u90 90),(R Z7263 u82 82),Z720⟩,⟨(R Z1551 u90 90),(R Z5168 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2524 49),Z6028,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3229,Z6789,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,(R Z6940 u70 70),(R u1 Z92 1)⟩,⟨(R u24 Z987 24),Z4724,Z7639,(R u24 Z987 24)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z5365,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨(R u102 Z2789 102),(R Z6268 u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z353,Z3719,(R Z7047 u82 82),Z353⟩,⟨(R u24 Z1200 24),Z4880,Z7747,(R u24 Z1200 24)⟩,⟨Z2155,(R (R Z5578 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2966,(R Z6591 u116 116),Z2966,Z2966⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z3996 u26 26) u90 90),(R Z7171 u116 116),(R Z562 u76 76)⟩,⟨Z1452,(R Z5010 u76 76),Z7839,Z1452⟩,⟨Z2343,(R Z5853 u112 112),Z2343,Z2343⟩,⟨(R u63 Z3126 63),(R Z6713 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4372 u26 26) u90 90),(R (R Z7283 u44 44) u82 82),(R u79 Z744 79)⟩,⟨(R (R Z1657 u88 88) u95 95),Z5192,(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨Z2541,(R Z6087 u70 70),Z2541,Z2541⟩,⟨(R u127 Z3257 127),Z6837,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3572,(R Z6981 u70 70),(R u36 Z150 36)⟩,⟨(R u87 Z1052 87),Z4760,Z7663,(R u87 Z1052 87)⟩,⟨(R Z2028 u104 104),Z5406,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6431 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3760,Z7112,(R u1 Z408 1)⟩,⟨Z1280,(R (R (R Z4907 u26 26) u76 76) u90 90),(R Z7766 u116 116),Z1280⟩,⟨Z2176,Z5607,Z2176,Z2176⟩,⟨Z3012,(R Z6619 u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4067 u26 26) u76 76) u90 90),(R Z7226 u82 82),(R u79 Z646 79)⟩,⟨Z1491,Z5065,Z1491,Z1491⟩,⟨(R Z2370 u38 38),(R Z5955 u70 70),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3188,Z6736,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4408 u26 26) u90 90) u112 112),(R Z7370 u104 104),(R u15 Z765 15)⟩,⟨Z1765,(R (R Z5230 u26 26) u90 90),Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z6140,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),(R Z6863 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,(R Z6895 u70 70),(R u65 Z20 65)⟩,⟨Z917,Z4504,Z7459,Z917⟩,⟨(R u36 Z1824 36),(R Z5294 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2705 49),(R Z6191 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3637,(R Z7010 u70 70),(R u1 Z207 1)⟩,⟨(R u24 Z1091 24),Z4796,Z7693,(R u24 Z1091 24)⟩,⟨Z2105,(R (R Z5525 u26 26) u90 90),Z2105,Z2105⟩,⟨Z2880,Z6535,Z2880,Z2880⟩⟩,⟨⟨Z470,Z3842,(R Z7134 u116 116),Z470⟩,⟨Z1382,(R Z4945 u76 76),Z7804,Z1382⟩,⟨Z2224,Z5740,Z2224,Z2224⟩,⟨(R u127 Z3062 127),Z6659,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z693,(R Z4176 u112 112),(R Z7251 u82 82),Z693⟩,⟨Z1529,(R (R Z5110 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6007,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3217,(R Z6760 u82 82),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R (R Z6913 u70 70) u82 82),(R u1 Z40 1)⟩,⟨Z973,(R Z4680 u112 112),(R Z7592 u44 44),Z973⟩,⟨Z1897,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1897,Z1897⟩,⟨Z2764,(R Z6220 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z309 15),Z3690,(R (R Z7031 u70 70) u116 116),(R u15 Z309 15)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z4835,(R (R Z7724 u44 44) u116 116),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2133,(R (R Z5563 u26 26) u90 90),Z2133,Z2133⟩,⟨(R u49 Z2932 49),Z6564,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z512,Z3878,(R Z7157 u104 104),Z512⟩,⟨Z1414,(R (R (R Z4977 u26 26) u76 76) u90 90),(R (R Z7825 u44 44) u104 104),Z1414⟩,⟨Z2295,Z5835,Z2295,Z2295⟩,⟨Z3107,(R Z6691 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z726 15),Z4272,(R Z7268 u82 82),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5175,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6059 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),Z6820,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,(R Z6945 u70 70),(R u1 Z104 1)⟩,⟨Z1004,(R Z4735 u76 76),(R Z7645 u104 104),Z1004⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),Z5370,(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u102 Z2793 102),(R Z6284 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u24 Z365 24),Z3737,(R Z7051 u82 82),(R u24 Z365 24)⟩,⟨(R u24 (R Z1204 u23 23) 24),Z4886,(R Z7752 u104 104),(R u24 (R Z1204 u23 23) 24)⟩,⟨Z2164,(R (R (R Z5582 u26 26) u90 90) u112 112),Z2164,Z2164⟩,⟨(R Z2987 u26 26),Z6597,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z586,Z4020,(R (R Z7183 u44 44) u82 82),Z586⟩,⟨Z1466,(R Z5039 u76 76),(R (R Z7846 u44 44) u116 116),Z1466⟩,⟨Z2348,(R Z5863 u112 112),Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z6720 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4379 u26 26) u90 90),(R (R Z7287 u82 82) u116 116),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5200,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6095 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,Z6844,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3581,(R (R Z6985 u70 70) u104 104),(R u36 Z160 36)⟩,⟨(R u87 Z1064 87),Z4771,(R (R Z7670 u104 104) u116 116),(R u87 Z1064 87)⟩,⟨(R u36 Z2037 36),Z5410,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2846 127),(R Z6440 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3764,Z7116,(R u1 Z423 1)⟩,⟨(R Z1286 u90 90),(R (R Z4917 u76 76) u112 112),Z7775,(R Z1286 u90 90)⟩,⟨Z2180,Z5632,Z2180,Z2180⟩,⟨(R Z3016 u90 90),Z6627,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4078 u76 76),(R Z7230 u82 82),(R u79 Z657 79)⟩,⟨(R Z1496 u95 95),Z5070,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2380,(R Z5963 u82 82),Z2380,Z2380⟩,⟨Z3195,Z6740,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4413 u26 26) u90 90),(R (R Z7380 u104 104) u116 116),(R u79 Z786 79)⟩,⟨(R u36 Z1773 36),(R (R Z5234 u26 26) u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2633 113),Z6148,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3299 127),(R Z6867 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R Z6899 u70 70),(R u65 Z24 65)⟩,⟨Z941,Z4628,(R Z7465 u116 116),Z941⟩,⟨(R u36 Z1831 36),Z5305,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2717 49),(R Z6199 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3654,(R (R (R Z7017 u44 44) u70 70) u104 104),(R u65 Z239 65)⟩,⟨Z1095,(R (R Z4814 u26 26) u90 90),(R Z7700 u44 44),Z1095⟩,⟨Z2110,(R (R Z5530 u26 26) u90 90),Z2110,Z2110⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6541 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z482 u26 26),Z3854,Z7139,(R Z482 u26 26)⟩,⟨(R Z1392 u95 95),(R Z4949 u76 76),(R (R Z7809 u44 44) u116 116),(R Z1392 u95 95)⟩,⟨Z2236,(R Z5748 u112 112),Z2236,Z2236⟩,⟨Z3073,Z6667,Z3073,Z3073⟩⟩,⟨⟨Z697,Z4192,(R Z7255 u82 82),Z697⟩,⟨Z1536,(R (R Z5114 u26 26) u90 90),Z1536,Z1536⟩,⟨Z2478,Z6013,Z2478,Z2478⟩,⟨Z3221,(R Z6772 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R (R Z6925 u70 70) u104 104),(R u1 Z44 1)⟩,⟨(R u24 Z977 24),(R Z4696 u112 112),Z7611,(R u24 Z977 24)⟩,⟨(R u102 Z1906 102),Z5341,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2777 u38 38),(R Z6228 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3699,(R Z7036 u70 70),(R u79 Z331 79)⟩,⟨(R (R u87 Z1181 87) u95 95),Z4851,Z7735,(R (R u87 Z1181 87) u95 95)⟩,⟨Z2141,(R (R (R Z5568 u26 26) u90 90) u112 112),Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z6572,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3882,Z7162,(R u15 Z519 15)⟩,⟨Z1427,(R (R Z4987 u76 76) u112 112),(R Z7829 u104 104),Z1427⟩,⟨Z2318,(R Z5843 u112 112),Z2318,Z2318⟩,⟨Z3116,Z6699,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z731 15),Z4292,(R (R Z7274 u82 82) u104 104),(R u15 Z731 15)⟩,⟨Z1629,(R Z5183 u112 112),Z1629,Z1629⟩,⟨(R u113 Z2532 113),(R Z6068 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),(R Z6826 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3546,(R Z6972 u70 70),(R u65 Z118 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z4747 u76 76) u112 112),(R Z7649 u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z1983,(R Z5393 u112 112),Z1983,Z1983⟩,⟨Z2797,Z6336,Z2797,Z2797⟩⟩,⟨⟨(R u24 Z369 24),Z3743,Z7074,(R u24 Z369 24)⟩,⟨Z1235,Z4895,(R Z7756 u116 116),Z1235⟩,⟨Z2168,(R (R Z5586 u26 26) u90 90),Z2168,Z2168⟩,⟨(R Z2991 u26 26),(R Z6603 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4034 u112 112),(R Z7193 u82 82),(R Z590 u44 44)⟩,⟨Z1471,(R (R Z5051 u76 76) u112 112),Z1471,Z1471⟩,⟨Z2354,Z5868,Z2354,Z2354⟩,⟨(R u127 Z3162 127),(R Z6725 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4395 u26 26) u90 90),(R Z7292 u82 82),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5205,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6104 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),(R Z6851 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z179,Z3595,(R (R Z6989 u70 70) u116 116),Z179⟩,⟨(R u24 Z1078 24),(R Z4780 u112 112),Z7677,(R u24 Z1078 24)⟩,⟨(R u36 Z2047 36),(R Z5414 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6460,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3773,Z7120,(R u65 Z437 65)⟩,⟨Z1344,(R Z4921 u76 76),(R Z7780 u104 104),Z1344⟩,⟨Z2184,(R Z5649 u112 112),Z2184,Z2184⟩,⟨(R u63 Z3023 63),(R (R Z6635 u44 44) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z669,(R Z4100 u76 76),(R Z7234 u82 82),Z669⟩,⟨Z1502,Z5075,Z1502,Z1502⟩,⟨(R u102 Z2391 102),Z5979,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3200,(R Z6745 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4420 u26 26) u90 90),(R Z7395 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,Z5255,Z1791,Z1791⟩,⟨(R Z2645 u116 116),Z6156,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3320,(R Z6874 u44 44),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3326,(R Z6882 u116 116),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4460,Z7445,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),(R Z5264 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2664 36),Z6167,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3615,(R Z6997 u70 70),(R (R Z192 u76 76) u100 100)⟩,⟨Z1083,Z4786,(R Z7682 u116 116),Z1083⟩,⟨Z2083,(R (R Z5510 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u24 Z2866 24),(R Z6483 u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3814,Z7126,(R u65 Z449 65)⟩,⟨Z1366,(R Z4932 u76 76),(R Z7795 u116 116),Z1366⟩,⟨Z2189,(R Z5702 u112 112),Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R (R Z6644 u104 104) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z682,(R Z4120 u76 76),(R (R Z7241 u82 82) u104 104),Z682⟩,⟨Z1514,Z5086,Z1514,Z1514⟩,⟨Z2401,Z5992,Z2401,Z2401⟩,⟨Z3210,(R Z6753 u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3437,(R (R Z6906 u70 70) u82 82),(R u65 Z30 65)⟩,⟨Z952,Z4640,(R Z7472 u104 104),Z952⟩,⟨(R (R u36 Z1844 36) u44 44),(R (R Z5327 u26 26) u90 90),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2733 113),(R (R Z6208 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3666,(R (R Z7022 u44 44) u70 70),(R Z269 u38 38)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z4821 u26 26) u90 90),(R (R Z7713 u44 44) u104 104),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2119,(R (R Z5537 u26 26) u90 90),Z2119,Z2119⟩,⟨(R u49 Z2917 49),(R Z6551 u44 44),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z503,Z3863,(R Z7149 u116 116),Z503⟩,⟨Z1401,(R (R (R Z4968 u26 26) u76 76) u90 90),(R (R Z7818 u44 44) u104 104),Z1401⟩,⟨Z2271,(R Z5824 u112 112),Z2271,Z2271⟩,⟨(R Z3092 u44 44),(R Z6676 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z716,Z4208,(R (R Z7260 u44 44) u82 82),Z716⟩,⟨(R Z1547 u90 90),(R Z5144 u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2514 49),Z6023,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3226,Z6784,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3498,(R Z6937 u70 70),(R (R Z87 u70 70) u82 82)⟩,⟨(R u24 Z983 24),(R Z4716 u112 112),(R Z7631 u116 116),(R u24 Z983 24)⟩,⟨(R u102 Z1958 102),Z5349,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2783,Z6256,Z2783,Z2783⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3710,(R Z7044 u82 82),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 Z1197 24),Z4858,(R Z7741 u104 104),(R u24 Z1197 24)⟩,⟨Z2146,(R (R Z5574 u26 26) u90 90),Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R Z6584 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z3993 u26 26) u90 90),(R Z7167 u116 116),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5006 u76 76),(R Z7835 u44 44),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2329,(R Z5849 u112 112),Z2329,Z2329⟩,⟨(R Z3122 u116 116),(R Z6708 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z741 15),Z4312,(R Z7279 u82 82),(R u15 Z741 15)⟩,⟨(R (R Z1654 u88 88) u95 95),(R Z5188 u112 112),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u113 Z2538 113),(R Z6080 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R Z6834 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,(R Z6978 u70 70),(R u65 Z130 65)⟩,⟨(R Z1046 u23 23),(R (R Z4754 u26 26) u90 90),(R Z7657 u116 116),(R Z1046 u23 23)⟩,⟨Z2022,Z5400,Z2022,Z2022⟩,⟨(R u63 Z2808 63),Z6416,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z3756,Z7109,(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1273,Z4901,(R Z7762 u44 44),Z1273⟩,⟨Z2173,(R Z5604 u112 112),Z2173,Z2173⟩,⟨Z3003,(R Z6612 u44 44),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z622 15),(R Z4056 u76 76),(R (R Z7199 u82 82) u116 116),(R u15 Z622 15)⟩,⟨Z1481,Z5057,Z1481,Z1481⟩,⟨Z2364,(R Z5886 u82 82),Z2364,Z2364⟩,⟨Z3175,(R Z6730 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4405 u26 26) u90 90) u112 112),(R Z7340 u116 116),(R u15 Z762 15)⟩,⟨(R u102 Z1756 102),(R (R Z5224 u26 26) u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2575 113),Z6132,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3273 63),Z6857,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R Z6891 u70 70),(R u1 Z15 1)⟩,⟨Z887,Z4496,Z7453,Z887⟩,⟨(R u36 Z1819 36),(R Z5288 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2669,(R Z6184 u82 82),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R (R Z7004 u44 44) u70 70),(R u1 Z200 1)⟩,⟨(R u24 Z1088 24),Z4793,(R Z7690 u104 104),(R u24 Z1088 24)⟩,⟨Z2095,(R (R Z5519 u26 26) u90 90),Z2095,Z2095⟩,⟨(R u24 Z2875 24),(R Z6507 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z459,Z3828,Z7131,Z459⟩,⟨Z1375,(R Z4939 u76 76),(R (R Z7800 u104 104) u116 116),Z1375⟩,⟨Z2217,Z5730,Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R Z6652 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z690,Z4164,(R Z7246 u82 82),Z690⟩,⟨(R Z1525 u26 26),(R (R Z5104 u26 26) u90 90),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6000,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,(R (R Z6757 u82 82) u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R (R (R Z6910 u70 70) u82 82) u104 104),(R u1 Z36 1)⟩,⟨Z967,(R Z4660 u112 112),(R Z7571 u104 104),Z967⟩,⟨(R Z1893 u38 38),(R (R Z5333 u26 26) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3683,(R (R Z7027 u44 44) u70 70),(R Z273 u38 38)⟩,⟨(R u87 Z1168 87),(R (R Z4825 u26 26) u90 90),(R Z7717 u104 104),(R u87 Z1168 87)⟩,⟨Z2128,(R (R Z5541 u26 26) u90 90),Z2128,Z2128⟩,⟨(R u49 Z2927 49),(R Z6559 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3873,(R Z7154 u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨Z1411,(R (R (R Z4974 u26 26) u76 76) u90 90),(R Z7822 u104 104),Z1411⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5832 u112 112),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3097 u44 44),(R Z6684 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4260 u26 26) u90 90),(R (R Z7265 u82 82) u104 104),(R Z721 u70 70)⟩,⟨(R Z1552 u90 90),Z5169,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2525 113),(R Z6031 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),(R Z6790 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R (R Z6941 u44 44) u70 70),(R u1 Z100 1)⟩,⟨(R u24 Z988 24),Z4728,(R Z7640 u116 116),(R u24 Z988 24)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),Z5366,(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨Z2790,Z6272,Z2790,Z2790⟩⟩,⟨⟨(R u24 Z356 24),Z3722,(R (R Z7048 u44 44) u82 82),(R u24 Z356 24)⟩,⟨(R u24 Z1201 24),Z4881,(R (R Z7749 u44 44) u104 104),(R u24 Z1201 24)⟩,⟨Z2156,(R (R Z5579 u26 26) u90 90),Z2156,Z2156⟩,⟨Z2976,(R Z6592 u116 116),Z2976,Z2976⟩⟩,⟨⟨Z567,Z4000,Z7172,Z567⟩,⟨Z1454,(R Z5011 u76 76),(R Z7841 u116 116),Z1454⟩,⟨Z2344,(R Z5857 u112 112),Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R (R Z6714 u70 70) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4376 u26 26) u90 90),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u79 Z746 79)⟩,⟨Z1659,(R (R Z5194 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R Z6088 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3258 127),Z6839,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z152,Z3575,(R Z6982 u70 70),Z152⟩,⟨(R u87 Z1053 87),(R Z4764 u112 112),(R Z7667 u104 104),(R u87 Z1053 87)⟩,⟨Z2029,Z5407,Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z6432 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3761,(R Z7113 u44 44),(R u1 Z411 1)⟩,⟨(R Z1282 u90 90),(R Z4908 u76 76),(R Z7767 u116 116),(R Z1282 u90 90)⟩,⟨Z2177,(R Z5628 u112 112),Z2177,Z2177⟩,⟨(R Z3013 u90 90),(R Z6620 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4068 u26 26) u76 76) u90 90),(R Z7227 u82 82),(R u79 Z647 79)⟩,⟨Z1493,Z5066,Z1493,Z1493⟩,⟨(R Z2372 u38 38),(R Z5956 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3189,Z6737,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4409 u26 26) u90 90),(R Z7377 u104 104),(R u15 Z766 15)⟩,⟨(R u36 Z1770 36),(R (R (R Z5231 u26 26) u90 90) u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2598 49),(R Z6143 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3294 127),(R (R Z6864 u44 44) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R (R Z6896 u44 44) u70 70),(R u65 Z21 65)⟩,⟨(R Z938 u23 23),Z4512,(R Z7461 u104 104),(R Z938 u23 23)⟩,⟨(R u36 Z1825 36),Z5295,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2706 49),(R Z6192 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3639,(R Z7012 u70 70),(R u1 Z213 1)⟩,⟨(R u24 Z1092 24),Z4797,(R Z7694 u116 116),(R u24 Z1092 24)⟩,⟨Z2107,(R (R Z5526 u26 26) u90 90),Z2107,Z2107⟩,⟨(R (R Z2906 u104 104) u116 116),Z6536,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z472,Z3847,Z7136,Z472⟩,⟨(R Z1388 u95 95),(R Z4946 u76 76),(R Z7805 u116 116),(R Z1388 u95 95)⟩,⟨Z2225,Z5741,Z2225,Z2225⟩,⟨(R u127 Z3063 127),Z6660,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z694,Z4180,(R (R Z7252 u44 44) u82 82),Z694⟩,⟨Z1530,(R (R (R Z5111 u26 26) u90 90) u112 112),Z1530,Z1530⟩,⟨(R Z2475 u44 44),Z6008,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3218,(R (R Z6761 u82 82) u116 116),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R (R (R Z6914 u70 70) u82 82) u116 116),(R u1 Z41 1)⟩,⟨Z974,Z4684,Z7596,Z974⟩,⟨(R u102 Z1899 102),(R (R Z5337 u26 26) u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2768,(R (R Z6223 u82 82) u116 116),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z315 15),Z3692,(R Z7033 u70 70),(R u15 Z315 15)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z4836,(R Z7726 u44 44),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2134,(R (R Z5564 u26 26) u90 90),Z2134,Z2134⟩,⟨(R u113 Z2940 113),Z6567,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3879,(R Z7158 u44 44),(R u15 Z513 15)⟩,⟨(R Z1416 u26 26),(R (R (R Z4978 u26 26) u76 76) u90 90),(R (R Z7826 u44 44) u104 104),(R Z1416 u26 26)⟩,⟨Z2300,Z5838,Z2300,Z2300⟩,⟨Z3109,(R Z6692 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z727 15),Z4282,(R (R Z7269 u82 82) u116 116),(R u15 Z727 15)⟩,⟨Z1606,Z5176,Z1606,Z1606⟩,⟨(R u113 Z2529 113),(R Z6063 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3238 63),(R Z6822 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R (R Z6964 u70 70) u104 104),(R u65 Z115 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4737 u26 26) u76 76) u90 90),Z7646,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1977,Z5371,Z1977,Z1977⟩,⟨Z2794,Z6292,Z2794,Z2794⟩⟩,⟨⟨Z366,Z3739,(R Z7052 u82 82),Z366⟩,⟨(R u24 (R Z1205 u23 23) 24),Z4888,(R Z7753 u104 104),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2165,(R (R (R Z5583 u26 26) u90 90) u112 112),Z2165,Z2165⟩,⟨(R Z2988 u26 26),Z6599,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z587 u44 44),Z4024,(R (R Z7185 u82 82) u116 116),(R Z587 u44 44)⟩,⟨Z1468,(R (R Z5047 u76 76) u112 112),(R (R Z7847 u44 44) u116 116),Z1468⟩,⟨Z2349,(R Z5864 u112 112),Z2349,Z2349⟩,⟨(R u127 Z3152 127),(R Z6722 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4380 u26 26) u90 90),(R Z7289 u82 82),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5202,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6099 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R Z6845 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3585,(R Z6986 u70 70),(R u36 Z161 36)⟩,⟨Z1074,Z4773,(R Z7671 u104 104),Z1074⟩,⟨Z2038,Z5411,Z2038,Z2038⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6448,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3765,Z7117,(R u1 Z424 1)⟩,⟨Z1287,(R Z4918 u76 76),(R (R Z7777 u44 44) u104 104),Z1287⟩,⟨Z2181,(R Z5643 u112 112),Z2181,Z2181⟩,⟨(R Z3017 u90 90),Z6628,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4080 u76 76),(R (R Z7231 u82 82) u104 104),(R u79 Z658 79)⟩,⟨(R Z1497 u95 95),Z5071,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2381,(R Z5964 u82 82),Z2381,Z2381⟩,⟨Z3196,(R Z6741 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4414 u26 26) u90 90),(R Z7381 u104 104),(R u79 Z787 79)⟩,⟨(R u36 Z1774 36),Z5239,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2634 113),(R Z6151 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R Z3316 u112 112),(R Z6868 u104 104),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R Z6900 u70 70),(R u65 Z25 65)⟩,⟨(R u87 Z948 87),Z4632,Z7467,(R u87 Z948 87)⟩,⟨(R u36 Z1834 36),(R Z5307 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2719 49),(R Z6200 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3656,(R (R Z7018 u70 70) u104 104),(R Z244 u70 70)⟩,⟨Z1096,(R (R Z4815 u26 26) u90 90),(R Z7702 u116 116),Z1096⟩,⟨Z2112,(R (R Z5531 u26 26) u90 90),Z2112,Z2112⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6543 u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z483 u26 26),Z3858,(R Z7140 u44 44),(R Z483 u26 26)⟩,⟨(R Z1393 u95 95),(R Z4950 u76 76),(R Z7811 u44 44),(R Z1393 u95 95)⟩,⟨Z2237,Z5750,Z2237,Z2237⟩,⟨Z3075,Z6668,Z3075,Z3075⟩⟩,⟨⟨Z703,(R (R Z4197 u26 26) u90 90),(R Z7256 u82 82),Z703⟩,⟨Z1540,(R Z5123 u112 112),Z1540,Z1540⟩,⟨(R Z2479 u44 44),Z6015,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3222,(R Z6776 u116 116),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R (R Z6929 u70 70) u116 116),(R u1 Z45 1)⟩,⟨Z979,Z4700,(R Z7612 u104 104),Z979⟩,⟨Z1911,Z5344,Z1911,Z1911⟩,⟨(R Z2778 u38 38),(R Z6231 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3701,(R Z7038 u82 82),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 Z1193 24),Z4852,(R Z7736 u44 44),(R u24 Z1193 24)⟩,⟨Z2142,(R (R Z5569 u26 26) u90 90),Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R Z6575 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3883,(R Z7163 u44 44),(R u15 Z525 15)⟩,⟨Z1429,(R Z4988 u76 76),(R (R Z7830 u104 104) u116 116),Z1429⟩,⟨Z2319,Z5845,Z2319,Z2319⟩,⟨(R Z3118 u116 116),Z6700,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z732 15),Z4296,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u15 Z732 15)⟩,⟨Z1644,Z5184,Z1644,Z1644⟩,⟨(R u113 Z2533 113),(R Z6071 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),Z6827,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3547,(R Z6973 u70 70),(R u65 Z126 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4749 u76 76),Z7650,(R (R Z1021 u88 88) u116 116)⟩,⟨Z2001,Z5394,Z2001,Z2001⟩,⟨(R u102 Z2798 102),(R Z6340 u116 116),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u24 Z372 24),Z3745,(R Z7075 u104 104),(R u24 Z372 24)⟩,⟨Z1247,Z4897,Z7758,Z1247⟩,⟨Z2169,(R Z5594 u112 112),Z2169,Z2169⟩,⟨Z2992,(R Z6604 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z591 u44 44),(R Z4036 u112 112),(R Z7194 u82 82),(R Z591 u44 44)⟩,⟨Z1473,(R (R Z5052 u76 76) u112 112),Z1473,Z1473⟩,⟨Z2355,(R Z5869 u112 112),Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R (R Z6726 u44 44) u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z758,(R (R Z4396 u26 26) u90 90),Z7297,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5206,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),Z6112,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3269 63),Z6852,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3596,(R Z6990 u70 70),(R Z188 u76 76)⟩,⟨(R u24 Z1079 24),Z4781,(R Z7678 u44 44),(R u24 Z1079 24)⟩,⟨(R u36 Z2048 36),Z5415,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2859,(R Z6465 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z3774,(R Z7121 u104 104),(R u65 Z440 65)⟩,⟨Z1345,(R (R (R Z4923 u26 26) u76 76) u90 90),(R Z7781 u104 104),Z1345⟩,⟨Z2185,Z5650,Z2185,Z2185⟩,⟨(R u63 Z3024 63),(R (R Z6636 u44 44) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z671,(R Z4104 u76 76),(R (R Z7235 u82 82) u116 116),Z671⟩,⟨Z1503,Z5077,Z1503,Z1503⟩,⟨(R u102 Z2392 102),Z5980,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3201,Z6747,Z3201,Z3201⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4428,(R Z7429 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,Z5257,Z1808,Z1808⟩,⟨(R u36 Z2653 36),(R Z6159 u116 116),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3322,(R (R Z6875 u44 44) u116 116),Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36276 ok36276)
