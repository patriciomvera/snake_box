import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s34729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 1062957276547874872) (lf 57349)) (node (lf 1564823) (lf 963865983540641816) (lf 1564823) (lf 1564823)) (node (lf 180325276237832) (lf 8265069192104676802624) (lf 180325276237832) (lf 180325276237832)) (node (lf 7986798631) (lf 8117396129536604045320) (lf 7986798631) (lf 7986798631))) (node (node (lf 92368641532036) (lf 3482023) (lf 92368641532036) (lf 92368641532036)) (node (lf 31339370061833) (lf 119857237147676) (lf 31339370061833) (lf 31339370061833)) (node (lf 6510223377) (lf 936823495659749384) (lf 6510223377) (lf 6510223377)) (node (lf 7718199347) (lf 81367081975828) (lf 7718199347) (lf 7718199347))) (node (node (lf 114909770817673) (lf 14362894422) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213631667) (lf 8265006128515753967656) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 105015977410608) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 114354578391076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537361555) (lf 7895990169053459496976) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 12214730806) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 630578717038575624) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293449) (lf 1098976173398310960) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3342667) (lf 990899682778251324) (lf 1597579)) (node (lf 12953329821) (lf 1008906378532012056) (lf 12953329821) (lf 12953329821)) (node (lf 51132727140427) (lf 981901273039798348) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742763) (lf 7674755336560062316552) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15771984011) (lf 7896161312436369653788) (lf 15771984011) (lf 15771984011)) (node (lf 102158438020456222074355730) (lf 107761535541260) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1675407238955302996) (lf 1062930883168043028) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 14161191059) (lf 105564055633984) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 9298113868637915480104) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549291054145634328) (lf 1098983324385181746) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 139104127525053) (lf 990895278289027108) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129237020685) (lf 864770298393133072) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 138551351017536) (lf 516151) (lf 516151)) (node (lf 778331) (lf 7674512142180183867400) (lf 778331) (lf 778331)) (node (lf 3391773) (lf 115461874925616) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882786900221427845) (lf 3293529) (lf 1098989372907094090) (lf 882786900221427845)) (node (lf 1315106069256880132) (lf 1008919572671741976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405666967755) (lf 9298113889528636407886) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749317144652) (lf 107761535057932) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 702640716170477700) (lf 1335320) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 61026184060967) (lf 7084333443002902364200) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 945837291984273428) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 7453331363877431509012) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 1008926174237950042) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511056563710617518104) (lf 138550143057966) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 138003407855771) (lf 111063828521034) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 1062940778772693030) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 954842293356625936) (lf 121506840682645) (lf 121506840682645)) (node (lf 9445602264933595545760) (lf 138552693194836) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 843877) (lf 747672308155727880) (lf 843877) (lf 843877)) (node (lf 3424553) (lf 1098999263142838320) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 9003002014245277368400) (lf 13355901063)) (node (lf 127005875364007) (lf 7822176177757792567324) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412365) (lf 9298167937122211463254) (lf 53331750412365) (lf 53331750412365)) (node (lf 1076488969238724782) (lf 882808890453360652) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7600842263877932630150) (lf 864783498371137576) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737416622097) (lf 7084369471799921393704) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470319253) (lf 134148203995172) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980599003) (lf 9003001981259928535060) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 7084252365015470014480) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 7822347324439237607470) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605853) (lf 936859779543466058) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105597) (lf 1062942977795948586) (lf 2105597) (lf 2105597))) (node (node (lf 778273) (lf 1134992876326060056) (lf 778273) (lf 778273)) (node (lf 5839118407) (lf 864793388137316410) (lf 5839118407) (lf 5839118407)) (node (lf 1925283) (lf 945830694041813000) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 8117477217419641045042) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3227975) (lf 7674755362948341383224) (lf 155655)) (node (lf 1318945) (lf 12482723864) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 8265096213702441074752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892551) (lf 7674692286165279014920) (lf 1892551) (lf 1892551))) (node (node (lf 2885804043) (lf 3277173) (lf 2885804043) (lf 2885804043)) (node (lf 11342766217) (lf 7084369465202851627036) (lf 11342766217) (lf 11342766217)) (node (lf 15034097870) (lf 1062924286098661384) (lf 15034097870) (lf 15034097870)) (node (lf 16443662515) (lf 936830091722522644) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155233932) (lf 917571) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1089973376620322978) (lf 954855485617045544) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553853078) (lf 114362027737136) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067245757) (lf 107764085309476) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627475) (lf 100065222246416) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 113262180548666) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218709) (lf 6936606350433440595976) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326221) (lf 936849882931986480) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3408207) (lf 7748569363040101335100) (lf 872488965)) (node (lf 15101075617) (lf 1008911876090232856) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688525) (lf 981902372551442508) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726091) (lf 9002947931467330224136) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887580933094851559428) (lf 734172510832263184) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906349227) (lf 9298113862040845713436) (lf 15906349227) (lf 15906349227)) (node (lf 133605361361107) (lf 945832893937762316) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549861) (lf 7453286327881157722132) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 116561319460940) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 9298140890235679752232) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 107764958855228) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513899808129212) (lf 120959433146404) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280084) (lf 864770300809052176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 14630469708) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 765686706262540296) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 936857579513495600) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 1098992671441977424) (lf 4764803079)) (node (lf 56628540203047) (lf 1135023662652096536) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967695) (lf 981897975981359182) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554371817700) (lf 107761535156236) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301739535) (lf 10939662360) (lf 5301739535) (lf 5301739535)) (node (lf 91277957943850287122137102) (lf 783718701655769128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045651) (lf 105014500835364) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577896633) (lf 891820488291565588) (lf 16577896633) (lf 16577896633))) (node (node (lf 116558702747794) (lf 138549404860528) (lf 116558702747794) (lf 116558702747794)) (node (lf 12953526455) (lf 837765193303277614) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 115461875032146) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 8707664934791293583398) (lf 2056383) (lf 2056383))) (node (node (lf 103914386137229) (lf 9298122862643030704144) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 123159932829786) (lf 614467) (lf 614467)) (node (lf 942183) (lf 7453232278088559411208) (lf 942183) (lf 942183)) (node (lf 3260715) (lf 882808893003497522) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666230281) (lf 3228003) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 756690506821730332) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7583965263) (lf 13154902111) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323242064) (lf 936856484028481548) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 44533509398541) (lf 11677319203) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446953) (lf 8043600163634562908200) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 107764958674982) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250203) (lf 107763279904804) (lf 16846250203) (lf 16846250203))) (node (node (lf 963870385950048390) (lf 7084306408210998558736) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 954858786031042606) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057741) (lf 1098989367538212938) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105537) (lf 9002812842170206535722) (lf 2105537) (lf 2105537))) (node (node (lf 778255) (lf 92364077334552) (lf 778255) (lf 778255)) (node (lf 98531217821735768159698950) (lf 102262098198586) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 6789203534629336137736) (lf 1876069) (lf 1876069)) (node (lf 3309881) (lf 9002947954557074407474) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 9002947957855609290808) (lf 1138821)) (node (lf 6509830173) (lf 14227767320) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 9298140903429819285568) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 891820487486259208) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380318601250) (lf 9298023790048298139676) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 123159329751184) (lf 1099000913752653832) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 882796796362145812) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 927841589735833654) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1134999473396219944) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 120952655151152) (lf 5839167513) (lf 5839167513)) (node (lf 141304224719085) (lf 1098976173398310948) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698373275) (lf 113259361976336) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 138550948364346) (lf 12953559197) (lf 12953559197)) (node (lf 1135030266232520916) (lf 6124985639985762959368) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3522833) (lf 107764756480048) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 909835989533933638) (lf 2483134469)) (node (lf 352291) (lf 116553870311448) (lf 352291) (lf 352291)) (node (lf 59928820162573) (lf 1008926169741606988) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250187) (lf 666609713886167052) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887797112474236461060) (lf 9664225296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15839232170) (lf 9298122869240100470812) (lf 15839232170) (lf 15839232170)) (node (lf 120410953375891) (lf 81370236092436) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 882806691966943252) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944596496403) (lf 138549404860492) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925142) (lf 100067235512366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 936852082962071612) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 765703199339659302) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 981863889644388368) (lf 86322065875085) (lf 86322065875085)) (node (lf 35737953509409) (lf 116562057658446) (lf 35737953509409) (lf 35737953509409)) (node (lf 106390194929471084095471648) (lf 846751500763168776) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178789) (lf 1062960569982206000) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79187223900077411688054791) (lf 3277149) (lf 1062970471492714588) (lf 79187223900077411688054791)) (node (lf 88859811120685952419553314) (lf 1135024762163740696) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405532684431) (lf 8265123246295321624660) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 990868890009862156) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 837759151358033948) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 105564391079976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820693) (lf 105015708942372) (lf 6241820693) (lf 6241820693)) (node (lf 2007225) (lf 990899680093896724) (lf 2007225) (lf 2007225))) (node (node (lf 1237015) (lf 9663873040) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7822284274044454305838) (lf 1531963) (lf 1531963)) (node (lf 53332555817037) (lf 129755526299743) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958079) (lf 7674692302657953431590) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 1134986279256981520) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1663171) (lf 138553498501216) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 765686706665242632) (lf 1925349) (lf 1925349)) (node (lf 3506479) (lf 945863685833375794) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79790579942186610048679940) (lf 3178861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 8264925057125391384604) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434513) (lf 860278797419986952) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323012656) (lf 1098986070614114316) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072136) (lf 864786790463569966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11216124835161333678120) (lf 837761894768394280) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1098995421161226388) (lf 1098983323579875366) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072701) (lf 1062940778772611108) (lf 2072701) (lf 2072701))) (node (node (lf 1677893641) (lf 8264898028930557345808) (lf 1677893641) (lf 1677893641)) (node (lf 7010609527555859234970) (lf 102266795671606) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51132995575837) (lf 1098992666073096272) (lf 51132995575837) (lf 51132995575837)) (node (lf 3219847) (lf 7674692304856976687146) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 981877083783626776) (lf 1319055) (lf 1319055)) (node (lf 963883583311200390) (lf 927847081589702720) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941733) (lf 7748434226463977652232) (lf 1941733) (lf 1941733)) (node (lf 3522875) (lf 7305757431078695960632) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 9003074058645175894072) (lf 1204359)) (node (lf 4362346513) (lf 917528) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 963883575726948428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1876137) (lf 1098986070345678856) (lf 1876137) (lf 1876137))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 1008892084881031196) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020456222141603906) (lf 105012756086796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1675407238955417700) (lf 107762072027156) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5570453523) (lf 102265520750650) (lf 5570453523) (lf 5570453523)) (node (lf 93694038668630720082395158) (lf 7896161319033439420456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794709) (lf 107764085678130) (lf 794709) (lf 794709)) (node (lf 141304224522429) (lf 936849882931986468) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51129237069845) (lf 123154966773776) (lf 51129237069845) (lf 51129237069845)) (node (lf 1135012671898730652) (lf 117660629778496) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1135028616763703452) (lf 6936642379230459625480) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326229) (lf 1098981670956531760) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3293523) (lf 936859786321461322) (lf 13221568645)) (node (lf 1466531) (lf 7516815384) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 1135030259721961548) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 7674512144379207122956) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720901) (lf 954852740864573456) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 107764958527508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 8117396136133673811988) (lf 2023639) (lf 2023639))) (node (node (lf 10182981046451145187346) (lf 1135020366734786638) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953558569) (lf 116559910174766) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733373595) (lf 108864806051910) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 891803990382477350) (lf 909407) (lf 909407))) (node (node (lf 121506572230797) (lf 8265069165716397735952) (lf 121506572230797) (lf 121506572230797)) (node (lf 96718788228421268019740704) (lf 117661971955796) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1013431976714698912) (lf 936823494652755976) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309861) (lf 1062963868517138480) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 9002947965552190685254) (lf 13355786375)) (node (lf 127005338443943) (lf 6420223628153316507676) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125265038) (lf 8265123247394833252438) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943791) (lf 9002812825677532119052) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 1008895937198424092) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 119858042454056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206611) (lf 111057050353700) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615675) (lf 7674755343157132083220) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 1008885487810838544) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 927837185985052718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 1004417079401119814) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 107763548422186) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414155484147122316) (lf 85767007469592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125357547602052) (lf 9298023804341949300790) (lf 125357547602052) (lf 125357547602052)) (node (lf 1925351) (lf 846751500763267080) (lf 1925351) (lf 1925351)) (node (lf 3227955) (lf 8117459203021131530290) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 79174032212100) (lf 79174032212100)) (node (lf 31338833174537) (lf 105563585773596) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192781) (lf 122608700948488) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679219) (lf 9002947933666353479692) (lf 7852679219) (lf 7852679219))) (node (node (lf 114908697059465) (lf 12483584058) (lf 114908697059465) (lf 114908697059465)) (node (lf 63225878470707) (lf 7600923341861002149928) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839151175) (lf 990885382885965866) (lf 5839151175) (lf 5839151175)) (node (lf 68727329235005) (lf 97859890708516) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269787) (lf 6715398548333900709904) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 116560447045686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105180088500219139439820828) (lf 1062970465587028060) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3318163) (lf 846774590507466800) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 11677319192) (lf 1269903) (lf 1269903)) (node (lf 663623) (lf 1008911876090331200) (lf 663623) (lf 663623)) (node (lf 15906676933) (lf 882806691161636872) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 909834889216999480) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 1098986073566904376) (lf 90117)) (node (lf 1564815) (lf 1008901980485435416) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 927847083871420480) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 8707691939896383438856) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 10920724719606218145800) (lf 123155772080156) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7583965201) (lf 1004417075240370184) (lf 7583965201) (lf 7583965201)) (node (lf 16577896691) (lf 828743699055018004) (lf 16577896691) (lf 16577896691))) (node (node (lf 720655664502898824) (lf 14631067738) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945163411) (lf 864783494948585512) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951430) (lf 13154902064) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792886373586534460) (lf 120952453464100) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361547) (lf 8264925050528321617936) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 138550679928886) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766869) (lf 630578717843881992) (lf 139103053766869) (lf 139103053766869)) (node (lf 3178765) (lf 846777889042399280) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3391821) (lf 1062957276816310332) (lf 1335443)) (node (lf 15100813469) (lf 102259682131992) (lf 15100813469) (lf 15100813469)) (node (lf 59928820162635) (lf 1008922871206674508) (lf 59928820162635) (lf 59928820162635)) (node (lf 7181262891) (lf 9002920909869565952008) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 102816082649227) (lf 8043735265026314502172) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953392339) (lf 891789698409218060) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549875) (lf 1098959680723877908) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8265105207707556298792) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 107764958822456) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 108864805060644) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569877) (lf 7822284257551779889168) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 13825065036) (lf 516143) (lf 516143)) (node (lf 778327) (lf 8117233999950018412552) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 120959433146416) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3359067) (lf 945870284111102032) (lf 1105927)) (node (lf 1368103) (lf 113257214492696) (lf 1368103) (lf 1368103)) (node (lf 114912858300559) (lf 8043744299713359953998) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788191944845590604) (lf 936825693676011532) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1171471) (lf 1597464) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 783718699239850024) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241820755) (lf 990873288258060308) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 7674692292762348781588) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 1008926176385433690) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405154423445192728) (lf 7084369475098456277038) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 9224371956933029675210) (lf 114362364190800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 1098969576328527910) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638221) (lf 9298113855443775946768) (lf 103914654638221) (lf 103914654638221)) (node (lf 1153027620231151776) (lf 119861129461846) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876645) (lf 6567788562548890320904) (lf 876645) (lf 876645)) (node (lf 3162411) (lf 1099008059235991600) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 7895963154052764991516) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62127843434573) (lf 1008926170815397978) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 7674692288364302270476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187857) (lf 92369916100648) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 819747496258879528) (lf 62126769446959) (lf 62126769446959)) (node (lf 134705007206597) (lf 105014500917286) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980598971) (lf 9003074038853966594068) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 702640711807500304) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 927837188266770478) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555767885) (lf 945866978798223434) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050849) (lf 1098971775351783466) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 783718697226534936) (lf 221199) (lf 221199)) (node (lf 5302181895) (lf 9298023806540972556346) (lf 5302181895) (lf 5302181895)) (node (lf 1990851) (lf 990866690986606600) (lf 1990851) (lf 1990851)) (node (lf 3522871) (lf 9002920932959310135346) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 9002920936257845018680) (lf 155659)) (node (lf 2214830105) (lf 12885426200) (lf 2214830105) (lf 2214830105)) (node (lf 99740291179273090748661770) (lf 954868681635692608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892519) (lf 8117414143935113560072) (lf 1892519) (lf 1892519))) (node (node (lf 2885902347) (lf 3309941) (lf 2885902347) (lf 2885902347)) (node (lf 12416524425) (lf 864776895462899740) (lf 12416524425) (lf 12416524425)) (node (lf 123159329751184) (lf 1098953083654234120) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880275) (lf 990873288056274964) (lf 16577880275) (lf 16577880275))) (node (node (lf 936836693155233928) (lf 16912769148) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1089971177395601554) (lf 981877083783921704) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 115461539381296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067180253) (lf 891810587452260388) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698111123) (lf 102264245534736) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 116560715481146) (lf 12685107357) (lf 12685107357)) (node (lf 123709890928797) (lf 882782501905465352) (lf 123709890928797) (lf 123709890928797)) (node (lf 3375377) (lf 945857082320945200) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 8117504244514963456060) (lf 1409359877)) (node (lf 1008911880453062800) (lf 105560632983576) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59928551710733) (lf 1008923970718318668) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 9003001974662858768392) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797105876965343236) (lf 756694357259911184) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15906201741) (lf 8043744272225569259548) (lf 15906201741) (lf 15906201741)) (node (lf 120410819158163) (lf 990868890211549196) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549845) (lf 7674647256766074994708) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161436819) (lf 117653516156963) (lf 14161436819) (lf 14161436819)) (node (lf 135801968320663) (lf 1008898683024703528) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626072694859) (lf 107764756766780) (lf 67626072694859) (lf 67626072694859)) (node (lf 9335178535360133824700) (lf 129755526299684) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280076) (lf 9298023783451228373008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 15033172044) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 74770012209160) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 1098987168514752560) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 990907379896516690) (lf 2617368583)) (node (lf 56628003266567) (lf 981902372551442456) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405532717255) (lf 1008919573745631310) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 909804095509233676) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 756694358065217564) (lf 3154239495) (lf 3154239495)) (node (lf 96218744414351) (lf 9297942731852075089960) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 93464864047140) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023609) (lf 909834886801080340) (lf 2023609) (lf 2023609))) (node (node (lf 116558232961156) (lf 702640708586242064) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416639145) (lf 837765195719196718) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 120959433957468) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 9002812839971183280166) (lf 2023663) (lf 2023663))) (node (node (lf 121506572181645) (lf 8265123208911926280208) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 14630649946) (lf 680003) (lf 680003)) (node (lf 942187) (lf 7674593206973476683784) (lf 942187) (lf 942187)) (node (lf 3309867) (lf 891820490304831538) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1677860873) (lf 3260771) (lf 1677860873) (lf 1677860873)) (node (lf 8486322024707295297670) (lf 9297915703657241051164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465169) (lf 630578720997998600) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323242032) (lf 945863683283238924) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 82208726765350394861289480) (lf 11678277678) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62125695639569) (lf 819747498674798632) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098999269653364932) (lf 107763280371750) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846250171) (lf 891803990382395428) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910037) (lf 756683907336044560) (lf 1677910037) (lf 1677910037)) (node (lf 138001260109995) (lf 963865985285799982) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555702301) (lf 945870277333106768) (lf 53332555702301) (lf 53332555702301)) (node (lf 17248821441) (lf 882806693443338282) (lf 17248821441) (lf 17248821441))) (node (node (lf 86441664369572614215221262) (lf 927833887449874456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 981886980865081402) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 882803392626704392) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 9003001997752602951730) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 9002956965054864048184) (lf 1204357)) (node (lf 2214797329) (lf 14362001432) (lf 2214797329) (lf 2214797329)) (node (lf 120410416439435) (lf 1008911877164236864) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781927) (lf 909834885995773960) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 954848888547278876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15034097808) (lf 666609717040283660) (lf 15034097808) (lf 15034097808)) (node (lf 16309182643) (lf 765693303735009300) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 1008906383028650038) (lf 1812111379) (lf 1812111379)) (node (lf 31339772796967) (lf 8043708250025619996712) (lf 31339772796967) (lf 31339772796967)) (node (lf 794711) (lf 134153237332016) (lf 794711) (lf 794711)) (node (lf 141304224719037) (lf 107764488011812) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8043618171440365453450) (lf 116557896908816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 12885524544) (lf 16980123837) (lf 16980123837)) (node (lf 1008927827197329564) (lf 666607514862911496) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178773) (lf 936852081955274800) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 936857587298205766) (lf 2483200005)) (node (lf 417827) (lf 117653516156952) (lf 417827) (lf 417827)) (node (lf 59929625468941) (lf 119854284357708) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250155) (lf 6789068428839538032652) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720907) (lf 864780748316999696) (lf 86321394720907) (lf 86321394720907)) (node (lf 15839084684) (lf 8265123215508996046876) (lf 15839084684) (lf 15839084684)) (node (lf 133605092909203) (lf 860278798225293332) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 7305739396888977145876) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496389) (lf 981897979403911246) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 102266258800686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 990896933999181884) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 828753594659766310) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 1008885487811264528) (lf 103914386186389) (lf 103914386186389)) (node (lf 96716463925156082222497824) (lf 117661569302606) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 141302345474257) (lf 107761266622472) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195173) (lf 1098989367538040880) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3293533) (lf 1098999268511744092) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 1008926169741606936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297862) (lf 9298140914424935563348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927727) (lf 1062926485121531916) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745239183) (lf 864780749122306076) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260774) (lf 11274911784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852433429) (lf 103360468844580) (lf 7852433429) (lf 7852433429)) (node (lf 2105529) (lf 1062957274131955732) (lf 2105529) (lf 2105529))) (node (node (lf 1677910035) (lf 864770297587499024) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 7896071250339426730030) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 134153573490804) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 936856485773312038) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 756690501989793816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 16912449648) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 9002776794681489833992) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 990899682107162674) (lf 3244337) (lf 3244337)))) (node (node (node (lf 92918464454791) (lf 3244397) (lf 92918464454791) (lf 92918464454791)) (node (lf 22542605918217) (lf 783712104586002460) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223437) (lf 105012487651336) (lf 6510223437) (lf 6510223437)) (node (lf 13577380161132188794928) (lf 7748569336651822268428) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849055752) (lf 1008901984982138926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11216124826914795094032) (lf 8264979106917989695528) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002017000365523092) (lf 107764958707754) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926889558125) (lf 93461709930532) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3825410069) (lf 756683909751963664) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 105565330604086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 990907373118521426) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260675) (lf 8117414162626811232298) (lf 3260675) (lf 3260675))) (node (node (lf 1564833) (lf 1008898681950502936) (lf 1564833) (lf 1564833)) (node (lf 1035941177349128326) (lf 954868679756578880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007269) (lf 8117369107938839773192) (lf 2007269) (lf 2007269)) (node (lf 3178813) (lf 7674692312553558081592) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335431) (lf 3244363) (lf 891820490975920188) (lf 1335431)) (node (lf 6509830161) (lf 16912449560) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 1008919572671742028) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15436906664) (lf 7453376393276635529224) (lf 15436906664) (lf 15436906664))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 15772016811) (lf 85769423781916) (lf 15772016811) (lf 15772016811)) (node (lf 102157552558725185994768402) (lf 76972189679628) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1675407238955417684) (lf 936830091722620948) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 10134659219) (lf 927843788759089210) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 8043735271623384268840) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510256153) (lf 122608701292594) (lf 6510256153) (lf 6510256153)) (node (lf 139104664527069) (lf 990893079265738788) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143888187405) (lf 9664593936) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 119859653066816) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471708) (lf 882786899952041992) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3408153) (lf 108864805060656) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 945866985576218698) (lf 10000375941)) (node (lf 1315073083908046852) (lf 138546787221528) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 100949364644900102929465358) (lf 138546787516492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930661) (lf 9002677717688710758412) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940485) (lf 954870333050617872) (lf 9731940485) (lf 9731940485)) (node (lf 26941189349415) (lf 95668786282536) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929188018558074372242) (lf 107762072412180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023607) (lf 8707691946493453205524) (lf 2023607) (lf 2023607))) (node (node (lf 10182981044251920580612) (lf 1008922875703066708) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558553) (lf 119858445107246) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139035) (lf 108864805265478) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138689183988937637950) (lf 936839987327270950) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730843) (lf 927820695592353808) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557171361) (lf 119860995244116) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564941984) (lf 990866690986508296) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326245) (lf 1098992666072973360) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 8117513262709334491216) (lf 11208351879)) (node (lf 100616656707719) (lf 92369446043676) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092016033906830) (lf 981902374027870294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 882806691430072332) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 89620667564060) (lf 11745222791) (lf 11745222791)) (node (lf 35737416622121) (lf 123156577386536) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785941) (lf 114355585286180) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255135803) (lf 9002920916466635718676) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838659591) (lf 79172353589264) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124558541550600218) (lf 954858784151928878) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 990900776048754758) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969249) (lf 909820588183650346) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615890572) (lf 954848888546885656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 100063074943030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 107761266720776) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 9002902918560800620594) (lf 3277107) (lf 3277107)))) (node (node (node (lf 756683911430455428) (lf 3375473) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339370061861) (lf 10469605404) (lf 31339370061861) (lf 31339370061861)) (node (lf 53331750395921) (lf 891787499385962504) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896979) (lf 8707854071681992327180) (lf 7986896979) (lf 7986896979))) (node (node (lf 88520417976457) (lf 12886237248) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920813158002606098) (lf 7822284270745919422504) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 5839151127) (lf 1098971775352168490) (lf 5839151127) (lf 5839151127)) (node (lf 68726792364093) (lf 101158828245028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 7084333429808762830864) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 117659958689846) (lf 1548349) (lf 1548349)) (node (lf 105181121531399715726983196) (lf 1098999263142862940) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3326211) (lf 107764085309488) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 864786790262095896) (lf 1564827) (lf 1564827)) (node (lf 5436399625) (lf 105560633081920) (lf 5436399625) (lf 5436399625)) (node (lf 16443547845) (lf 7453313342881852227592) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 936856486981271608) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7674737348549831868472) (lf 155653)) (node (lf 1826959) (lf 95665028186136) (lf 1826959) (lf 1826959)) (node (lf 50033081294923) (lf 9298086860234290741312) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958119) (lf 9002839845076273135624) (lf 1958119) (lf 1958119))) (node (node (lf 2885787659) (lf 3539313) (lf 2885787659) (lf 2885787659)) (node (lf 101716168335497) (lf 10469900316) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192721) (lf 945830694914506760) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 846758097832935444) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674566190327676371080) (lf 15033720928) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133603213598867) (lf 9298023796645367906344) (lf 133603213598867) (lf 133603213598867)) (node (lf 999917328870719638) (lf 13154115632) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067245805) (lf 129749620228132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550643867) (lf 783705507516235792) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 105565599039546) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 121510733455517) (lf 6567671468958578475016) (lf 121510733455517) (lf 121510733455517)) (node (lf 3244301) (lf 107764488011824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 1098986073835339836) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 105558217064472) (lf 12953329809) (lf 12953329809)) (node (lf 44535388921869) (lf 116555749425228) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 7748569334452799012872) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3506559) (lf 15944059559947) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 8265096193911231774748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 909804096918732812) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662549) (lf 882803393432010772) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161207443) (lf 105564055928896) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9298122875837170237480) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 107764488331320) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 111063828348964) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569869) (lf 7896071233846752313360) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 14227767372) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 9002677715489687502856) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 129755526299696) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 990906280384888912) (lf 1543577607)) (node (lf 30239724216359) (lf 1008922871206674456) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405666967751) (lf 8265105228598277226574) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484331) (lf 6567788564747913576460) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973575) (lf 105564055535640) (lf 1140973575) (lf 1140973575)) (node (lf 61026049810471) (lf 7822203205952626606120) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433491) (lf 1062930883168428052) (lf 7852433491) (lf 7852433491)) (node (lf 16577650871) (lf 8117414150532183326740) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 119857707090010) (lf 85771907383428) (lf 85771907383428)) (node (lf 1405158271937216536) (lf 819750794793762862) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 8191345281055680184474) (lf 114362363404368) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 6936777503711955402790) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 8043744265628499492880) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231119008) (lf 123159664394326) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942181) (lf 6789149491433807593480) (lf 942181) (lf 942181)) (node (lf 3195179) (lf 882806693980209202) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486322024707362447522) (lf 8043537106642709839900) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523155985) (lf 9298167939321234718810) (lf 44535523155985) (lf 44535523155985)) (node (lf 70926084186161) (lf 891820487754694668) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 26939175837705) (lf 1008898686447255592) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695688721) (lf 7600878305864728363048) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510330671253) (lf 860285396503117862) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315739) (lf 91262686642212) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 6420223621556246741008) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 7896161322331974303790) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057749) (lf 990902975072010314) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050817) (lf 6936777505910978658346) (lf 17249050817) (lf 17249050817))) (node (node (lf 778267) (lf 11274616856) (lf 778267) (lf 778267)) (node (lf 6912925767) (lf 954865381221695546) (lf 6912925767) (lf 6912925767)) (node (lf 1990819) (lf 1062924286098276360) (lf 1990819) (lf 1990819)) (node (lf 3211577) (lf 7748569357542543196210) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 7748569360841078079544) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 622616) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 8265105220901695832128) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911047) (lf 8707709954294892953608) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3342709) (lf 5033517067) (lf 5033517067)) (node (lf 101166412513416) (lf 8265006121918684200988) (lf 101166412513416) (lf 101166412513416)) (node (lf 14027440272) (lf 1098983321566609416) (lf 14027440272) (lf 14027440272)) (node (lf 16577880243) (lf 1098959680723779604) (lf 16577880243) (lf 16577880243))) (node (node (lf 936836693155217544) (lf 864791194952532022) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1089973376418857106) (lf 1008898681950797864) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510272597) (lf 115455096930352) (lf 6510272597) (lf 6510272597)) (node (lf 139105067180221) (lf 909824986230177828) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550627467) (lf 105562780467216) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 123157785346106) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 7674476113383164837896) (lf 139103322218653) (lf 139103322218653)) (node (lf 3457297) (lf 990893079265738800) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 9002947960054632546364) (lf 2483101701)) (node (lf 303139) (lf 1135012667535654936) (lf 303139) (lf 303139)) (node (lf 59929625501773) (lf 117655261069388) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943819) (lf 9003074032256896827400) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797112474236461066) (lf 9663963152) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 15906349197) (lf 8265105201110486532124) (lf 15906349197) (lf 15906349197)) (node (lf 133604958691475) (lf 1062926485121916940) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443547861) (lf 9002812830075578630164) (lf 16443547861) (lf 16443547861))) (node (node (lf 7748434236364146507923) (lf 123156241842252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9298167911833444024360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 909830485197799484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872510601273245884) (lf 134153572876324) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663780156267462668) (lf 927820693310636048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 917580) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 801715503818375176) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 936859778536783920) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3178845) (lf 1062964973934575698) (lf 2617434119)) (node (lf 56628540137479) (lf 1008923970718318616) (lf 56628540137479) (lf 56628540137479)) (node (lf 113813078204559) (lf 8043744303011894837332) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 936825693676109836) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 10940022812) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 100066832859176) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 12818186276) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105589) (lf 936856484565352468) (lf 2105589) (lf 2105589))) (node (node (lf 954848892909928580) (lf 756683904919994384) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526441) (lf 864786791067549742) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 120959433171036) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 882806693174902822) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 981863891120898064) (lf 121508719730837) (lf 121508719730837)) (node (lf 1614019) (lf 138553095848026) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 8117315064743311228936) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326251) (lf 909834888814346290) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2751602697) (lf 3309923) (lf 2751602697) (lf 2751602697)) (node (lf 1384489) (lf 95667980976156) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 105012487553032) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 990899679557025804) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 82209907429028706310520840) (lf 11677491246) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 62126769446929) (lf 9297978760649094119464) (lf 62126769446929) (lf 62126769446929)) (node (lf 990909030104334484) (lf 945860936248999974) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846119099) (lf 936839987327189028) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214797333) (lf 7822176171160722800656) (lf 2214797333) (lf 2214797333)) (node (lf 138001260109979) (lf 1008901981559586862) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057693) (lf 990906273606893648) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 9002839863767970807850) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 954855485616750616) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 1008908578629353530) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693605) (lf 7305712368694143107080) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 9003074055346641010738) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 8707854095871248138296) (lf 1335429)) (node (lf 4362346521) (lf 14630469656) (lf 4362346521) (lf 4362346521)) (node (lf 129206509461643) (lf 1135012667536048192) (lf 129206509461643) (lf 129206509461643)) (node (lf 15503777959) (lf 936856483760046088) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 963856087936237596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 76972189581324) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 828743699055116308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 100066497790006) (lf 3422724115) (lf 3422724115)) (node (lf 30239992635415) (lf 8265069178910537269288) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 134148203995184) (lf 6510272537) (lf 6510272537)) (node (lf 141304224653533) (lf 891813885987192868) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286173) (lf 117657408552976) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 113262583201856) (lf 139101174472861) (lf 139101174472861)) (node (lf 9298167940976811344028) (lf 6567707497755597504520) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3277077) (lf 990895278289027120) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3227987) (lf 1062958376864809030) (lf 9463472261)) (node (lf 1368227) (lf 119852807847960) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 1135026961187029068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 6936642381429482881036) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940491) (lf 89619861962768) (lf 9731940491) (lf 9731940491)) (node (lf 129754989936780) (lf 9298140883638609985564) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605361344659) (lf 105013292957716) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023667) (lf 7453313349478921994260) (lf 2023667) (lf 2023667))) (node (node (lf 46731190542357) (lf 1008919577168183374) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 105564793733166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 990895278490615868) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 846767993437683750) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 79172354015248) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 123159127523406) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890896033) (lf 891787497707962376) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227941) (lf 945870276460675120) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3342685) (lf 1099008064604766316) (lf 10134560903)) (node (lf 100617059377319) (lf 123152819290136) (lf 100617059377319) (lf 100617059377319)) (node (lf 8191291231262545068174) (lf 1008922872280514644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449731119) (lf 1098955282677366796) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 89620667269148) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260750) (lf 113260972589096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672045589) (lf 13154902052) (lf 64327672045589) (lf 64327672045589)) (node (lf 140753999134904) (lf 1098986071150985236) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1677910023) (lf 79169937670160) (lf 1677910023) (lf 1677910023)) (node (lf 32439015923739) (lf 8265006131814288850990) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 134153572876383) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 1062957275339915302) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615939732) (lf 10469212184) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125358554259650) (lf 864791189114060854) (lf 125358554259650) (lf 125358554259650)) (node (lf 1876163) (lf 801715503818473480) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 1098986073164251186) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454789) (lf 3260781) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061863) (lf 100066027552796) (lf 31339370061863) (lf 31339370061863)) (node (lf 7583965261) (lf 107764958429192) (lf 7583965261) (lf 7583965261)) (node (lf 1990771) (lf 8117504218126684389388) (lf 1990771) (lf 1990771))) (node (node (lf 79724190736521) (lf 12214255651) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 837761897184313384) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 107763548807210) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329366109) (lf 801734195516096548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3825410057) (lf 9297915697060171284496) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150620029082) (lf 12214435894) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718491165) (lf 1062964968028889170) (lf 68725718491165) (lf 68725718491165)) (node (lf 3285391) (lf 936856486041747498) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 92366493253656) (lf 1826977) (lf 1826977)) (node (lf 1035945575395639430) (lf 963875879145537600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876165) (lf 9002812823478508863496) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 9002857885863061717048) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3260747) (lf 909834889485434940) (lf 1204363)) (node (lf 6510092321) (lf 100060658843672) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 113257214492748) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 8117459179931387346952) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 12550758539) (lf 1134992876326453276) (lf 12550758539) (lf 12550758539)) (node (lf 102158438002440724053245970) (lf 846753702135431180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1675403390463279188) (lf 945837291111579668) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10403094675) (lf 1008908582051905594) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 8265096200508301541416) (lf 101717107957927) (lf 101717107957927)) (node (lf 696345) (lf 936853737799548978) (lf 696345) (lf 696345)) (node (lf 139104664527037) (lf 1098979471933243428) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129505521685) (lf 138548129792016) (lf 51129505521685) (lf 51129505521685)) (node (lf 532543) (lf 123158187999296) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 111063828348976) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 990902981850005578) (lf 13221601413)) (node (lf 1315106069458231330) (lf 954876376337989656) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 100949364644900102929432590) (lf 8043735292514105196622) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 76969035464716) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537279629) (lf 1008895936393117712) (lf 10537279629) (lf 10537279629)) (node (lf 26941189349391) (lf 6715398561528040243240) (lf 26941189349391) (lf 26941189349391)) (node (lf 8929206032956583854226) (lf 909808494965243924) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 882808890990231572) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046450943836164) (lf 1008923975214694486) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772715033) (lf 123156980039726) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 122608835657798) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 945847186716229670) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 7896161305839299887120) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118368) (lf 123159530176596) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9445746397716005126304) (lf 1062924286098178056) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162407) (lf 1098993765584617520) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 9002956978249003581520) (lf 13355835527)) (node (lf 127005875314855) (lf 7084306414808068325404) (lf 127005875314855) (lf 127005875314855)) (node (lf 1712209) (lf 9298140915524447191126) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7674674273965792755724) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 783718705078321192) (lf 13892706439) (lf 13892706439)) (node (lf 26941189333009) (lf 11275206696) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704470319301) (lf 115455096930340) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599027) (lf 8117504222524730900500) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 6198808649475800924176) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 1008901980485681198) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 1062958370959122502) (lf 68725718605901) (lf 68725718605901)) (node (lf 8657969217) (lf 936842186350526506) (lf 8657969217) (lf 8657969217))) (node (node (lf 270363) (lf 963856087935844376) (lf 270363) (lf 270363)) (node (lf 1026937276495052932) (lf 1135007169977614390) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 909801896485978120) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 7674755359649806499890) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92368171745412) (lf 3408241) (lf 92368171745412) (lf 92368171745412)) (node (lf 26940786647049) (lf 113260167282716) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843418129) (lf 1004411577682149384) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986896947) (lf 9003001976861882023948) (lf 7986896947) (lf 7986896947))) (node (node (lf 114908697043081) (lf 1335372) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289920815357025861650) (lf 7896071247040891846696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164807) (lf 105015306240048) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 13153730596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 783705505100316688) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 119858981978166) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890978005) (lf 1099008059235991647) (lf 123709890978005) (lf 123709890978005)) (node (lf 3408135) (lf 936846584397054000) (lf 3408135) (lf 3408135))) (node (node (lf 1826971) (lf 95662612267032) (lf 1826971) (lf 1826971)) (node (lf 581641) (lf 1135012667535753280) (lf 581641) (lf 581641)) (node (lf 1892455) (lf 7674674271766769500168) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 945863686236028984) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 9002902921859335503928) (lf 286725)) (node (lf 8191210140627507527822) (lf 12214255640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385855918146) (lf 7896161332227578953792) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2023655) (lf 882808890184925192) (lf 2023655) (lf 2023655))) (node (node (lf 5033271307) (lf 3178869) (lf 5033271307) (lf 5033271307)) (node (lf 12416524455) (lf 138548935098396) (lf 12416524455) (lf 12416524455)) (node (lf 123709085573265) (lf 990866691188293640) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662547) (lf 891794094777729044) (lf 16443662547) (lf 16443662547))) (node (node (lf 936828446616682632) (lf 1335408) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 837769598262853778) (lf 927833887450169384) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951382) (lf 111057050353712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245789) (lf 134148203610148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698127515) (lf 9297942718657935556624) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 12482871354) (lf 12953559227) (lf 12953559227)) (node (lf 139103053766813) (lf 6789032397843495747592) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293453) (lf 891813885987192880) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3359055) (lf 7674755365147364638780) (lf 1089541)) (node (lf 15100813457) (lf 963875879145439256) (lf 15100813457) (lf 15100813457)) (node (lf 59929625469003) (lf 1135023662652096588) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846266603) (lf 8117504215927661133832) (lf 16846266603) (lf 16846266603))) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684976269) (lf 954848890426392604) (lf 12684976269) (lf 12684976269)) (node (lf 118211795902611) (lf 936825694683004940) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 7305712375291212873748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 116559171977292) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 981877085260431400) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 936853738202202168) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872513900345000124) (lf 114362363281444) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127537679366701088780) (lf 8265006115321614434320) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 14362001484) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 747672307484622856) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 134153572876336) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 1062963874422947920) (lf 2617319431)) (node (lf 30239724199943) (lf 116555749425176) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858267791) (lf 8265123242996786741326) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 846753699786522636) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154255887) (lf 123156241842200) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 8264925063722461151272) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933397) (lf 1098983322371915796) (lf 5704933397) (lf 5704933397)) (node (lf 2023669) (lf 8707709960891962720276) (lf 2023669) (lf 2023669))) (node (node (lf 954848892909928580) (lf 123156241973344) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288719529) (lf 819750797209681966) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 115461875818578) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 882803394639970342) (lf 2056431) (lf 2056431))) (node (node (lf 121508719763613) (lf 963849492611383312) (lf 121508719763613) (lf 121508719763613)) (node (lf 581699) (lf 14362214486) (lf 581699) (lf 581699)) (node (lf 876647) (lf 882796795556839432) (lf 876647) (lf 876647)) (node (lf 3244331) (lf 7748461271151486107698) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 8264898035527627112476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6510223439) (lf 1135030259722092640) (lf 6510223439) (lf 6510223439)) (node (lf 62129722499121) (lf 909834886264209420) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361882121) (lf 92369916395560) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416572945) (lf 7822239234749645635624) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206549) (lf 860288695038050342) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315707) (lf 828753594659684388) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 92368640737296) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393243) (lf 8265096203806836424750) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767837) (lf 1062960569982378058) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105569) (lf 882803394908405802) (lf 2105569) (lf 2105569))) (node (node (lf 188431) (lf 864783491727163416) (lf 188431) (lf 188431)) (node (lf 56630687883271) (lf 981886979388571706) (lf 56630687883271) (lf 56630687883271)) (node (lf 8929278100447367282850) (lf 1098953083654111240) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277113) (lf 8117504239017405317170) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 8707800052675719594040) (lf 1106053)) (node (lf 4362346525) (lf 13825064984) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 963875880890449984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 9002857859474782650376) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 864776897878818844) (lf 1400875) (lf 1400875)) (node (lf 123159329751184) (lf 1098953083654496264) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315731) (lf 747678905225494548) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 100066497495094) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 92366493548584) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 712789) (lf 120959097602096) (lf 712789) (lf 712789)) (node (lf 139105067049149) (lf 936846584397053988) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111115) (lf 9664299024) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 12483166266) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 666607514057605128) (lf 139103053717661) (lf 139103053717661)) (node (lf 3490065) (lf 1098979471933243440) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 8707854098070271393852) (lf 1409392645)) (node (lf 319523) (lf 113254932774936) (lf 319523) (lf 319523)) (node (lf 51132727140365) (lf 1135024762163740748) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943787) (lf 666609713080860684) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797112474035109892) (lf 10939924496) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12617859212) (lf 963856089681149980) (lf 12617859212) (lf 12617859212)) (node (lf 133605361377491) (lf 1098955282677751820) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980628) (lf 6936804515414115024916) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 10939662412) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1134999473396514856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 936853738470637628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 936857579513495588) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736230924) (lf 963849490866470928) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222010417) (lf 16912449612) (lf 35738222010417) (lf 35738222010417)) (node (lf 1843297) (lf 828737101985251336) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 990902974870536240) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 1098993770953605202) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 117655261069336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405532717199) (lf 963886876006727764) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 945832893065068556) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 819744752848519196) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 102265856147496) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852499029) (lf 6375735332) (lf 7852499029) (lf 7852499029)) (node (lf 17248985273) (lf 945863683820109844) (lf 17248985273) (lf 17248985273))) (node (node (lf 116558702747780) (lf 783705503086870544) (lf 116558702747780) (lf 116558702747780)) (node (lf 105565532897448) (lf 7600923345159537033262) (lf 105565532897448) (lf 105565532897448)) (node (lf 53332555817045) (lf 129755526979692) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 7674674288259443916838) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 1008885488885170192) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630403) (lf 15033303136) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 9002758780282980319240) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 936856486578618418) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2751668233) (lf 3342691) (lf 2751668233) (lf 2751668233)) (node (lf 26940786663461) (lf 7084333436405832597532) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412305) (lf 122604673597448) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991998988336) (lf 1062957273595084812) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 864786796906020910) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11215908654132681310224) (lf 7084387486198430908456) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098999269653364884) (lf 990896932522786854) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298289549712696230074) (lf 990883183660941348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31337759285257) (lf 8043537100045640073232) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260044443) (lf 1135002771931398190) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556749) (lf 1062963868517261392) (lf 68725718556749) (lf 68725718556749)) (node (lf 3187075) (lf 882808892466626602) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 963862685005709336) (lf 1319063) (lf 1319063)) (node (lf 1035945575865442498) (lf 1135009369001164858) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564517) (lf 7453286321284087955464) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 882808893406150712) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 9003002001051137835064) (lf 1138823)) (node (lf 6509830169) (lf 15033171992) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 954876376337989708) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1892521) (lf 1062957273326649352) (lf 1892521) (lf 1892521))) (node (node (lf 11476787339) (lf 3375485) (lf 11476787339) (lf 11476787339)) (node (lf 12550791339) (lf 981870486714155036) (lf 12550791339) (lf 12550791339)) (node (lf 50033618231379) (lf 765688908842614796) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 846758097833033748) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 864793393975787578) (lf 5570207763) (lf 5570207763)) (node (lf 65424633258023) (lf 927833889731887144) (lf 65424633258023) (lf 65424633258023)) (node (lf 712729) (lf 107764958773298) (lf 712729) (lf 712729)) (node (lf 141304224653501) (lf 909828284765110308) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15944730714125) (lf 119856431841296) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 116561118134336) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232520860) (lf 6789068426640514777096) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293461) (lf 1062952873400696880) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 1098987173883838534) (lf 10000343173)) (node (lf 1400995) (lf 123151745384472) (lf 1400995) (lf 1400995)) (node (lf 12249124504285802504204) (lf 123152819290188) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9224444023324234301610) (lf 882786900220477452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 927831143100301328) (lf 10537246859) (lf 10537246859)) (node (lf 15839232140) (lf 1008892085954936860) (lf 15839232140) (lf 15839232140)) (node (lf 8929206034056162730178) (lf 81370236190740) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023655) (lf 7674674278363839266836) (lf 2023655) (lf 2023655))) (node (node (lf 83418980732527781374738436) (lf 113260637323342) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 11677564974) (lf 1515577) (lf 1515577)) (node (lf 138003542139083) (lf 1098981670956818492) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 107763279986726) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186381) (lf 7896134284241535614992) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288176160) (lf 13825343566) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1153045214564942032) (lf 909801896485879816) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260709) (lf 990906273405468720) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8117504250012521594950) (lf 11208302727)) (node (lf 96218610196615) (lf 1135030259721961496) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297806) (lf 9298167936022699835476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 7674647252368028483596) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 927831143905607708) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 116559507521576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785989) (lf 13154115620) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615707) (lf 9002902902068126203924) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 954842291477086224) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 864786793483468846) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294605) (lf 936857586962661446) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067553) (lf 846770192460939306) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939724) (lf 864776894657298456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 116561454579844) (lf 7822284278442500816950) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876131) (lf 828737101985349640) (lf 1876131) (lf 1876131)) (node (lf 3195187) (lf 7748524321546269409330) (lf 3195187) (lf 3195187)))) (node (node (node (lf 756683911430455428) (lf 3342701) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 102265050841116) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436448785) (lf 107761267105800) (lf 5436448785) (lf 5436448785)) (node (lf 7852679251) (lf 8707800028486463782924) (lf 7852679251) (lf 7852679251))) (node (node (lf 114908697059469) (lf 12214362166) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439284424723) (lf 864783492532666408) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 936842187357421610) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 909820588183601188) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84626873552489231146975240) (lf 95667175669776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9224227824150619963546) (lf 113261912113206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105181121531399715726983244) (lf 1098993765584724050) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3293443) (lf 828760191729549360) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 1134999473395925016) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 981890277923455040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443613413) (lf 6936804508817045258248) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 891820490707484728) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3293515) (lf 936856487249707068) (lf 1335435)) (node (lf 10805813393) (lf 954863182198259736) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 963886874261880908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 9002902895471056437256) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 15772115115) (lf 7822347314543632957468) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020455122562727954) (lf 107764958461964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781798484) (lf 990873288056373268) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013707411) (lf 102265521045562) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 954855487496159272) (lf 101717107957911) (lf 101717107957911)) (node (lf 794649) (lf 936846585403932722) (lf 794649) (lf 794649)) (node (lf 139104664395965) (lf 936852081955274788) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33537050976269) (lf 9297996761853464100880) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 12885819456) (lf 516155) (lf 516155)) (node (lf 794719) (lf 7453151213295266594824) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 114362363281456) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 1062960575888064586) (lf 13221666949)) (node (lf 10773348921001831055364) (lf 981897974504865816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912858300615) (lf 8265096221399022469198) (lf 114912858300615) (lf 114912858300615)) (node (lf 13429788193594314408036) (lf 828739301008506892) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 89619862257680) (lf 10537246853) (lf 10537246853)) (node (lf 26941189316623) (lf 6862972514117985091624) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929206034056095482002) (lf 936830092729516052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 7305757411287486660628) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046451145187332) (lf 117658683834454) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953443865) (lf 11677859886) (lf 35737953443865) (lf 35737953443865)) (node (lf 120410684874907) (lf 111063829307466) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 990883183661023270) (lf 2105591) (lf 2105591))) (node (node (lf 103914654638229) (lf 8043735258429244735504) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231151800) (lf 14227996756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564843680) (lf 1098953083654012936) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211559) (lf 1062970465587003440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 8707854109065387671632) (lf 11208417415)) (node (lf 100617059360903) (lf 756690504405811228) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465229) (lf 1008923971792142422) (lf 5436465229) (lf 5436465229)) (node (lf 16040714415) (lf 9002839847275296391180) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 11275624488) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688745) (lf 138549740404776) (lf 62125695688745) (lf 62125695688745)) (node (lf 117112149942421) (lf 120952655151140) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599019) (lf 9002947938064399990804) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 85771570872336) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 95665028431918) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398229021) (lf 1098987168514957382) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657838145) (lf 990885382684278826) (lf 8657838145) (lf 8657838145))) (node (node (lf 270351) (lf 1008892084880637976) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 7896161326730020814902) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 936823494652854280) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 7748542335944778924082) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92368641532038) (lf 3457393) (lf 92368641532038) (lf 92368641532038)) (node (lf 31338833158153) (lf 116558702215196) (lf 31338833158153) (lf 31338833158153)) (node (lf 7584096337) (lf 909801897895477256) (lf 7584096337) (lf 7584096337)) (node (lf 8255332435) (lf 747678904554389524) (lf 8255332435) (lf 8255332435))) (node (node (lf 114909770817677) (lf 14228414548) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816619585683) (lf 8043645199630836695080) (lf 102816619585683) (lf 102816619585683)) (node (lf 118211661586583) (lf 105015708942384) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 111055640854564) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 7822203192758487072784) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 123157516910646) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 5460866824533992112136) (lf 139103322218715) (lf 139103322218715)) (node (lf 3211529) (lf 990889780730806320) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 954858784151683096) (lf 1237135) (lf 1237135)) (node (lf 663561) (lf 8043708263219759530048) (lf 663561) (lf 663561)) (node (lf 7449927719) (lf 7748461248061741924360) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 990899682509815864) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p34729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea4196433187520cc2187c239061d0c2611c8308861b08e418642a5846e0a921fbc3cf07ed0fce1e783f287df0f3c1f743f1879e0fc220dc3d1083510761e8841c897b0f4c25e45038b56140a282c5ab0a090efe1d283be877b0e941de45bb8b4e16ea2a5c5a90a95151e2d485468a8b16a42a245498b521522835c3d120d516e62d385b88b6f169c2db45bd8b4e16f2898c221226142b62d590aca1ab08e486a50b7875242da8cfc03d2105428611a90a0a10300fc840479d91221e7216ac26304d2183c16a519d824205328cdc2d101b6034c03b47c191221f023f0c8910fc146660c281d0a32f08841e151958f2e222a8c9c18f0291464606d80d70049463e2c485baa31b3a7c7ca819f1ca1419e0c69066a31713142698ece89770f4c25d4e9189a63a428c4c20f06fa461e0bd81a8a30b13348255183842221940d487a990061ea224bc17f0db6125c29651818dc60dca1edc03907b545fe76a84c7209d45f639f87450e4512ee34984baa2f7060c05b81d0897704ac25d517987a218d42f34375874e0dd28bbc621010a1734149886f0f9b1fd43e65175824212f28b9c61322e3015c13446138c26183c3a9516f852e0dca17dc23305f545b61e98121097545ae371837487831d941e0516987a612ea3c0c8570f01459e11a860b04c9459606382c886ef0e9c1bb5163874e1b8c1bb51618b1a124a8afc21f017a042216bc3ab05ad45761d282210779456e16991598cba19642f351578462021414a43c58ed60f128aace6d1cde109c7335153885e109481e51519d2a05c46eb514f8eaa1bf28a6c3a70d0a1a241bc50898792188c8449146a29710a48285149874e1a143448372a28f08c40468294a28b045c01984cd215e450e3ca813a8f2f215c3cb47998fea1e628a0c5d10ba61bba83ac61520e944fe2f8860b2205115e2d3848701aa115a89ec3a50ed608a41e0513b8eca1ca289cc4850eb6194442f9137910221fc33851358ed608a41e142c78ca20e8c17280c7058d44ce0698108a2630e54897c765078544b63ac83b4a257167c3ad84850b6144a611283c2a24f17ac01690bca24b17b43108231010a430414991238f861ec2890c10d0f25447e88187610ea543fe11390fe8b7f1dac2df511d8d961b4c3a9511b82e2134c09d5119811a0a4a3eac29905361072086c8930fa9041e08681f1020d445e0b88e9892f70b7c174897a8b7f169c11485bea22b03540824f2d9e5a17bc2f690549e5b3cac2f58f2c9dd309f413b8ee8a2273bf41398f36a223411c2f59048a21f179c3518648a21b04ac25f510b8a1a14545184303804a41e41818330a213025420c51078b5641ec0128181040d1f3e45187ce9d1f3a041398e8ea20b216c3d0c89b0f41440e36f86dd0bcd440611290ff81a6042a87ecf011e7609cc6ef50fb8c5a1982133c23504cd43e604a841aa0eb08d483a50f7874a1da41a483c4a1e3411c8789038a1eb0e941e250f382fa14ba878c42b1cd142462d680df212143be04a841ca1db1b942548546a1d71d843a986dd0c62179a874d047086639a2873c0d3020d43862cf821d21c216c4872c7ff10c3218c43050e387261c92870c21d0771437e01d90970049437636d817f06b1436e2d3858b0b7543662d483a70dda1d4a1ecc03f07b1435e3558726a1ab1a4c095830aa1a7034c0edc225020507660ec81ed03b5434619f833d17a9433e3d9877f912a1dfa866c03b0289432e07e80c0a19300ec0e48144a18f21cc3da50c58dea10cc32150c38dea135434f50c1845a00c412050bf8c3e190285ec22d048142ee310864090e7223c43950b98dee1a7a3bac77511121a7a85bc6c502ce0cc285ac017002201e2010c02100220f62859c6910dda0c32858c4cd022e04f2857c5ef048142b636281670a0d42ae1e58677022e127a854c13d0f2b1edc43c8794902f205c4498782a14f1b1c3668752a14b00f41ec414f83e207bc16b874b0665052637085468103053c009814880ff0204007807ea147169c2df509b87a2426a850c60b050e0c8c02f8268a13f425c0a2509d8c3e109c321509b8c6a027c20d50998bce19843428752a12f047408d8206a12b1f544498886a1270f342fc83d8a123197c22b508f879a10fc1ec85d1083542361d582d48e5b16b432f845a8e571cac39e872ca11716b422b480d90ae2032402c893102d1dbe3b78804a1030f348404ef78c42187c77b47c391261f0a41bc6212115001e00380030c420a4a403c4271f451f6e3ba88368faf1dd43ed47718ee2201a3dfc7bf112a1f5a845c8710c85422620587790f95421e3aa8670a10b22543df50818bf64202841c3cd0bea0f62840c4e907b50b461d582d0903f0f341ec47798ef2207a83fc7bf112a1f123dec8930f791f1e44787c6a0fb03cc42f878d91021e3283dc16102ca009283cc16302be00921e1c3a5078541de06382e101e141d60318268a0e71fac4518896876f0e741db5071823e0c2a837c07300ea0092836cfff08523fe2835c183030e1072834cff90856400211fc22d047d0c0611a85db060209aa833c7430e7a0a741bb49b99372306e23a847f08d2306a4dcc9b9186e12044da49b988e611dc22f89b8a0cb016c02f82069c5f00f41ee4d81807605326bfcd811afe00a40168e2e9aff36046c780311afd3606015802f00663602831c21d0769) (ReplayFast.packedGroup 6 0x61c0eb5239864e0c2a91bc845105145ce0369172a46b1cfc3a28728a4670a5c15752318d7a1d4a917c4050caa10ea916c6e706ea1a363468752a437061490d522b80b201e2914cfa308523e72913c6eb06ed4896370857f0e51488e0638651229548861c18759076d06a6106921f070206a290fc56d0eae16c290ec2970e7a1d041bb81f923c544e61729138a4370a5c90cd1e30e8e0dda90bc17b242b1b641ad52138bf60f72908c759241f0edc906c6ff10de1fe240ac81510bd482e06a915ea41301ac0785207807a0f5a8f0c75d23c147b60f191ec8f9f1f3c3c552058afe16ea901c6db080a14ba900c29b0c6d47fe03a80bb020d47f683c8332a3f7033421e51f988ba16da8fbc6ed0a951ac605d80b50049194e2a585490946166a0d4c6d902f60e7c2b687570422167c42c885b0fd61e84437835b06b206a40d586ff0dfa443c04286210cf20454053864110e21f0c08687af05260bec358865310d147d624282ed235d193608687af05f61ac43268868a3e71ac417d51ad8c9e46b28f8c2e1018e47b28f7c03b018147b61db91b701dd47a637391e8a3d7034408551e983120c141bc51e78ca20b8c8f051e581a6478e14b908ca3c346ec442866ea3bf18f43aa857502fa1b5c20286ff238614ba44fc6ff0f531ea444f51dd82fe1b6c1ad47a583561e9407751db82fe14ba8ecc2a50565475e14782b2a3ab034c8af5165a2ca16c28e9c60b04cd47462fc83d4a39f46dc1db458d844616342de51cd8446428a8e5c1870a91472630a83f4a38f07e408251c58dae14ba8e1c7f5113947064418670a37f064437685488e6304d40d446738e961422336c6730e6219b28dec2110b6146ee10791b98eba0eda8dbc78f0ffd46d6069908ca36716348d251b18ebe0eda8d7c75f076e439687285b0a35b032421d51ab835644142d84885900222128d4c2270b751e6e3d0879aa34f089c85151a5844616ea8d1c5b123432184441518f8cbe4232164c6550591462e3059170a2ff462c7d351778bea0f528b9c0f1228a19c23d2c78d0f4945be36b852ca2cb1bfc437885a878b0e941e2515b80a60154103507d890a41f4895486b83d621aa8a5c0ef0cde45163c8888480ef005c03b513f8dae2202896c0c901e1446e06b82d08fe31fc4432511982561a4c1865113801e00640a6510f8dfa17ac37f50eb87a243aa879c23122ed0c0e1d48302a1c317dc88742d5846a0b5286bc3ab22b5431611a9172a187462c8bf4ee99dd2444a857c02b223542262f590c2a0ef17bc85c50638bd643124bdc39d21c1229e8749044914b169c8c744978b42125a451c42b22952286046908891370e8c8b24899875645ba44ac2eb12f5224e11a913e91230e74896488f845a4512444c62322311f561e887d491031684879414f83e6053a43fc033215d218e2f790bc90af1d8486b423b845a08ea1dcc39d07710a461188290852b08c414a429384620a4a207c3c9081d212610c90768b63167c2d8431b87420c6a128c22f04a1094e1178252849f08bc12742c987460b22205c3c908150c661d08318847b08b411e42fd84660bf2401c39d20c50ed61ce83b487670e741d9449d879612721f4c3c707d112661e5849889430f2c250449b8796126a297c5a10a5d10ee2d2843a8efb200c3be4801900620023f8c8030fe11f8e40187e28f23200c3c841eb90c607aa3d3c8630f4d20964318824905b218c41647f590c621223c7c8630f1d00363fa800c8f771fd43dd47898fea1e223efc7f50fbd1dde42b877690a7215c429484190ae21023c3c8570f0d20e642b883890f3220443f482b910220aa40ac8811029204e448881290df226c44c484591362112411c89b10451fb644d87ec90d3228c434477b91461dea421c8a31085209e45188268fd7228c3f5486d90f22222428c87910a120fe43c883e8fcf21e43f3484f911e213a40dc88f10351f4e44787d28f0b223c3c2483d912a20f23f2c8950fc91ebe44987ae8edb224c3b64831912620c239dc8a70e7521ae452873a90d3228439d45cd90d61732433c8690b991ebe43385cc8f5b21bc2e647ab90da17320f5c7ad03d51df63d781ea8ef71eac0f540518efa0142006c77b00191dde3bb800c8ee71dcc006476d8eda0032120c22d0bd609028c9c03f09ca0f721acc39f06b10d6e1cf835a8a5b1684296443d8b4a10f2204c3c9081110361e4840c880f0f24203449f8796127a8c0c5a923250f6e1d39180879b0f341ed41498b5205221e0c3a507810f1611483c4a2e308d48b84e2f879a38ba8bcc23722f145ae1d3916aa2eb0f4c8ba512b843644aa8a3c623228d44ce1129132a2130f44884510d8d264432877c3d121dd43062f690c0a1b7088c86d50b3847242ca86ec39f21b943e61e890f887b30f341ec50a5879a4292876c5a921d90b4e1d582d285b30eac16c445b8b5a116a2a1c5a90a850f5e1e683d687bb0f341ee43d5879a0f5220fc3d1083d10661e88418882f0f4420b5071847241c222ac5ad08a9114e2d6845288b316b422c432f87520cba199c3a906650cd61d48334896f0f4c25b4379874e0de21b9c3a706e50dc61d3837084d308d41344265846a0992135c23504d50c1e11c8306861708e418544bf87a612fa25cc3d30971098e11a826287eb0f3c1fa450b8b56142a284c5ab0a11141e2d58506865b)) (q (ReplayFast.packedGroup 6 0x1fca15fcc7107360afc160886aa72b09442e482fa96930e9c1d583a5169a0dfc5a453938f7a094a9c3ccd505ea4e1c2f79358a723145c24e532d806a4cb29c7c013003a03029c6c6770d394e1e93e931718e2351c65c8033270e4e2411f938b84de340a9c4c677099a4c0285cc4cd0cee42e29c3c2f526b149f61d383a924f94e161d383ab26ad452e31e914aa70733cc9c0c2bb1a054dfe1d383ab0c564d5a831c62120c54df6292840ca6f708f49bcd0c70c814dde0b9813aa6eb31d40148c9ea6e71e0c402840aa6e30b94320536f85ca0bb44fd536b8d0e45a29a0c4e902954cd61d383ab26c931c6638934107520eac8b38289266a4daa9b6c5df05494dae69c83fd18e91dfe3bf87b304754da60ba8070a6cf02140438cf326a634fa9b2c2b7055e18ac15253638bb219229b0c2ed05ca2d429afc62921f14d7629884b6a5ef4bdc566535b801e00640a55359874e0ea46a98ce91a2d4d5e04982a4a6ab02140555353874e0eac9a8c635013e0a929a0c5f526814d3e311840aa69b0bb41728b4ca69726844be82e313694d262ec841aa68331c49a0881ea68f045c33b849ca68b1f6c40553438b4a03340f5534187520eac007933f8c1609aa99ec43901c6123299dc8390f714ce63bb87b8a66f1d240fd84dd09c6151a99ac3a907564cce30a806304d54cc631490eea13b17b485e90c721394cbe2fa83d8a65b01e4995c01701814ca63d887b90f6a20143c38873081602ac2388640a32717d48c95327810e1ee43c380aea64b10fc84d53238a6243ba990c05907e94c7e046862308194c7604380aea637134c34e53198bf64c6234cc7b710da1a6298cc4e31c5d4c5e1d383a9262b04ac349830ea62718a432453118bea4bfa8ebc0a323ad33c63c280aa999304ec8ca869c98e331c46644ced973e0b8459f4ce98d120c225c8c37d1721339600e814a99c718848ab47858f0a1ed2659c3a7074a4bcc0404c719966338c1458c71005a33b4672826d19d21b4467885ef0cf24c0411f4ce999d24c3e2609176a61b072c6c04a7794f229dc1bf8a86a61719e4980823ca61321b434e5307806604ec3ca823e99cf18241fa4cb399ce4bec6598ce889c31384677c121029532ce2f983d50e921d0c0f981fb09d21aac27184dd196633bc2dd854702e6285c982ca150aa6286a97dc7430e9a1b52676cce304da0e9c1d4830921aa49f43448ced196633c426680330bde08fc3db886d25f54c0e85e93018d3a4be643687b699c70ea497c83a516e62b341d58ce316614bfe01c881ea5f30ea41d2834f25f14bf633c869ca5f70e9c1d483090cea1a2434e8cf0a5f30e9467392f7a5ee0ce419e8a0aa5ef279419d8ad0a5eb0ea41d2834ea5e71aac1cc4ce385b6338a978c3a907564bbe02b8262a5db0e7c36c8868a5d708dc11a82d28d1b1a4434646ff8db21bfa932c02523224992974c03304754b9e053820d03554b962fd90a4a5c7423416b829b04b2179a970c65109060b9433852dfa14607c484552dd856e4b6e3158648a5b307dc2a552d782e23b32867d0cf047d4b560c886ed0a8d4b4e3b086ab0da94b463b386d4a59f162c966c76723494b2e8db83b8a59305ec36c8358a4db08a493652c78d860cd2962c7672587123485152c187220f0a95fc6b302ba0c6a95ec22525770d3493352b98416227e2ba889ea4cf1da487a521782f60e0490b489f8702227a90bd267242d4ade83d8508a1bf024c11b90dea56b15842ad8c56a5270844949529982f60e0436c9298a5671b5c8b2503da2aa228c81e52b18252049410352af8ad215ac2a88ab493c3128c28149d993c215a42b689d893c328ec2b589e0a55b116c24452ab8ad215ac2b18aa897d71b6436b8beaa553088c2c585b8a41f1d6436b855d241d4a9e1d38185040d4a960c28376a4730c0491c52a384aa0b62950c65f01be116294fc1bf212d4a761ad929b8fda1fe28d8c21d23614a663f5835aa52f1b6c8ed5295830a45aa949c17b0db615541ad9267a4ce06aa91fc20d0eaa029c91f47d58cbe463c06f82d70faa095c12c83f508b549063ad821b2481097e06d825f05ad4a462518506a5074a0c0c58306a4eb197c93a528fa31e1232946c2d103fe0cd2941d0d525060c22945c76b0b754a261c89134a50f1b5c37f5285870e44d2941c6910a8d4a0601b8078a4ff057c196527d823e0c1a93dc1670a111f8e3f1873aa2cb1d5c8b25279a3220b5a93bc7450a8d49d606f82d6a4e700640a252718efa20ba937c18b040d49b63b585bca4d707e48455269868e43d439f874124bd1ea63d481aaa4cf1e9c3f7489f82f61b6444f81aaa4cb0a6484652638fea1fba930c1f90a91497612a82d305a21d2c92e525f84aa0b5c92ec1ff0665496e25190aca43b0e1c90e5259852e463e06f918ea4af1ddc3e552558e921ca2916c3a72459494e01b915b004949460fc810aa49f00e41eb524d8c220fd227dc7f502fa1b5c0f584fb0a5946be10e91aea497047c0a55249908a216a923c3b7248b06ac921c7a70ffd03be06480eea483193c064914aa47f18f4911458d8ec6163290ed21d052e0f0c0f681f1243148f63a391e2a3671b6c44047d784be0bfc01247738ec646ca0aac181030641ba05cc0b9220d054e0aa815305f61f5c3b9521582f6485291dc1810306009290ac381242944be112912e83af) (q (ReplayFast.packedGroup 6 0x176433b84c10bea00e4013805118de31b46db819b081a20ec4188dbb0f32221c9e0813b1b6205cc6d7869d0bd621a46de405182d617bc8bb8051046619dc26093be80a300e402880cb026e4ea409b85ef0cee1304446869c826f00e402880cb02b6176430e8677004e003c1e58dbd1b6e021c0cd883b106620d43cc800d107a206c9e08db1049636ec0cb87210c4a189c6368c6f09820f8c291813702e644746d74137826e065429085af0b2d0f8e2ec861d081e10e41f983e31b69092e043842926f9066e2608039001e065c24e40cb845a08c46de862b1b5101460ad85df0bb200e40138013001e12542f593a700a2032c1168db71b5236b46d8842b06ba0c3c85681971255032e2f5861d0cee0f2c0cd80cb0f5d066e02880270bd64e9c2ef803900261ec443f8da91b5a4eb46d840cb804e056c2ec8677098200e400783cb1062127427b83f501961db41f38db50a2e4e0a065c08707ca386a028c0270bd64e9c30e867709820f2c11880cb00a21eba065c0850462009c2f585df0c3a19dc26080390026003c3d8887f019636b2028c08504621f0c8ab80510525056e2ef861d0cee130401c803f004e004c00786290c6a14942958d8f1b7a36a408b85eb04620214065c19b0bf901461e588310eda127c24e815b0196092c1f390dd0fda0142292c5250a5713042f780270cee4c0a292c00f004e00fc01c84c10c6a18a42ec861d0cee0f2c6c78dbd1b5236b408b85eb046202140cd82930572065c24e883b0fb61f7c00685cd05f6092c188826b1b4d065e27b84f9032d066e2ec861d07961f2c3e388390eee219c24e84f707ce065e1fa8db482d700e46df852b1c5a05ac3d890c082d720c43e18039004e00fc6d281171b7e45dc260852b1c5a17b49de85251c4608b46458c8f00220f2c9e493830336065c0d0816b0cf6107431a8dd3010a338c892876d019607ac3be87ef109619fc8d9849e8cf713042918517093514ae01c85251c4636fc01f8da5022e45dc260802700260044314841d0a4614ac3e18831093e4e142e585c50cea37d49de8e0f0552374c2fed15706a20c32295d17700721494711803f1b4a045c2fa80270f2618a4260813d033e06847078e2b0e421922292c039007e369408b8c8d192236fc8bb84c10bea009c007852b1c5a103471585250f2604f409d819f02e6383c4348e048a4b021c1168117079620c43b685fd0a4a171433d4525822e10347158c8d19224ef485e8e0f0f721c843cb813b02e61eac702440d810e045c0d084290a4a04f43c98805106210342e5849e8cff19fc340835890d31c843d5c6490c4e189488e467b893a13dc27c939c8a5700e401f8da5022e36fc8bb84c10bea009c2f693bd0a56430421587b12652201499e8e288bfb182c3048dcf009e387a295c42b0c3e17b4043822d1916323c1e587830f121e1c40288770f72102c20686410c8608fc292852b0eaa193c8a7826d0c36225c2fe88690cf61eaa994c0870c3e4ca29e5c60907e54f1e9e3813ca79342a486053c7893e20c43c953c587e236d26cec3f51b394d169a28498a78716bc2cd53c1833e42c29dfd30110fd4ef60cf90a921794eee314841aa77318d420e53b7872e0ada9dac5cb081d4cf6205933d2767021c21580aaa76316442cd93af830e152a9d6c35d06194eae856830a8817021c30f840aa5e708b497953a98f7621fa9d3d0b9033e222c3cb90b0a63719dc98d53a5863a09a29d1c6e30e494e8624383f2a73b0fd470f440b8856102a9c8c31d06154e2e41d879902754e0e8a190c0a70305c444752f3a67621fa478c5d10b9e10fc1f987f3802e106a3ecc031005a362a379c11905fa4e5485e464d8a6245d2178c75f0b610afe3f984c119aa4e1c63883a7074a345c64f8cb9006604549c08315062e1f649c182ad1a9e42f43dc8797027a065415f92f31aa50afe01993871a2e045464f82a719e642f43dc8797027a04ec10587b50fa61edc43687b1021a18841bd8c6918e208bc1cd83ab074a19e417e869f21120d541ab86f3273a06ac68182bf11e21e7c137864d05e14e0e2f6937f855a353a3eccd1718e232e49c08115006634a49c190bd0b8617142f68d4f26fe33cc1a992e905fa09143ec87c705214e0e6948d171972045401984c10f621ee43db88310f2e21b409e813b0346352c9c18d530bde4bf29c1c115098213646a3868127214e06638938b022a00cc9cc8d53270234a411d811509821ec43dc810d0f2e0bec09e86810346351c26c8d4aa70300cc08a8c7127061efa3f9d3810fe54e662f78679047e0bec9cac10d0f611efe9ca87b1047e17142e082fb0f7e09429cac7bd021a4e529c1c2a727054e0664f83ab27322ce41538cf3270231c29ccccb909a613446a993991a954e7e1079246a73b0bec17e831306aa06ac9218890a70b04649c2539b8f7642f29ccc3a7074a073c9cbc71f07314e16340849e8fe734a43f98c9e849331c411783a7075609223d6cc71045e0e9c1d583a505f20df459a82498492091c3d6876d0c3a020c15247f399aa32e49c38d1718e20e9c1d587f319e60d4c9c08b328fe704540198c710e921d0c9a9937f270a34fc6a7861d0ba2177c68183c90bda09bc85e87b10f6e1eec08687e70fe61c943688d2302e60c4c1a147f398e208bc1d586af1aa619e437b87ad05f609245a042c1821a) (ReplayFast.packedGroup 6 0x5176252945b8a0e140c0b283f2a8b30f4c1e78502a4d308e41e986930bcd0d1e1a3926928af09540a75455806a01f2a29c49509e5511611b823527e503860708206a46f1424a228502a45f48dc91754518a9607dc285544f826a29b23f1c6d90fc5161e2c391ca8f371e6c0bb544d82ce0cd2a25ca85026a2efa8c1d1830b611f8e1d086b30fc64afaa24c1ed0a8d511e10f9270a88b058425e50e58ebe439440154438afe1522627c515189d30062348c00a883121c8d3543f824e081aa1ed0db028950ee8348e5aa873180c1f454378322062425e543582ce0cca9c9d3930f6150ce00c807890ef266c2358bb6800f21c443b87c30f76001c11f424b8c06092aa08c127282150c610783831121503e081940f020d50be42287f8a85b4ac425e542b80624d5481ac785047d1ea60be87a9250d077670b83fd206906be2438660835b06b40ee81aea8531174851542787e6036c1685425a82a018c32f939ca847062483753ff81a64ffaa10c05f04d1507e2f986d495d727d4581833b15d5507614082751b4d506e88c8334a8333c9c1ff8db2a82f06441bc40ad815a3caaa0ac06304cd504e60184671825500e06b9402a7fb1d1c3a093fca8230d7c186540f844e1222a06c011002e01f2a05c05700aa0cd283fd3d70101094e83f8252a81336cc1fe8f22a80f111403183f2a80b0734040540381260b4288dc4412136446aa00c1ff02054ffe06a8660a7fb162439153fb844a43d29fcd2b1097d4fde12a83329e53110484d40b18f0e4eca056cf29084e3c92001c0b1000602b29fac05927954fce06982d0a7e3217c43c8668a7df0b3433053ed9e4a10ac72053eb886239029f4c1ed03f2040a88dc6612236106a9f3c21f03a14f9622090f8a7c701641f942fd8cf2045417e40af827a002c05753e1843e040a9efc11521954c0e0169302a3db120c8f64793899a1e4a9bdc5ed26f51bce34086f2a70700c49c1532988464ca2932d2eb24c94b8e8ac92e28faf08e43eb522385ca488a9eec62d08390c0e2f18302a77b00c49de52b38aa64aca91cc05f247149062389240a47f11f491f51e78eba479a8f8c21923e1431697890c4a74f18149d3510d8aaa44329edc031047d4f66019823ea78300bc9e0534387464d0a95ac555256948be066922ea4370e2c90d520382fe480a8fac21b23e94df60b1937c833717ec0cd52c987024b22910c20f2441487e108921ea7af1d8c45248898462222243fc22d10fd200e3af8802a7ab07b40fc8108a1bb133486e53d3810a188414953d18a62107293dc6c524f54f3e30286070ea54b0611092c0a79b0a5c1f153c98126023c84653c5803a004c07f81c501814efe0c38546a75b088c2dc53a980c20fc29d3c6250be2179a9cec60d07e54e1602e8206936726cc240847f08e626d24d9d385139e11d44d95385890611dc61b537d84b60cca9bbcadb0a322b5a981c273219f433c0384c7398e209cc1378c72a5171a3418652718b5a0354103494b841e086410a894aa4df4084213901ca48f29e45cb8135141548a61be8a82a3db193c2e651c9872644ba8e3c6570bcd46ce3a3908a92f71d7c4bd5195819211c4327843ca2af08a49455137813a14e420e51258e821d1c39145a98b5249ba891c551225544360be90f3842206aa86ec0330f25432e33c82faa163015c03c50a985d603c283ec033215208fa1f2c3e5154938b6116887f2246222258ac463162938ae2fd8e2e8f2b1e546e94e29806a024c8654e23847e1ee43cb8e1f822e131c9bb4e1b9656119c58b4e0f977a14545dc4dd3806604ea6dfc5f9214936f610d907c9b6f0aec879414d803a05326d4c01d0289367e05182b29b3b047c0a24ce3900a102a648d271087514a6294852710d5323601b82851917015c03e4c6f8d12290e08f830c92571a249d64897802200740ca81448f2719dc3c990b090d3040c24548678b5616b4206484b975629ec2aa8ba890731a2418647ed8a26285a3efc46108da28e23e3ca2f08f2290a33dc2ed0cf51e4e8ca869e8cff4294081467b8eba193c10c84710bfb0ee42e6d1370ff914ae1e9910c8a4b18a420b440d80b20fc21f3c57508fa029c106875507060bb48f6924687cb2aa42a98aa287c71bb40c88376879b48a4724431d80c647220cdc4dd079905ae08a86790276448417e415b83da471a028c15b02d645dc0288039007e363c08b867709820044007819b1b7a0c7441c8779093e127429184f7083a36dc20584f908724f1218ec039033636f42f586770982222c34e419b807200fc6c781170cee13042fa80270022066c6db841d0a46127c41d8799216206846dd85830c91066e1f28039007e363c08b86770982009c0cd8db127821e4c41883e2833700e43ee87cb007e363c08b86770982009c00782a91b5208c44448dab05720aec6d3819b10761e6409d81731b5e182c1358311063a0bec6d6419b807200fc6c78117098212740cd84f90c2a36d21f2c039007e363c08b8677098220e41f1c49d033613e43048db48497013c12941978c164e920adc16b0a5645da09bc5f50c9101460b5867722ee130401c803f004e014408b8d8f019717bc9814051a2ee05ac0ad8677098200e401f8027001e01446c78d9f045a17bc04380cb0f6242f2065c5d90c3a0f2c41887af0eda127427b83e71b3901468bb816b02b6)))) (q (q (ReplayFast.packedGroup 6 0x18bc9f7552b839654aa4b0c21312c1519e35e9466a8871b84a2151fb8caa47eaa1ac5ed27b5161e3708586a82b1b14a1a53e58c2a505294ac62d27c90e3e1c792948a53168429444fb8b4213ea648c5a519211eae2f887aaa2e7120c8b9415382ae054aa12c60f28495586222939caabf0ba41718ac2a1e318342f34c1ba1e2306c21884231ccd55768008ffb0862396aaadc4231ff1556611385bcaaaf004c00c807caaab18142fa861aaa9f14d40c947c181fa0ada141c2830f821fea81fc62d082d306e7378425207d119eaa78c1b1896119c60e5553802a006c03e55518c0a1982609cc1318a9553e60d8c4b186d553623a8b2aaa970b6c5af4c4b983611cc22f8c4aaa9317e497f553380ae54caaa3c1f70a8d55162af856b18a1386e04e853f03252c562668e6a960f386c58384791629550e74c84d51f4d547e16d82e916d12d8e16d8b62a22b089c2439114989f034c08142658c1e0992609cc13148e293e2868a4e9827146c6274b6d98260b6c1748b6ca3471d6c8d1866e9603547c580554193ea279c17189e2910b2214a88553f8a222c8a9f8c75b27e216c257acaf516054fbe30793ee95c727a457b833b15c52c1e586846d160d54f630684450cc1543e8dc8885910a543a9a7c08d269d46068c093baaa7708dc1584ac5958a2bec1718b1e91df0b7c17488eeaa7309fc6e0553790da1f22a9ac5ef1f8554ce3078266aa633bf42f78fa6aa5f400c2668ffc8d3f19e434f552d9f4e134c74c552b8076136c8ce55298cee1a7aa93cf9f07fe376aa92c6052a4717c430d552185be27ea609cc1305be2d5257acaf506fa29a2a8fcb2b05c62b1a981c04726054e7e1be939eaa3b5474239847f125d54764968475128d546e2348b06a1f7112c87d504da0aa131482654e78472539aa6fc69329bd1e163c2823aaa3300cc6cd55178bda08faa8ac4231f3954263178660a93b5424a4e550daa1a11d423f8bf88b9b1d742e691baa95f1554610539f82f64e7aa4ed4af293912e695884b8aa271d2c306945b2951231e10e8215118d1d3e3a8874f28592d1e19d8b46aa231d741dc550f8eba19ba8d0d1a10cd954365fd847318253abe0b88eae8cd71d743358735910a46e21adc73506b504160f781ff0209542e14c80b505655426a578215041e277aa83c12b09e1541614b818507160ddaa7cc55d29f1540e05182ae8a5b1b5c0be85610a591fc690f87f1242954069488596a96b062ca5a54ff8966141aa7ec4a90b35436e86d8398a98b18b42208416a3571d443a7862f054a531404b8206a2ab160c391503d843646aa451d155207a228c219903ea9f716048d254f98eb20dfc90191c30dfd46ae053856b235553de28e8b96a9eb08dc15747318ae61cc2a79c63d0dfd41ce8399214a9e3162439351cb8b02472aa77c035018153b604982b0a6c34d84a768c0a92c308541058960a9db0b845b4497f93462704171897ea9d7189432454e98c8e179aa73d4cd0049539671482b0a9c7047c86654e1a71e4332a6fc12b097953762bf8722a873013ca1c54db806a01e289dc39322754dbe4ce838312bd33b645f82e311652dae5b58976981f33b417682e516692dae4cd82e313192d4e3a3874121c5273e5af82e117f5269615d8e2c9303273c4d2898093072d4c4c149cf939e0b941708c0e96a74dbc17694da939f2d4c1768b6a9307260c4e749a5934a0b8c4e3536f98260b845b649a7934e4dbc4a982e3129d536e1728b54934f28ac4ad82e11409260e4c182e3134d536609084eaa9af005400f80c0a657003c99554d5a71e0c32a28c7470e965142a69c721235153468e48648a99f17dc32454cd8ea21d3c091943ea9970a740505423831a508aa64c22701aa121c08454c78eba0ed2a62c09b1519530e31e8b36a98317742f086608633055c18c54bf810204b2a5ec2e316cd4ace31e92b2a96b52d42a554bb8c7a45923f1c5a30fc552e6344830aa93352645cf54b7951618f454854b58a9212ac2cd54b381a2019225ac4b50d2952c63a382a706ea2a325aec47f08ea2d741718bf8a95f0874108821713ad2a3631782a494e329c454654ad843e02f408154aba3521222a54c60d07dd50060f79400a94f03440b18064a937173ca4d54a58036005c007825b20f20192a51c62f0561528652a8a2905c6280a181d37d06054adea2c92b6a8d707bca35549f85660adc1c582a4a93b28a41058a8ca9131a24a445413846e0aca600c6610c5e0aca5f8d413180211b423c8bf094e329c455b549b8ba21982538c2e314e1178e2ba8561186112b63a3874b0bc61a542568024a9332a141be8b8e8c271d443a3874f0e82184aa4bc62d0835525606a8488a9270b8c59e54918122023c103548f824e0d7c183548d80ba0fca309c61304d549460f69250a91704840a25489a4d213c2a43c1f906f151a60f79468a0e741cc37f54858ad2154c5d44b4f88da2d3aa41c05502d152062348475174551fe2c49156a8fb04d456b547b80fa00d40845479866e0a32946c237046a08e49464dcb9b9609f477654078c1a501aa3bc6050c3551d600d83f2a8e713348065471846a0a32a37c4af0d290e162ed85df0cc10b061608384a8db0cc4197816304cd51ae0ff810aa8d307fc0845467894a141aa32c23504720cbaa31c33528c3446485651c78cb6471aa2fc2292575) (ReplayFast.packedGroup 6 0x117454a90a303e607c40f789cd0b6e15f48d381e50b96167445c84771252249c6d448b9917622e46d4c9b71b521d2c8e384af0a0d36a6372875321161af420885e698330fb422e8a95214607bc4e685b70afa07942e58b0327ea0f54ae44a958ece0fb24dbc5db0bba0facafb41e587da1d9c22e83ed0b4a168c8d381e5136e11dc60c41e587da273422e85b70afa469c2d181e52bba307a0f2c3ed08ba428c0f889cd0b6e15f42bf91cd234e16fc2e595b70b4657e41ea8da92122422c32b864913020794a288d4083cb07940f085a317ea2a5451983832442490c39855f987da11744e685b70afe469c2d189c908ee30baae6cda909820f7401f84cf2b9a14c426984c519814f8e0c58024a367133cae64da9899e13146a685311a9131ee0088da887db172c1f6932925fe0fe41ff8c7a87db18241f685cb07e64f8c8d955f7a38e114c22c841103fe56842f343ed87da2734aef84a30b9657dc1ea9328abef0fb44e695df095e128c1e985cb2b6e167c1f595f7082214c41ea85e72ba224eaafbd5df07da273425185cb07aa117484895df07d60fb427e85cb0b3e5724afa908b03e2035430d8d052576260aafac74128ee0a2c36a52d98c124c84ae451b3801e207cae443ed87da577a209c1f703fe46cc2a543ed939a1174af883ed0e961d1c22592d90a0d0fb622e95f1276627340ff908b082605841f683eb079e547401285cb08ba186c8ff89b2abe707e4226854aabe3141428181ff0e961162af7c5a30b42316c23a8c28abdb1ae428381ef027d483690683b4abcf490c1da5583ab06179a9d9c6b90a0d30ce3b193b2939b579c3b389b1abce11742d091a71866273423a89b0986711dc2418c32abd71d9c8d355e9a5fe041aaf3c59f0b42318a4e5c0d5139611dc618526188a611543a39260a4d7150c2a2874724d547de0c891f6abcb22f423b892ca8a3108c6a846e9a8a2114a372c6e50dd2179aaf1c0d508b1578601f83dcabbf168c2cf8c2b08ea317aaeec4771379318e618847518c5576e04e841cabb31d2c225850a829b00440a655d78c0e1af42f355d5807a025406055d389ae0f52ae8c4cf1a99573e3b385b6ab9b134c66155cb8c52179a99dd33b217102362d285a1011a188c20745cb8bea172aadec7630b6d101e20395bd0aed172e2e595b6a177136c32645778b42167c2bb50b98b42168c33b84988bab03ec93845cb8bae17542e885cf0be231a46a885cb086210b42118ca11a9a350404a932321f243bc6a490bb1062221c85c83ff07f231dc69d8035089a016499080c1004a41ec07d85a8a173072c0e78cbb217234aa85dc6770b42168c85d45cb8b964ca61fc8d3a8b97335c2e58d49265232ec26692f32b814ca62e58d49265257261ff8c76a65317c46a88cd700b24ca465080590c325152ae2c09500494ca633b85a10b4657143d888312177131424c45cb8be2354466b8c690bae17542f485cf0b3a4d841ff8c7700b2172c65d80370242009404195c9194200c4ae293290f721ed46a0878710e6027c0558cf5090642eaae2c0372b8a50d2ae4d49101f6536a2e5ccd710fe335c01984d30f6a21cc06585f11aa217a42e586410cce34122bbc6f50aed571e04780952115101e2d285a10c3e101aae2c26d00f956de6aa93112b6d570e0d08578ab8316842d18117093556fe20495bd900a2132addc121004956e62fc83d8ab6f0ffc64755b58d020beaad9c765077d56c62b6838323e956be3ad85b0a1cb087487255ad8d461aa48e355ab87521aec3a94ac985ce1d7456453b9813e4ee2ad4c4ff24e1569603195a4a0cb419413555a792ce01ac4f255a58c2a0fcaad1c06f00da2542ad0c6c10a11567e3468308a4c7498c90a559d9f7e3ebc2158e50ab371a3c3458752ab331af43a9868f0a15565e9dd909b2b2b035c846559389ae4742ac8c60b04d1563e105820d12a93eae1fe8faaab1b1a14341875285930e4c89a40cd819a0b22970c6b70d6a179a424c4830eba21248a292e0a9d31914a74466f8c9e11c433752cb84324b2aa0dc6c52835518e35d816728c54ece2c485b6902f4ecc40b840aab17086403482e725974b2c078558985da5442ac3c76927f52fa657882e917d156163b08722ab07007c20e5581806e01f29b0c4ff00c20fd2581c6b90a112b2632880c722e525a64b48ac912e60b84581497fa6c225fa607c629083d2dae30887529583303c5b5496992d20bb4171896492d32b041728968a9530c7416b865f295155fe3b385baaafb08d416c487790ee120c2348990aaf70864a8751ed84320eda8e7c2190eba47b41db40eb8432473c07554758bba51d2abcc5db291955deaa18fa280f701ec029805908b101761fa805d211555d61c89128aae700fc1eb55718c62105aab7c2e90c9e11a4338556d8b1e1caa6eecde3084e3772a30d461216d506e0b3927b215a4f94a0d477f8c32185c881413f8ece428a09cc0e50efe01c2002c13f000a04e233dcbbf172e264c33d8bb0aad7182430d53398c4e4472116c22d04e6011c99c823a910709f4a1a4669880a193c3aa863d0aba1b5c33488830fea20b4297956983c610ea52cca5914d20b8c52e5567822e04547e855658342069474b50f1879e43c2ab1c75b0eae30525a7c2df169d2c065b68b00a1bb17bc86e50b98bd642e291cc123247148fe172923ea7df)) (q (ReplayFast.packedGroup 6 0x345c123889704a1092608c82492b69094666a803107560e9c60c93511a7e021c05480e301ca42d463a424787560e9c60c93511a7e021c1e4837b18e208bc0f983a9074a32e48bd819f022a02a43b682e1048e2a22116ccd500960e9c1d5825119e64d4431582ab1a7e0a9464f83c9010e327c018801d1a0631c413782f71a2e08b411d87bf0f6200243de824e85ef0e9c1d48306845b327c68183a707562ccc638826f006208ec17b822d18ea0f3c07190b4879f1ed43e987b90f0e0bbc1be80a884a30e9c1d593871a2e0d4c599404b9a0631c469482a919e630640258c75008e09dc1568c9f26ea1ba466a404b9a0634a41548c1919e631c41568c9f19aa012c018826f1a7e22243e287c3210a1ec411f85c10bde09446a993590da20c4c69143b1887e106a025d35301463354018936718e2080c0f983ab1a063064137804d009e34e49fa804b087e348c6a18109051603a44b2404d99e631c460c826f0b8d012e9a98c1907520eac9fa843f1a86012c02683af1a520ec407489790676253a1d8c2ad193d013663883a907560e945a1404b879e4fd410181f3009610fc026828b19aa340c0848d23075e2d1c9bf8d28809b4fd421f8059040607cca3d404ba7ea012cab585f11029012e5aa820327ea1d4484580fd193e4d9c681845d1a7e038c21c83df18d231c41cd806704da0a2c66a8d23006231141d88d4f0802115c4088cf30c46222437487cb009601343c387790ef602a40be840e96ab4fd46818c1908ae20566a78c4519a9115e2f8956b05520a2c69483af1a450f3e63882750be218249fa83df079e1d441018067188e422c22b8d3f08ba03f464f8cd50062205460c82370c5619242f390e10de219d46a989fb8bde1a6411f481587560e945a68b5516ae27ec2148401042e20544794c4798e20ea41d583a526a630645a1cb43270e0c4c68b4b479a060eac1d28c45087e4d4c5a38d431832199c5ab4c4581c610e43a88203211634fc07e8c9f0062205a5a3cd0307520eac21f93531a8630643338b471409306663882bb19e52736a748724937f0ce41228f32936f18843214943aaca38c40d18e4692532a4c613856d1845249e2d585ad03c923ce23c95ae893f045c2668677093d22ee2fc9312917300f406046e9810a171a341c18b0259171e2e385c30b82094e12982928b8f08fc2e587b10b8e1f0c14945cba72608fa2ced3e501be5692227c1ef21e9113635c850287d71ab435285e687a70eac32e875283cb18241f7410587d6079408282d989c616da082c45d2b9e04120c7c18f27c5056e01a95c4820b0fac1e9859f05b2169445d85a3188a168462381e508ba128c27189b925fe4294082815b24ee4a42209c5df0d5d0fae16c95c927ea4ca21e9c5b703c90ef611283bc85b30b640f287430e821cf42ce90a685b3079422e82d9117226fc1e986870d060fac22684130a0d11360f285a10b3e1a9462843eb83ca0f4c34389bf0b3a1174493844b2be10f4e45d845d137e0fac1e988b90b3a547422643d387a60f441e786e8889b471c4db95f70dca179c208908b040636a43a943eb889a26fc45c82d903ca16842ce859f08ba250c628894109b257c41f588bb238e179c35c850703fe080484586310ea5113645c85a10b3e318c4df88b905b207942cf845d089a49ac9308687094613f449d844f1832422a227c1e50cae17cc878444d937e22e416c81e50b3a167c2e581f90406113c226958d18321d143608547094624ec4e68c228b9710444df88b903ca117447985cb0d0a54741e881e50be6179a2e5c59d03ca26fc921845d11e610441e888b905b2167ca1492d90bce17ec2e5892918454b6645c82d90b3e4b62a14c59d03ca26fc921845d11e622e416c859f07da4b662e5893aa4871a1c2a381f703f65764ac645cb937e1674251854703ee07ecaec85caa3f31b942f384110a91450e9748033022a450a4dfd5df117347e445c89bf0afa57ba4dfc8b905b2168c22e89bf234e26f24dfc5a305b222e460f80e32bb922e645c91f905b211dc2418c2503ca11744df48b9a3f2079422e88b9137f1364af648b985b207942d0859d08ba428c8d381ef03e207cc4df85f3117147361cc859b25a92a560c886ed06e90b6616c84c103ca16dc96c93289397182499042d9952a0b648e685a10b3e272a8e6c2d903e250a254ac2d903e2117485182d9040616740f28a952b1a03542cf845d183236a422983d12bca22ecafb49cd87a2079422e89cd2bed36a63a284fd2be5306606a820303fe167422e875318320f3c1f581e50b3e57942f986e49833142c29e8452952b0b640ff874b08a214224e6c3ed0bf624a64948d4c936325c423e8b2a925310b46a848f38cb60fac22c42d985b226c22dbc5fb07a90fb61e885f72b950b6626081e50b3a167c22e83ed211611641e8841107d622ec1ea89270bce45e411a82d919ea33ac2db88f305763412493d58d0d0e1a0c10085068b971ae43a945b78b6e14c4af643ed9176079422e85cb0d0e1d2ca2c86570cb60fb42f348bb8be607922e5c74b2be2141c225841287db1d2c260845d002a0fb41ee951d0b6e469c8e690a30afe535c0f794eb0a12112c60d43ed8b3e1174496892f234e120c45a41e588ba56dc2e589cd07da2a542db90a30afa07c460c81e52b9a0f54845874b2bea57220f2cc1907da) (q (ReplayFast.packedGroup 6 0x3f342188fcf1aa60a1c30582350f9a0f442198fd31a9e1d1431891030dca179c2c8868525a1353e0038d1b214e353a6a9cf290565353e2628fd49a9718d41594d23801a182c11a842b1f9a0f440038d1b0cea19dc65c8fd50bce18b431890a6893b00346f580291a4609b41438f091ef63f1444180e50f621ee44188781093a00249b44d238c16348c30d4d3f84d2459c02d908c9a4700346918dea8f9b10c40068fcf08663f4c2158fcd0982139c26d8fd51fa217ac33b8d3f1bd6091c7e584f91ef61f346a18f469a8f00dc64547cd8c060f2c215800d1f9a1f3421c909b1b6e3d9a6a1c03700ae0a2403e47cd885600347e68603009e0fa4407880b0f9a1f6c60c84991ece148c9dc45c7801a10ac7e684311f9e091c7e5909b1ece3dec30d808504da0a247a38f09009e0aec01885c69a7f00342198fd309b63f442738fd50cee13042188fcf08563f341fe8fcb264a10fc3048f67279656941f780171e8e13dc20c8523093220ec69ccf7b0f9a3062691c00d08623f3c2158fcd11e2345e1fe8fca801b003469183fd1a2d348e99793111b29345e0068431085610cc68b8d2319e63f9c8c98eaa9a473a9c8c98fd89a2f3f848c98ea899e723c421f881f001e00449a483f2801b0034008908287630ff49888df4801b45dc218842b08660ec42ec8cf3001a135c7f08fe71a72348a006c3b10bb210ac68b800d1fbe34fc7eb8d399a72423a69fc3fd19e5003667983b10ba217648bb842b0866003440f800f07fa34fc1f9843f1fc2138c7f14d3f9fb2138c7ed400d99e605c408b83b122ee1304017842b0cee4e0c69f8f0d1e1618d477a8231010a003269fc5d10bb2207c7868d39801e34a621f83f29a2f33cc8bb84c108623f9408b8d16801b0f2c02484f9001a20ec24e4cf3a2ee10cc1d885d119e6135c27192ff1be2014440f4cf3a5fe37ca1d8d177086617d41d892ff19e637cc26b8df099e70ec48bb8d2909ae10cc215843119e63f7c20d843f07fa3f5a694c433085610c41d88cf31fc2106c21f8d22876317d4218842b08660ec47f08fe708364bfc21f8df31a470ff47ec43b1a2ee138c08b85f5098210c440f80510762345e787817127050ec68bb84e30bea207c02883fd0856345c9c08fe307623f6a68bcf0d07623c2a681c01307ad33ce7f38fdd27a23f9266ac687199314c425e4cb98be617d47ea4c9fa36e03b263ac37d237531b619d82e3110931a60bd838103551ea62b087a8882717442094c63802200d48ec4c4785da264a622cc4512ea0bb45824c4585d20bac4d54c1985764f4a5eac5f10c910936086822f0cf204543d7876d049a432a5aac39307852d362d59230908f1d548a5482b8ba6192236dc2ed08e2543a0efc4050db605fc901852f108e077c415843a969313d49e884f0968f19dc08b8cc88957062c25585449687045c9de85c5278d03ce01b95ba81db03b40ef80f2948311e495947df89a2133c75147c78f8e295451b846314811f1e3ef87c6966331c46368277199914be2d892490a5d2a261be91bb02f64a724dfc639086925e623d903c92cb0e4cad9494f8eaa53ca44bc22521ed20563b483c290231da496047cf81a64fcc84682070cba50823dfc5cf0bb61aba3d6c485234244aa3bcc0df2b3650b2078c2eb048a031c328889b0f9e03c239dc27104e6375a379d5391e651ba6a978eb08bff17fc738463f885e10b47374623823256d2300c119272a56d22ffd055086241222e0c74b2a660cca22bc62908390f3e16d89be8737185c30c85e685ef396c7fd84251ff10a461488af7169a0b7c5fd4291aabe552c5874251845a504a124d3b9056908b62f085d70c91022e11b957c8113088c09f404d8752057ca1f804b8d760cc2003cd0318e2094463a8277008e09249c38d17193e012c6a7822d19e6188460c8c69074e0e6c1d583a519aa0afc15885ed000e00b40e4804d047e172c1cc808b01121ec430085ff0de21f0c3de863f0522093c3328357062a1cec5368b35041e1df2128c251079e0a2c17b43cf845a4e1c68b8d03183231c41d483ab1a460c4c59842f7845a340c60c83ab15750926116804b1b3d091e21f93f4845b3354681822d193e091c0728c7504a209241d583a726a234fc0258d4f18e250d43d887bd100a092c2058d3908724fd2123c24704a3340c638826f19a909261d583a726a234fc0258d4f045a327c2158d0318e20ea41d2824905b609145ea424987560e9c9a88d3f0096353c1168c9f0856187c681824705ca33542f693792869091e1168c9f07560e9c9a88d3f0096353c66a9435006202c605887b8845b012c6a783ab074e4d4469f861f0792340c63880a3054e4e1c6948cd5057e345c13785ed047a1ec43dd810d045a091c21384231a96350c0e58e2918ea00b4a958d470d020922123cd0318e209bc0258d4f0bda08f43da8873074e0e949bd864305c61bc437d8d4b039652dc1c08be0845b340c6388cd504de0a9c694804b1a9e17b411e87b510e60eac1d393511a7e187c1168b490c8508b66818c7119aa09bc1538d2901464e1c68b804b1a9e17b411e87b10f7a1eec15f83ab074e4d4469f83c9084e108c6a58d43039638a463a8047005a093ca958d4702321bcc3d68a6c8097012c68183a7075608b460c862b05560a9464f8cd500620074638826f04761ec43dc878705ee) (ReplayFast.packedGroup 6 0x490e83a92749e574fb4795518b870629da5c8cb9114ed219e2b98a9886c74fac793401f86c60eac43380590c124fd4ab5914b264249d406f865f0ba2174c2f8918b02ce50348f194552aae0adc1868331223a141c8a0801f211614f420e51418a82064c1cb91409fa33f44587523195b6147c4f251b7a4ea4e7416b51998e2a1c2c3a9508faa02166a839c38120e50d8e1b1807e98c7566c25e4b2b87164662563cac716552a8e0c694ca8ac715442b5856315450d8e84780fd229618249fa956b048e4c8424385d10be217cc2fa8c632b0e0a443e082b311461b5439e876106c65034152436387160d8c3298596a34343ac1594c63aad617c42e8908f01fa0164ab088670f820acc03e940d18c643ac1d3911ca2cb15b41089164a2f7147c580514b8c221ae499050eb8c660d9415250cb8a7a13ca847c059211e0e94112945527aa51a493893f4a11f57ac81ed03d1601421628f8a18a07b147c36289e505d228627f3cfe715a1237647388dd05c623827f3cadd05c62aea563c97105ca2b1a7f0c6250c4e1d4a7efc8e111560b8446e40e1a92203827eec9e305ca2532550caa107853f662e793629fa32d5c176896a963f3f4458f4ea39d460bac17489529faf1a1c3574b1f973e2c7c4cd4fd395ae0bac4c94fd19fa226341758ad09fa30ba417689669f9b27441738c1493470ba44d14fcb87320aba7e2d1590bce18ac8464f67a8962862752cea513e93d1e39e86949e671aec9694f2583964eb2787c4231e493bd693a94971de93c3617482e713692d5e4d08b5715ed3c2609590ac9deb426c1694eab9702286419d8b9e9d53146c62f4ea592b60b9c5154ea3929a279c17689f49cdf129c723c1612765388e34384bc882b036420a4df38d461aa42f34df187224572605c22702112c7e1738adc938327046058b1e9b6f3af426990249b5349d484d4c0b85ce302a6cfc2eb05da2bea6a9c4a709e1350e0b085069a731d1c1694d238eca4e8a68dcffd098a400a66aced5099e3b424e7c9cf136932e635d83349833547c5a882df181526a629884f0930b52d42cb40ab810e02aa1e5c5df0795225644a89a913092d5e1758bfa954307c416b49a985ba0b6c4d44985930a0b9c5ab49bd81aa033c20d480f8d0e0fb2406d4ed056d105620a908a8f9b1c6ca6747cb81a60b5a3e2c4790ad6468a334c4630cd11ddea7b8a0a8d8b147c50546838d8a513227cc29f07a31bac1bc43cb8536435a1e3c4d919a9007e103810100fd0036006842b1f9a10c47e783c71e8e171c7e584331fa6007c1e5860b1d4a18e40518f7b09f20f4400b809f04ce354c84643d1801a0f1c7a3842b1f9a10c47e785c71f960f4402b8d38891718c429b841c87a3003400f8ea5078e3d1c2158fcd08623f3c2e38fcb1ef613e42198fd30796182c11a802f07a2001c68d80a304ce1274298853909163f443bb90a10d06081c012810100811dde7bd8ea51f8a3c242f6827b1c4513e6017826d05120a1c6f58f091f8a012427c45c7887e569227cc16f027112769dc918f0831122e006842b1f9a10cc7e984311f9e007c1e38f47079614dc29c848d088210fc7e584930c16001c68d85b30b6a1d4c103832b07fa50841448dea879708d475283d1014607e40ff805b0132110c32693cb0a623f2c7e8812d004a0f2c245857d0b02141427c84c71542029c4de43cb81f201021e3c00d003e3a9401784311f9e10cc7e9842b1f9a08bc1e380990886193420d909b0a6217647b395671fa2523404283cb1f96013c3bb87cb1a850f1e006849d1f96013c2e383c71ece10ac7e684331fa618d404f93d11fa210e43018f7b1e1209bca1a87b10ede13e41f443c7810a10c40068fcf08563f342e38441087212747e5804f0c060f1c117801f1d4a00bc0038d1b08663f4c7bd8c1905761f2c3e2880d0eee42141f4810f2ace092c27b853104ea12fc7e286d32b35171e218800d1f9e12747e5842b1f9a426c7b38085009e0f1c117801f1d4a00bc0038d1b08663f4c7bd8c1905761f2c3e28777210a559c125853104ea5314ab8911d1f89127600684311f9e001c68d84331fa610ac7e6843f2796005c03084190a72081c2da8cb8803f00342188fcf08563f3424e801f1a46171c7e5843f2796005c20c464d8132110c20c45c7801a007c7a38433001a3f4c2188fcf000e346c2158fcd0f9a16cc69194c50c9a3f4427c93b91ece203c20b85d90ba2171c69cc3fd1bd5203e0278603001a10e41f48d39101d350e60c8f7a9a4700342198fd30f9a1604040401f801a3d1c2188fcf000e346c2198fd308563f3400f85230a6214dc7e8877f214e3f5433b84c5091210e421f8fcb0c06013c27c934507d132e6218800d09123f3a3bfc4410911007e219800d1fa61f342c981cd0b2218e43b0801f0e8a1b1c392401f801a10ac7e684331fa6346c00387cd08623f3ca6285910ec219347e883cb27723d9c31080850b26065411783d10ea618c43839571083a3f5421f8017003e17ac33b8fcb0efe180c24987af01c656043c18deb005202a2326d59b0c99127600687cd08623f3c0038d1b08663f4c2158fcd046a182c24e8fd10a621934a6285d32b361a2c2d990eb0b2112760068d431a4632e424e84f7063a13e47e54d4f8a6e55c265cc60b1a9e32e430d4d4f9a9e32e62628cb89a9f028c31c842b001a))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c162859f07460d5422783148b0f087410d821111a653b4454444f8eb6241a15ec1eb03be08e411b835707b6022c1d18235123a2364489817b0a5225a415894ed0c72248c4a391e7041e1d7432882e3020a3cd4161831483d708dc045844f03d6248c46c894705c61d74a81892d047208dc1ab83db123a4e7c2a685710abe24eca9c894083d7113c0f581df057a0d5429442bd847208dc1ab83db0b0d07ae0ef808b046a07ac15e82c31e69161e35988d083d7161c0f5443d91a615ac49041eb889e10f42cf844f047208d404583a32a7618e43e282db043a46c43ff81eb02a232e23e2c08b11a6249449082110ca20b7c3e2443d81160ae447088dd0879077e1ab81df225e25a221ec8cb11ce54a447141df83be022c15c8237056218e421e88d311c2248c4928921042223bc32887c4887b08dc158863929ea028c0ef8803011608d445e886b043a0df446d88d5087a232c32884791de63cc41388884917b077c401808b057208dc46c8b0106fa3d5a0efc803011608dc0ef892311b20df47ab82e3128d077e4018969046e53d415888fb0c72028c0458235043a21ac1be88db11aa1944171847903be221407e947890d70d5c04585d7046e00547ab82e311b624bc949856b128a3dcc2c183dd1edd200e11c823706ae0f6c468891d047208dc1ab83db0d67245c1088239046e0d5c1ed808b056218e448c891f0ad6468a2c3c239046a0d2c9bf4529811608e411a82371eca3de415d8f4488df0414698446d918e248c10b88c4887b022c15c82db1fbe53d405e88ca873b0b7c492438f8c72488a1abc2372995075e1a683be82bb08840eb408b91d608d411b93f3011623acaa592c3091d022e475835701165114236838f08de22fa045c8eb01165114457408baace237c47583570116057418bc51f1189057611b823526920b42045c3570b3e23acaa58235046e022c0ae839d10d64bac168874b0c96030c946831712210e7647583570116057417681df847208dc7be83531eb905763af954b046e0e3c0ae837b06fe0df44a488db29ea0ac4975935f125e192c2c381df12890576064821b046a08dc97582d10e96192c3a381f903fe4a3448a815d067623220aec75f073a200c87287ff0a9a20b421e843b07be100c2848549127e2514359815d0a51022e4758357011608e411a823725d60b443a39487123d0e3eaa589368117552c11c82ed011646bc435891b1b3e24cc2aa855311ae0e3c49c486b85da473a045d54b046e0dec045891b29ea0ac4051863924810d5e96188eb2a9624d4ab388e5128e193c2d28239046a08dca2292eb05a222f4236874b0e8e030c0fc81f1251a0de4489891d062e4aec4914317874208e411a823705da1d7410c8f7d1eba3cec1aa831586ae0c5418b886aaacf23acaa594452ace55a423688bf08de24daab4c8eb046e08d4a22826d002a466c87e890705d622baab3c8eb288a09b49618235046e00544a388bd05d611b48cd90fc916f0324965446da58623acaa588b708da22f245bd2c311d6552c2428471126911b623688b6aacb15b48d7408b847208dc1b8837303f21d1c04551db8db2157420291da8db7086436d51ed86fe47b2aafc33f2b15552e06f865f01154b0e475944525d608d493a823705a207c43a092c2908f11f442355398dc2215aa99c6e10e4d54a623c856b235d547e05e94f4aa0308dca7694d7055d53ce11a8f34889f0d2411c8235065e0cb439f844ea9db08dc8e494cb845a0ac2a5bc7692ae91e6e105879b230d367e0c88d9e8e5f089c9eb47039ffa131c75847018e061cbc380547b826a29ea8b8c60b051245c2a2cc64f0bf951460e5944d812a47baa25cbbd090a264a82bc7df1d3d389e7da8fbb1d36223c7804931926224b446a89210ada25ea70ece1d07fa0ffc82b4e1d9c4e0fe470e4e11a89638441fc8e14a8970ff41ff9032a0971314825518d899e130c8274fd18ab615cc2b38c649287250c8c64f0d87022e82752ce63205606847614d9f847208dc376837892d3535ca7a4895912a25a25a1cbc1070629fa4e0c19f1685268e4e08d9f134625b25abcb571e1a3f422fec75d0bf93a8e7518ea4a87f230c35286ad25c550b610d9223890a488a3f2c7b306851bce39d86f28f671f943d954298e8e1c9a9f6c6bb0665410682a9041085639c2937d26f20454fae41888872a514f8e10f80bd189d45ce1759172a38b20b43fa8463080a55a48e251878702461a5aac76516a94f1e76884c720954ef6174897a8db7193c36d53ad89863b3a9d1c4f10b314e762448493272b035422d5393856e0acc1c382a48ce31d741718670a70311b432793f0a44347dc2cb4e6b9cd6131473851a38ca20b8c23c91a289f70e7427d87ff244144fe202913ea5b31aec36a49018d764b42461d2d91202145c46141fd83fa1d4a9bfc6bb065d4dee2d185a10941462e3b491289723462c5c843bf8ed20efa9bcc4f10e3e13b29bac7450e7a1b529b4c7450e494d9e0e684f0a6c711e49f85359854e46d2854c21300d242a29a9c22110290f0611092ba872b08841ca83c0a69307c495d534587260ada994c34d12c94c8614787f083bf15440ef46ff87021bfa6dec0a71b794b6635c94588e5b037c39652b386920efa94ec3490d760cc40f790f6a4ef1aec935c32f0c1651b2930c68f096d492623c863d2345) (ReplayFast.packedGroup 6 0x7d4a4851b183ea566a8d3c1f52b1941960fa9064a34707d499c519183ea56aa8c4c1f5279d1eae0fa87aa8d1b07d4346518383ea4a7a8b6c1f5254d24660fa8918a2b707d4958491583ea24528aac1f5245944760fa915aa18b07d486250a783ea4472488c1f51221427e0fa90a691e707d4479509783ea427a6acc1f5212d1d4e0fa8752840f07d41034d3d841e0df4af3918899e307d4acd93f8990728a42868a26963b320c6788b1d0a2a2c62678c51b2a7d320e4f689ef0a1a27ca63ec9370da931e60fa81b1213d2f160fa8f3507e52a5e0fa862f11bd249e9578a9690d300d464545ad80ae0a248e9440d870643920fac40d262207d22d5d0c1006233c2206c1f50b5616b42068d3d178a169e289851f142508162ed85d30c3507d66ac8c79124e07d46418c7c83eb08142d381f50b5a21a26acc2050b4e07d42d683fd07fe45544938d5910d3467c434515997320f845ca4bc58b4e16ac2d68bb507c22f128aac9271a79065e1438196a27f003c939407980f215b42a98a80a23f0adc159910b853e0e62883c0370289440e305861a99070ff41fc8c82a1c300c4065469f8bde1a7a86fc2e32a1d435e10a8a36a197442c519851b183d2a5e61a8a9d0aa62a5a61ac5550ada30d284cc1df175d41ee83d8567295d41ee54b854f15251de632f85ad07561de283cc53721953dbe2bf955880ef004403b4f658ad24392698d3e524f522fe0b78b46915f34c40b0850483bf52145d5855d179101e62f18a82803722bc00d890b120e051c1c988fb072e233445f88fc8037006c0ef808a803722bc47e84771eca006c00a8079118201ac6ef4f6588ba22bc48386f11eca051c1c88f6ea07f10cc7d248e78ad246ba45fc75d028e0dec045847d014e47c2455c6b90da9077e0ef88ab05ca0b7481f88e69157077c04588bf05be40fc455506f80d6375a825c2351fbd40fe00d8015069a01e4a384fdf8da20a327e2c63d110935b62b08d6c9ef31d9c96f4f7385c63dca41bd31f100a20da7b9d1b10ffa21e43384f6f81160b94328814706f6242c47d88fd0c7a55ea7b2d4d704a1234691788d09eaf19442fe4f458be61aba79ac06127093cc63ad91bc9dcb064437692d509760dd26f9c76125b1370606e80249ae302fc05b88ea9adf1c7c343943722d535ae6b592d29adb05f48b7942f286135ae355911d123e44926b0d3e521225692297c17d042214ba6a2c6290bf2182440f800f00220fcc1fa841d089624ec37287530ec222ea058c0e5005a02c44414d318a0649ec35e830a80030004004813a9a3f0d9c1cc4cf78dc21c92676c55d0c9e471266dc7550c7a4a1a65fc4db22d932e62be85bb03de4a42653c569249132061cb81d898e700fc09084df02952e4634384dd22d12dae30582350be61b34853958d166318cc2f34ac98c160a2430d49cd8c1a2daa461c8c31f8925a64618df29293230ca744947918649e21e5c8c3079503ce46180f28737230c1cd43eb91860faa0adc8c302b5251646189cc9283230cac1493f918647e2372c8c30dc924ee46195d6831f230c0c740b9918602e249cc8c3247524de46192e0926b230c8fe4933918656b2497c8c329cd24b6461942282ab230c0aa492591865292490c8c3238d247e46193a6923b230c932491b91864b8a48cc8c321bd245e46191588faf230c3eb49159186494a358c8c30d61244e46190d69127230c44949119186447a487c8c321c12436461910691f3230c88148f391864262477c8c320f123ae461907a91cb230c8374025918600922f3c8c30bcd238e2c0915691c3426c24e903f2b291a3e3478533097d237e46190a70c660faa46ec2cd0565236e01988d98cf2032a0a4c1490731235ead493ca83fb07ec0fe42338ba608ca46ac75923d9234e267904a91a3157489f46718ca219c2467c3ad17210af615e88dc8e7709bc39d48c98dc24552463c2191591231604994b086071794181438f8d7a0e3a45ec769256522d66398b3090c700c443148b3843256223afc75f2ac5105632b8414820b041465f48a9820a3512452c105190121ae0828d6c9007041468f47c5820a33da398c10519b51ace0828ca68bbb04146b745d7820a35822c3c1051ad514a60828d70895b230c15c808b2321113e1089182887b179425642338bb652220a9c23302a50e76105873086071afc181438f8bb651721abc5712a8909e63798ee51df609e46d541df8116077c17082e51249077e676808a828f077ca8f814686ab03548454315848a37020efc14706ae44c40a383570ee60c540458237120a22bc483844f03bd0c560a3823706ae022c459892529ea0ac405186390ee6248c3ad942c83bf0874a7a82b101460e3a0a3c96906ae077c3b1823729ea0ac48d382c50146089c3b185a701160ae40118235002a121c07e908329820a3436588a52352051c15f9198858b175c2ee861a857b022c16d839c83d71d8c91241dfaa0223ec4668239046e0d5c1ed81df06fa23e20efc1eb057a077c4679501121a022c48a82e32a52243a0efc2bd047208dc1ab83db03be23441629501122d0b1611c823706ae0f6c045891f05c654a448c41df847208d41628f4503be0d5415e83150b0e25a4a7a80e329da028c29488d3087a24940d5910511e514a649094ed11690c5616294f301160b8c48342c583be0af42c385290116)) (q (ReplayFast.packedGroup 6 0x51741bb5615824e081aabed57d16212b9e57389ec943b289419c8a1c84e331c413882751999287e19f8339143d0fe61fc8ffa99a3334463856138312563257dcafb14592bb657689f6a4532e749148b8c98af15c42ba8c56ac230624358560f869a0e62906c4291c25409e3ac920c99ef1cac67b8592981b409c7084aad9452145c60649df93be145c556560d8a2e30aab04c6e50d29517614f945d06e93c367868b849ecb3d945a1cb43172d580e4758506a96702ec05a88eb2b1a52cc28281290d614aae03a88e511d6456c2855185842e289279fccf7032537366e68de31e7e09cc78145afa0a6461476745678b5e4aac2b354cda2b61ac254ed15b18c5159e49485650ace2a728f5c5130a3e28ca4ecc51f13b1409e9e593f523d53dc608080f9040d1b0636087529dcf53341834dc58de63bec6d782771dcd1cee343812c8de71bcc39d827d04f63712668ccff04de33427a8c36106113d3eb018f9e813b027420c4eed9e9e3bb4b044eef8846384a6e6ceef1b9a09bc6dd49a59f263dc48138f511e3e40b44d28ec2ac171d1c3944e6188623982791c3fb1e450fe61fc8ff6a58f4ea4963559f939a567a963d3e5258e0fba698cd310d05454e82291531cd956862b495a0abb70ddc0c492b106e5399e1d488ef004a081c0938334960b063caed4afb960a0cf45ec4ae795f60cec5734421885e10847335485a23a521283dc2450199156e2b18c311846156c54c45638ac641eaad0c57514cd471e8e395a10bcd4d9e2cb93670b2158267808f3b04e23e22b03c3a7040d58167748ddaac070fe47cd5601828e25a439250cf805a433a55ac54f15693cbe6ac915b09e122fe01588be9b6b36d479783fd1b7105ae0b8816a9b6b0ffc1fc8db4abff106c60d55fd9cc210ac80e55fb8d7205a2a9ac5ed2a69579607d95e4abf305cc0ba8d92abef1afc19855f583fe428416b55f393e6144c4f755f196d61b52af7c6bf066957a6aef828c9ddf09f413b8eeeabcf23bc1a754fda9fa165aaf2c0f51ab22392a27d44f13f155661bc86e72ab1577e3059064abbb469c8d884f0abb31d9c8d455d7859a0a32ae6c7cb2b971d2c3a086d4ab9303cc15f915aab8b1b9c375839a9e133c2485b55bba24a2442adbc6092b4156d63a682010a1156ce3738378a12b425484440b987fe3fea059c0b30171505e47582068ddb1bb4a0b55af8312081c0918378a9eb005ca7a55ada16e0c72ad5d1b122d156a60f982030205567e0fa83f4ab3748ec1315599ab1a46f40c95595843e074aaa2c70f2a89563607f80f7040d562e169908d00b65642ac4c05b04d1560e8658c22ab031d848c8557d94be1fc45784aed86762bb2abdc3250ea522be86a88ae969b189c37385e68d832d3436085e6aae315b453d4989931a254419d8988aad3320cab3cc07181214545084c839906146c2888c0c9ecb2e5c5e08bbd1eca2e92252c69522b612940b45563a3d20de4aacc6eb0bcd51be372946eaa97456c8b455458e321d4aa9fcfff09aa400aa9dc4d309a2414a361c9cd07e51afe36186bf0bcd54e6372818f0a91547e3188752aa2b13bc90355038d921b3c3a955018c56179aa7ac01d02d1460e8c181bf03665212a79c70d0e2e1d4aa76d48d05ad532e0ba94ca8a03018428054e983e6080c08554e791d64ea29f3d3e927cd535e84d8c1aa99705cc6cc4eaf9d5e37daa60c33b17b552c61218c71040e23bc83254af8ec21c92a52c269127223bc1034869851221a2a48c1c50372081aa25d44b177d522602c95a5236d3b960c890ed1dc9521e3a38147006a03ec039892d125e0dd2a42c169040d51e61d582cd0c1650daa2ec3050bcd516e9508b06a86f24dc488542f8eca2a82a16c7610da9508e38891a6a7f3089408453cf823e00929d3c6f50df63e627ebc5fb09ba3f5a9cfc99312a204d44af47ed8fda2dea9c2c76126e323e439147958f2a4ba2057c1a1015e1ee29a4c18f0a8d4ce60f9820302114c3614f86368a871b942a140af805e1e5c3c380aea5c7187c9b852e1824605a281ac2e30cd52e662f793d881d303a42e18b9881d303a4018903501552e66074808726e602aa5bdcb9914260cec5bd52df91d61412055c03101554b0e35c945aa5670fac63e4f4f9e323e241378f4e9ddb09d413d8eeca5631a3418552af8a2e31822a0c54103f94a9e14183b894431b942a44a0386de0a921e7ca29144227cc1e78a02a53f06340c48024a49b144c5cc45018a024932949c5f126254a3626e85b6a5173fec0b98ecca50f39247cf84251f3949e66df85f92bd149ce7cf95151f4949961a5925ca4330364067849080f7578c03d51c3a50e470c8b742a38546063490c48c38bf2230a929c5f12ad549261ae9118a40b1d8c902524189fa14cc29a875303ea558291dc05f00b6081a917c12b0d264e42916c4e72619489601b90969d9f3b4476784c91da9488e9f29333069642da8fec89317a947e61668a8ca3e303ec07a8c79040d2cc61d2929d23221a3459851ed8e9618441aa83f29e6b3cd40ba81711d053cd66d781731b1d07d60fa8f3496d707d45b549cd83ea27326b5c1f51ad535160fa8d4491bf07d446f51cf83ea567a070c1f501c13f860fa8fe098c707d4631519983ea46623e7c1f50f9d0f4e0fa83d2809b07d402644b983ea12e28e3c1f52b3147160fa928aa37b) (q (ReplayFast.packedGroup 6 0x2e5c508833f15ad16ae230807f2cc616ac00f95e3283f1d2c3a0941f28ed16ae03f933928d24f54b319271043e555c88380e308c2599c7c28f4f2ad617cca9685aaaccf01fcb3196658be25494ab595e2acc7598cb1789eeacc75034625564f926e243ca164c4ba77627ba286c2b30c6a4e4a230d64f00fe4ce49ea94690a1a4c44230450d8b7e08949388c4a88c301fca3493d52aae5034aa9964f13de0d3caf586bb08c22b8c3688c831692598493d92a12bc654942869632acc3007cab585f12c6526a64d484f488c3426ca4b93bb236a1184b19565f803e4a8444a565d8d56533ab27c07f2c9e0e94a3493d5044a49c4b2dc5bf08cd59661c39350acaf0e148d3551f8c5a547a29ec53d09d9595606a93f8aca7426c9dd82b2aca32c3c23f8b0cac9f01fcaf59651003e593a8e3c5ad238d59461a786bb00fe554ca06955727aa51a457195eb19061b444f79311169254b4611847f1849593e14892a108cd42ce859833495c70ea45714fd39fa62b4aa8dd51b161d3f4e59b82df175926c67e98bbe92e739a4214903888f726c423d847912e52cae10f8b2a991b2e7c16d8b3e95c732345718334ac97104ca6749ef80fe57ac4f755cdab020d3aa85d2db055d27be98889eea3db4644ac84a27852e0e624f7c07f267227bc5139133044a1da49fc95870b5a0f0c06790578d960acc1c38a8d1451289e4f78c1b282601fca3491ed003e2c0c9ea93390522475415982b7052e0e6460c950b056e1aac51393790d763ccc19a90570e1e323427a5379a2e20d3cae650578d76560446e8334944f541c571937893df01fc99c85f12c96593c03f946923da007c58195250f962c04289851f13de415c513564f8be2440ab26c8d91ef947b68f68f4eac97561c8d194d0ac932444a798146a3db592403f946900b255ac9fa91ed281a320c2f885f301aa42441aa95cb27f2471c1a74ae3806e2b8c6ce56499ac23d3ab23c121220d541e08f9506ac1b0b7456e896705ca2aea16ed60d05ba0bac59f560d93360b7c4bb5383a9fa13c28e3cf55066941b6b18830c9e9358c441c4e5387521aec7f046738ce6471a725d06d1c963d247294e4b8862108c725506d9c9a3eb42158fb89e9310947d84aefa0da396a55fcaef05c62afa748c6b927053916b228e9111b239140068f48962f11d422f8b16aacf320c5ea5383a19645a48618ac4a4231cdc90852438ec21c9a76ec1f108b52fc68158e75033e3b725a7c89505662bee95094d694df2bec7d24a59a4864a8216aca6f05aa0ba452c446196022c1c5f88b4f08c22d8a9b6d169218547aea4b848b0ea52bee2158e4895db2bb457d436986d24db41874ea9ab0e01fa641c5d90ba2186a4f9c9f3143d30666418c18946f47acb068a368b573e947248efd1d3216ac0b9800b27051f1e3e38bf1067e2c1a641c4c119062c741748a4f9d52293c52a4ea98a223aa2514c7530f9643aa3cdc1350f3527ce28c851d14aa27cc1748a289833304cab382e916392b1660c8ac4ac8b00c40198e36ab070a941d3875306de3dc2ab7ce9b09aa3eeaa73c48908b651669dc8a9526a12a3e10a945894df29bc54743c78a12140c0b083c6a8eb1d2c5ebc7470d2a248257cc72d09112af61718abd0676278a572c4a90a8527ae4f58ae506762be2573c56d13b5287e5738a1f17ae0cf450843cf8a3214741e7543f89e213d425f858317a92b8e10f8914943b287457142bda88a0af24e8c9d11f4d30de61b82e917f114365808b1d1832143428d8c8320af0b6c5004b6f8c562f524e8c4cf1f451f7e3ef905709a63f024c3c9d105be0bac4c349d193a20b745b752f192421162977c91705ad29ce371936494df296416d8a7285ab296416f8a6e80af4bc402b92ef01a60b52415c5df1055432e27a84f10afa12fa461d583219630ac2888a3681d3109407448bfa88a230a266c4cd117d14be2aa852ea2835114a1f436786ce4502636c21518d904e613e81388843117421052eba8ea539a8fec62723f93d462f689b6986b15ac61a4d6f89b235ba66dc55d19b5251e9758946879717441e54cd18eba55ba119c5df0465246ea22891a92275114489427184e23342151c6911ea1035e06b82a29edf1d8c7b751ad88e246b2a22d4450035590e29884d70ba2107400e85d3097913ee2b084faa28304a48a04b47899a2d1a3e7c3ab0f9d31b63288c6c827300b409c4b4f85d22d3ab20c4c11ecd270601989c0a34718948d14c578ace315c552563f8552463aa9dc093054e4d5c012945d8312517266ad53b19a958f698a829f24d158ee27884f50b0a12faabecfa71ef63bf446d8e98a1a355f4586473b8d121cea50ed0d11439399ea058e66ac732f445ce8383150558de5ce9635942e0cfc56d55f79846147c518504f86625194477432dabee08d419644218842454a7aac2b32c620a92265c4cb209d3726b1a8dc91eaa09dc70b56359c2a09dc7a956339c923e7c2188fa49e1f37f413e8f189b933c3c211827d04de3722b18c2b306ba0adab17d09b056558b6aab82af06d64712b15c59b0b2e14d42784cbf8a9632fc5104935a8ca24d2b14c54b09ae28829bcc38d22324de2b13c3fd1fed58967ff842f1cb5588e8d88506ac4324b41cc561f853a0de2b0ecb9d142e0cec5bf561b98ae2ae42b78aa4ac3350dc4b492faac2f0e34152545d828e) (ReplayFast.packedGroup 6 0x4c442d5801f00ee019c03f80e30202015c1e78487281a555c64182050ece106c26a83a5075a3aa489a9157112e0cdc36887cf0a9a45c42d790c322d212f458188e3240a14cc0a89567214e51dca4d928505720bbc53d8a0d175e1e6c5c345afa2e25034641841b003e28442d78b498a2e2ee22d7d1570d961b441d683a5040a038c22692370a664814853956728ee526c15c82ef174913561e7876700fe08146418057235213547a287cd0e3e0ada26ac4d5069e01fc1e782052aae16ac96893791d21135603f8077079e015c08080f9169216aa265c5af1d9e13542654b498d760ea43b3820523522d2496885f31e8a186c383918896930ea4102801f24f6552c36890c30a792c7628b8c1e95932ce416f8bbe8b830ba4a9043cf80ae01dc03f80f90b562b242e091710d9a081436885f32aa64fec97783ce959301fc56491c90b8250348b88c8318962f549c94ac98b8245c402b807f0b560d3c9bc83cf879e2b1228acb1d149e0b7c5088b670a2a2d922e0c05700fe16ac00f889724f6306229ecb9715ae0ba45df405780ee01fc08080f90b56007c29e876727ae554ca0695572352170464191712ace081402b86ad09b21b1ca3b92ef089a520cac182b280af170403f80770a7a555c102810127ae559c641940d0ece432c35c86d5069e4e4c2e0853d0ece01fc03b9557040a432c35c86d5069e0eb42788495061604049eb956722e2121ca0691a90afa10642a692cf01c616ac15c8057051e4a141778ac90cd10bbe8208f2b182621fc722826f0f6a1f4c1774ac997522ebc5a48b868cd32a045438a7d150a19a453d45c180fe01dc29e9557281a04049eb87670b56007c1d486bb24f6559c10290cb0d5a2b24a3b82b314521f0229ec07f0a7a561c2d582750b8245c4625c07724ea12222e0c07f0a7a01dc08080f9075201342e086ad0d9a2b2430d947726fe462441c83612c59170603b85ab003e01fc07c853d02020134a06927b2b9617042444b4982fa498c8b7453d8a7a01fc44b807701f216ac00f940d0912320c8b886d1169249d422d9525272517062e0845a8a7b16ac03b801f00fe03e41a783a924f65034aab853d04eb09d47f3453d8912197c244853d08b6540c2e04c139c6e3b4c2158eca949f293c6094afb9332254428a899495c72f3c50c8515178d289e1598a27056d16aea0685aa943b3f84b2e45ab80ee16ac01b8c8b2aae052c03e8a1d220e4b3c02a8c8300fe03e4080916d143f122493a82a5143e59741594a1f80b2572c97d845b20d6447250ec5ab2aae441c03b807f020200dc03e8a1d074a447440ac1b3102928762d59557220e01dc03f80f9020200dc03e805522da052caa9834f0d76502c5718c6f148644640da85d325fe13aa2d5d3110b56287450f47cf86160c1c958948f070a0d743e74a8fa7a2177c6644a1f951e2bec03f952d1896561c50f8f84989754b454785ab15f601fc03b834f074a1da45088c4b090e46a46a583630916525c8534d4baa5a145c60f93f5115e55f2625c48918960d8c318848b0882429a547c6bb15f654b454792d1191b2ef428f8a10951f54b403f88970b562bec03b845d066e320c3698a8f090e57dc1b18631091611048c84c4b8a3e308a547c41b06c6309460b8a31151e2fca607c2150bf916ae2d58afb181e01fa02bc05727e5303eaab955300ee040407c964b0ec21a8c38d871d0e0a303c18585bb218a122493a893324a6539c1574c0f8e0a1a8c48f95808a83150454e45abaaa6303c9ba92fb1906559c2d587612311303e03f8c0f069e17c464194d0981f01fc1d486bb0be25494ab38ac9214e53cc3e58a72969f283419f8b9295f72bec5a78a1d8be651dc564807f0da2561c50e83630c62122c003909e943b555c50e8f4926fd2d3e57d955709822d3cabe4a1d943a3e125a7c23320d92beeaab95530be2320ca92861b126e59742ed943f09ea56dc10091991fb12bb67378ba694df52e434489ef824e048cb0383088a6b14d425f453d8e5a1274245853c8f8f547c20e46319c9240fc7d145c1969213c42ef8411097d11862c092cc86c729bc7ce4077a622118403b807f226627bc1b193f88a1b18b431890a688f74e7c1758f6688c301fc03b93f9019e59546254275991a0ba416f8b3480ef118400f827513de11ec19b80770a1a43a45a794691a960acc15b89bd29ae2bec60581092bc616b458093510b8208243258eed071a3aac576863d27e11436230801f00ee14344f745ab8be2593c5ea447b80ee118400f89ef08f65574286447b80ee118400f89ef069e1b4c36583a92a3e11eca34850d0566027c57d91c68a1b0a44950962e88f701dc230801f169e2d5a03bc9ef0c5217c423082bd126e007c5ea807728d257ac23d8b0325a6306223dc9ef08c201dc31494690be20af449b847b069d01de03b965f277511ee1d485f1281a555ca9296650c36429c607860b216511867cf8275a62209d21b1c0cf0a1909d623089ef0b565984b3387c72c6609d4a3495870566535c57d94c91fb909d62d587c72c6627bc23096672cc201dc5a785bf08f6594c13a827b25420d8c2d68ef08f8f27bc23085ab2cce18a45ea89650f8e599403f47c78f8e4eec2928f6f00ed599eb3096252aba3e14949871b0e422594157909b2cbe572caf14fddabc62c042e084791d5527d67ee89f4acc7)))) (q (q (ReplayFast.packedGroup 6 0x379a6a1c763240a1b840f991888a0b07c42dd4065817602d447592b70a0a01943a694cc98cb06f46a14c399872157c632555784ee09bc6dc5553a80a54b2225c44b0cc106960d181a51c714ab607b92aca9b3536427a554d8da21b4c30b9284aa83072c15f4097a4ea0abc9b280971b5336a49a84097812e116aa9fc4ad05a154863288b3caa23263c5d682e5166d12de25b90c2aa073cbcb1d54bf9f4e13147d0497d839a4b324b1c97d12c552e634386890d4a52faa55c62b055d525e26080811b6d520e1138c4ea8ab463c8da908d091a07c409f543f9f423e9c2648fa2a85349d43e5848ca843463c9dc872ca22708dc12c82cd286d311e5ce82ed179d2d2e5df8c47172d06d60da911295eb02dc05f8024957f43342b1d4e102360474ac64557863a42b499943578ac6155c1ab42db85aa0df455f8af505b62d2a55fc2e9157d50763ae8d3ca81b20ac521540ba31e5694489957905a14fe64a488f90d293206acb89728b1f163c64053c784d60d2c13341d183f207c40e853ad89863e829d4c6510c9e2d62551caa307314e96672814b11de047c19a5195863e0c8455281fd040d3c361d283a7119d37061ef919493bf494c70849dd93be147c28989dc94ef4f94131826500b6116a467c8cf1e1a29da06cc0d91b814de67f0953d0ea54dbe490848c93431d04a14497d936a26848f3897ca30352ac2464525a3021492287c50f0a3a284a7ccd1371f31471e8e3850683832d0c28c9638836b07040da8206a537264c5df929b08fa2e92672c01119c94d8e7938f5304e6385297bc0a111d54bd62f7869921794a6e4c98b9716722efc10c8884a50b051c32388f90e4d49fe5ce8b7f167a285c6368bce954b081c1b68aa4a4c723bc19a526194fe2e942af8bbaa44f1b84930518d860e473c184807708920e12469c019274915ce46985730ae22c42469ca6b0ade297a2b2d18d11a5154e5e085531775156e44992428a9f153c2b28bcc86af158c1ab855aa0a7282450d837f1415234e4699052910b194444245578ab6155c2b88ab2a41f077c5e84c5795721564559492998ae24a270dc1291c3503b605380ec908f193c42351f18e7a16ea50ec309070a473a364c6c91439471e3a2874b0e9a1b024f7c9ef06150dae04f836b054939c65678a5b06fa2b422a5c6e50a952c5671b8b151ce14076211901ca2ab07e4101959e90cf159c4338c389edf039440b4d1da2aa3dbc68e519b91f21c9268ed1551a393c8e7918db2a2db047c8e251538432483a3f9c3ef07e217643f94f998886081a06ed08b143e03741fa4bdd97fa2f7419d8a3a9f2b3e647cb86f51f2945461898a06a2674dbc4c650e9aa7e3ac204cc0990839431686290009a8705040d881f500492ab69268aac861f0c3c98a8d42a18b3ffc2138ff8a16746f4060506ba0023ffc2198e5a929b4dfc19c42e185c2253281fd3ed06713f9eadb85e71276588a7eed1b1096d3dbe14f85e69e932b6c56f8a5b0fe22b3a7a2c2791645279eb138df885c3279c17089e29de309ec1408db89ddb1bb42cb4ecf83fe4eca19cc33925ed017602e81e49d534004aad8ffa989700646254e919bfa05c475b4ae18bf22b823d9c3450f6608fa736d5f922a1399e865838519e11846ad286109c8b01dc18548df846e237c57e4dc5a6ea56126a5d59104f11bce7808ddf04fe3e2213cc2791b8a1bcca0e46bf8d7e0cca308d41507de4ea430883329a7f4dd48c84d1da44e179a664c60b1a7d2c8eaf9851f0a2e2c8a645c0170032553c0fa4c4b802e064c91d4c19a8da459a5efc62f0c66427a350cd591b011a6e35085c50d352dce3f38344867b0854a884339867a282c19c8a06867b0cfc19e8b72977348ec8e94b65a0ea50845814afd8d9a1b1c48891a71e892bae23f91ae95c3138c1ea4abd80de375a55ac5f52ad52a9603b830c8fdb2dec28b87ec945758947fd4a1f9242114a502cfd10aca2ad2453d3c709a24eb231fc8a70c7e41442188e6c92e710844b9915293e711c445b49eb9fc22f5248ac15717bd0d5e1ab8aa4884b38d42128ec091c752649b192288ea32e4c53d8383175d145694d91dc84e32a0c5e48b9d1ada2f420ddc31f06be081a03dc1c70376081a02bc05728aa016403f80fd006a14543a8807b18e20ea43a683ab074a015448a829111c609c458b8d571a4e2bac4f58abd07c22b8457e83130a164c5c68e491580ae515402c807f01fa00d428a875100f60ea41d28d0911c609c467f8aeb08d227aa471d2f50a2b015ca2a805500fe00d48f88514902b5944239954c8f9f11cc5e7479b8a3e01f228ad31100ae01fc07e95eb00fe1f3c102805728aa016402a8b0301f6447407a80fd006a322caab95530a2a561c9f683f913e614d42f9879a8a2b01fc3e7820500ae515402c8055160603ec88e80f5006a322caab86d10a6a552c8618c1923160a9c8cd85148a6b13d429a84f08f9f015ca2a805900fe03f47a7479ba5de09d22e0c18f0a9516be0c495628b571b942a344d5838606dc10343cf875201dc93f42ef9be2030203ed5410b82281416d8a2a80ef048cb0a405780fa0e9402b807700fe554ca0695570202245440a910682a335640a5407d80ae00dc03b8c8b00fa01542d582bd00fe03e4080940d040a555c883916d148605440a58c8300aa45b49678a1e82a30d3c3658e6680af) (ReplayFast.packedGroup 6 0x4a925f8c1f703fe4bda0a1d3f703fe4a8a0a0c143028200920d2c1a517e131b60b981751b410c261858309024e458a622c7630afe54ca61cc25528292faea399010895b12b45bec91721192cee2b58dbc95f72eb44c782ed17252b9603b83068bc7178c61c4a819b1a014471249df941a2dd45c98b3718da2eb24d0c5f912c70f642c7484b83e245520c1c1830141156e42585510ad62a02225c0650896156c4b187670bf20f54967955a92c7156c22589631342019424985f929d619244d986271a12429a4d0c493258e269a4b1d4e90896156c4b182a9055a01942fc94eb0c9220ac40f82d3211a004c0fc81f12722074cabc496388960aa48c789b9057201942ad88bb06f653a431c83370a9a04dcac98fd9188a189c39393af07164b0c5568a3721ca26845e8455b88960aa4156837b003601942fc86390c8a1d841cb87210e1a0f5449b84c10ab64f5c61981f3130e462430d845d251e53cc6b5911b069619d45728ac113be2bec59d855f166e258c5c98bad141a2126035884896772f2c5cd8b7d142a31b459d4afb9ca23c0c8708fc08ab701942fc844b055a53a497f8d7f0e420e34378849313662bec560855a95f701942fc881f0022006c322893707aa112c3868761055253a415c918f07a64eec2f38c45231e0e3c5568afb05da2b8a4d0c9a105da08645f590269343265c4c594f913211e4e7af88a11f5d1c9e91083988ab73eb474d8fbb1c9a3edc78091190bde06843c98fb4889701942258dbf295604da225ce2700ca17e43b089a11b7e1c9c40f80110896573c2ad94288e4f389ca7480650ec21c9c3a484930dc626842fc92ff103e26cc6bf8013238a3eb4aa68b1e9c4f01946df80650bf2542c03285f9266a3d747e6806529d217e497f95931366389a7aec0650bf2419c324862b1eb94cd62c483d4a0cf01946df80650bf2006c32289370e161d8440f9593055e00440099335163e2b048c4834b052e0c1c9fc4fcd80ca36fc03285f92a161d84385917729e2124a7d6cf011f763eb4b264a77a0ea1cb453b4fadaade3eda7aecdbf055d184e4af856b13311156229845500b6184a713ce9b1bbe05c47134ea5a0ce0092622c48f13723d7474d8fbb1e0238b47d641a5834a3a92597cc451f9a2cbaabcc4f90731558e8e88064a3d347a41cc43d19b3a0f42a9ec257123953fe48e826a87a305141cc811d07a153a6adc806580ca50ce14580569227244c16881f92b654ffe35c92b6a70f06fc0d9911ca6f344fc94052f5802650ca4ddc47508be11dc4dd528581b211628bdc3a7060d2d760c7854a94e70a64a9f49dfa5ea2a1234cc6790d31238e99882ae8d331a6411e444b94e61c9a0d7c01b271e056a04bc05929b5019604b806515960194a9381af26f109661d3961280cb096431c8065020e4944a3594e905560ab405e81470be2277c4c393f30da21b4c365918b0c2e3844af58fe113d62524b24928522c6192c225854d11c6339ca7f86b091c7527489f88e3134b2cdc5c982e31759238e47189a516ba1f3a032c25900ca0ab4ad487ab035f09642f8898705524fcc15694012b52117431c864507261c8438687172312429c30d953d23520d2c581949680cb019404bc0070f55019612c85f1130e025c15593f301fe4724032807d22f64f5c28e8ac480cb09642f8898705564fcc9bc814701fe03dc03280bd0d961b448e486450c720d2c30b9387286e06bc9ff538781464e1a9ffc45d292d025e9bc86cb0da609642f889872b524ffca929199214e46043718096a7ff4de412c9401160617c4ad48645028e117431c834b0c2e50dc9ff91c90206503c113865f292f169c93f53798d961b4c36881470be2261c12c860911f2525c05182ab017a4fcc9bc9387857e4e1c866812127f1525e36586d32b520abc85393790cbe0b3ca07548185c62ce2a13c7632351502e1719246a5eb29b453c89d518da29d294dd18f281d1dd61f8933284b31dd4a93877513be0964154834d1c220fc44d3929b258f1b4caad808928154a6e1548e1107e21c84ae7940a8eeb096436986cb0eea0e941c989ea8eeb1b2c369929b284e096436895310d961b4c154928f0be20ab400d86f10e421c3424989d10b7607cca7991890c364de448f826d281219d43ec823f1f4e1dd43db529b84b20aa49478ac09f372c0c28b89809a8728644a882e513f12b2e6ed83fd1f35261e143910292eb261c5658b2f05ca25d233dc5b50b6601ec1038d1f0ea5163634192c684b317c412c86d30d964a6c324425984b2277c143801b066e1bc43228d43226a1634368839b2a4e506409f8e110cea07c456091b705a249d499582970cf61f64a4b92f5293252048244d4384b2350c1a695272953269ca05c51f1305350e4d986450de209642f8801b0da20e6ca0c8e110cea502c15587d925ea412212cc2592ace096436584930ece17c430d91032a4a494c6a1848d000e46248cc86e30b7607c422d9331012d096624982590ece1b2ca13cbd52537001c7f0467b83ca0e3c33d46c189d6536425f4259892644d431c833704b21b44aa687730b120204560952d25350fc68c7942681b752a406d80df07e109661d5801b0c8e19143b1848d24ea197c06f8259123623e4a1187270d8215fc3ea5427a81656942e79426aab71b2cab389eb074e583a88bd1171bb553367838f4304e6)) (q (ReplayFast.packedGroup 6 0x4944339867b2c7a430c27888c08ce749d414b866988ce233c80f436ba33e1b4c3658147066e122493a836b088a429c04d867286d7122407f80f7017a051ca59836b12422a3499a8ee509ea12e447f4539a33e02f436986cb0696186430b92bd04e20a1c1138c252bd616ec07b85390f960a5c48d86690e8e3b9c34a8c8b279514e636986cb0a7219eca84809a8cf71b4c0a388c5214e19ce68e863326ad19a613687cb052e233c7738db71f9250249859024895f0accb18829d052e13e43308a2886cb0acca00960f043e4f849f1836484e309c48e48271095e041c22e93e906f60a1c19b83970cd218e42f880650c8a1c8438b870d0552420c8bb918927e600544a49437069643b432591a9293a156c93f93f12a1519a6138838d072e12bc083845d28020dec143833728260acc2e6848924ea185c30c834b0d961b4cadd89110a9a2a343178445002200743399083060e5074334950a8b9b0acc1c69401044e520c1b2810284e34af425787ab28020acc138821f27c24f8c5958365a34246ac8534271895e1eac159825106f60e64b188365052e0a7c08387ab08ba0a1c19b86170d96429c1cd864b2236198434a9115092a53f4a4e91bf0bc6542c97782712b3a4fc431e93f6895f467c15380bd066e173495e86170c320d2c257838d0cf62244928874f21aa23fe86188c18f9e3d923a7c74f2a3a5562448c67b08ba1d3e2cd8cd51ec919ee27a84f121aa3bb2257c6d30d960d2c30c8617257a17348cf82ad017a0a1c19b960f095e3cb407187cf28323d4c70a92d7260512be15393f3055a02f41bd80ff231a19ec25788ff1182146c48244af8912117447c95bb122224842a68593088a1a54a8584af0cd22b2a33dc48908ba0a9c9f9837b09ea1534aa284452a162b2c33494b301160b8c47d4669a9262ab22e6d19f050e0a9c9f980bd016a02ec1bd8337044e309495e86170c320d2c36586d32bd616ec22e80f70a9a14e43a783990b5e1bb42cc84f11cce12542e6867b11d6233448589031ada23ea2e6c6ed017a028c325874706f205e4334916f11224fdc5d085cd17a545be107820b141522460d5879f0f42210c3fc916f11222e6a3a7c45d044e4f5c90295450c960e143a790c3172e52045df8c0f14214ae63aa92b8896312c42cc4c25844e0354243810a96b72fcc61282e316b51f3eaad84750f9d556e5d5847f1759555e30691beaa9b49e403250fb8bf20192306c60d21f5550e2118faeaa77085c10e8a0aaa67089c0328dbf2126474462782af002218ac152813729cf1b8c91051e9854e47a21b5c0f70ea6539c1b592aca6b31d1c9ac4ae3955a2b8ca49c5a72925542e5cf90e5179d540e5418135142d5076159935106c655f45c98a7b175a28345c39543026a50729d3c4f5292223aca8146f98df24e9c7e155019f7e1bdc7e0407980f24fdaa7ccd8b02e2304a129c2bb009e094aa78c21f05a94e2e9c58c54a97b320c16285f12a4a559c49b9198a9632efc5e094ab8c7a2e92a52d1af17252be63e38af8a9371d043a38724a0bb130c267905c9b97555c6e554958dc61d8c39249cd939a0fd28d0c0cf234119eeaa2867a95170ba45454a03a77229da0fec6e3295d026e04d81fd0c66280aa40cb9729022efa9c5d4bd181142ae9c590aaa90f08d40318024a8f310b48115243a93651da8f0c64f23c13cfe0a388f924850e261c48f3e8a7301dc29c52f781b6508292ac74324a94ac66738e10a49b339c5654bc9a49a4bdc5e4524d975e55c45d54e45a56246bc92645399c8a0e148b5409d8a720272a39c8cf275d4fe603282b2a75f57f48114e679cce13c216ad3af020d052696a814885230b54148856b16014fde5a08bd305c62e825e4ca870ad62f42579cd3d15e5156e2ad8bc8a79f0e949f490d32b354ac659e8b9d179e4ac454153afa92a040a9c1c6b128010da6103807706d1222e44587971ba54ac632885cc97932a0c5e4855f1755483e35881029ddf0a7c1584e6199160fda70bce612045384e7778e169b8f58147748db304de371a6c5ce171c2610ac6c544a7803a129cb0148afa4f622ba707ce0f142145ee12a92749137033444d89aca2d745ec9584f0f836605124ebc94b13ad3bb6776839883bf077c90746f38de63bc67788f0ea13345341cc4be797e22c0a5e6c3930e3a112a596c77301010f4e4b4893707a52ace01d814a953307dc8b545518db21b5c5f341dfa132077c2a88bcc924f56845968a6a8bc7178c4938a99157215745595335a706166a97bc5690aea2a0a977cb9321ca2eaa596c56b16594b1e2cb94fd2c114a967368a10a5471914a1b528f8c5258649894f2384364e02752cacf15be0dfc568455985fe3a922a9c1750fc9153e2a9854f17a215645e44c5783f6315a54bc5d9152d30d67918f26835f4cac0d745e3986a178a22ac72d08a90da604d8368a4431d8ca784d23a88a4bba2d7c0230b5d0dae31a836a965702f459543898712348a1e5d4450795458e2a688a2a2ab08e49e75067846e5402252c1ff09493f3611b953a9f5b008cae44f5d846a529265fc6e5197d393607f95989c4f08d4a3c4b318ed22cc23d2c20d0f49235e46b8ce69c4b1b94b144dbd846a52c263cc0f5290d315e0f68c78952f08dc54b44fb841e13ea4a2c147128928163b0960087cb0f945028c568aa7154c5de4b4d969a) (q (ReplayFast.packedGroup 6 0xabc3908aee81f701dc02b86170c3203f403982a101f655848a582470d9a001c159964913d5091e03b80fb048e452c4e582a100ae0a2c07e818300e601d497d86d50ec209445f88f711272063c2cb85e31ffd03ee150807700ae0a2414580fd04da038c07d42a180ae09b4150828b0512185c30c807700ea01cc07e8109062e08dc21c80e3000e396c01883050cae11047fc8817015640043c3890f0f7203d411f4305846e4e5446f809f0c6a45e46d493b9004a24dc373830509690c5e150823700ee042402b84390516185c30c80fd00e6038cab0914b048e001c72d8ff9122200c440b825320010a8602b828b1e25094e4159066821301dc0c1848881f73c4c7b580fb0b86396c7a68ff71f0a021412940fba856396a07ac5ef200501de02b828b051201dca3493ed02124fd495e818316061fb41fc407988da0a8203bc057257a060c18b843d00ae028c1448183062e01dc3638079057e1b340848619257a185c039807501ea2bf407d86a312d2247ca8f8bdf05621c7ca9c846706ae411207dc0a3057e015c03980750d5e595ca01802523d231e433440f580ae028c0c1831700ee1b1c03c82bf0d9a03ec07a92bd0c2e01cc1f586ab152e3f8415883990d621bacad7407981f603d402b92bd00e601d48668081244a591c01186ab09ce0eac3a484b31e1a4d2469980791a0101de18b810927ea015c30c861703060a24145846701f603d403b8007244901de28580b501460afc1bd8057257a03ec07a80a300e601d421e86b1055a0a9c7d6807727e616bc96f83990ec24dc42a68ae31c89142e05a814701f603d40518057257a01cc03a826d11ca3eb496f84670a16356403b850f1f7645fc29f8f008a1f430c287853f1e4d143e82c90110a1e40b229fc5ef047a1edc436869d25fa19dc7f2450b8e9a08046ab8d091a4e34bc285850f875e456218bc0f522bd042602b8619257a185c144807300ea49d406a8109014603ec18b86c70a1e00740118fad2c06272c8af802301aa4bc434286a30bbe008c4878fcd23d20ac2287c10900ae01cc35880d522be015c95e8183087912ce05182bf039232ca18bc05705164bec18b443d828e0dec04588fb11fa241448388cd05c654a218bc05705164af430b8109062e12cc03a807301f610f401285e10c32572c9ba95e306aa272c8a586d50ec2143c46b853f21dd143e0a385e50bc208dc28381f706f2143c0e793bf1281143e1cc8146896708e4472843dab96571a18bc05701aa01cc08480fb003a028c7d680750c32008c18b95e31c8e272a18bc74b125e2f5a084c0d500ae0a2c9ea94692672042410f8317087a572c02b83170046578c4e5850f0966391a287c6190c2e0d541cd91790c520aca21ec0230c321b1c366843d06aa469ca8f839a887b008ca5c8920862f015c1458183257a186406a810904120a8447284152672185c21e80570516060c30b92bd0c32035408482090542239418b805711ca0354084821f257a125e159880d053a0e6221ed43712d2572a18bc4152672243c32495cb25450a8618b94130c720a844834317862e248a150c14706f6022c3289034830757ac24393f52622015c14582890c2e18640c1843d046e0a843158937121e4b42150c767090e460407c80fd0f82001c02b807500e6089c1e285c1213608dc3b3849711ca0a8414c893711e64b4224bc37b0a9a0f3c6ac807722b62d7451485990716242c34b850f0f0a1c0c5ee8eab17261d542a886fd113a1fd45518a231466125c51a4aa386762dd23c2cb1d1461143ea1d8c130a1e1e12514c71f1217572c86187cb121652041b1490b96b655f22e0c2370ece4b3c9598589221510f611b92c30d722c0c96882010d0e2f7c2f3418380ae57ac24380fd056618643b39181055e1c8403a93f5262609445f3818287a3145c5fa4183a622001c02b95eb01fa0acc3b38619090e460415787210c92189ca75882b04a24c4c14493f3262203e414583c5044e01cc03a909f0b8233c40c18f85297e242c96783d10879242e2cc81cd1d321e160b98a108b8315f4aa585c0830703e4113805701fa0acc3b3848723020abc390825127e60f1467881831ab2430c485418383062392054c0310f0a02a2129c60304a5242e79794808307060c5514903a08e40e4213904491ff191c30d86070ec21d4c38286d491831d04b054891872650ba3a7c5f1286d19ee3048d288b9b15f42518cb90b761d14a24458dabba432a0d3c20d014e069a257d2750cbe55ea21ec57d1e5e399a1b2d3e50b1909c613894e904e218641ec8365020e494425780bd0076186430b828718f6020489f8d9d056210f433d44af820e07248648081227e39bc958436584e20d9415b80bd157d0d96138871706ca087c0e692cd05a90d96138913f010231ec38b86d30d960a1c1598a290e8e55841b285cd2b0a160c1c68af915190d961388717280244fc3658c7b0da60a1c1598a292ac22c0ca09862f0736185c88d93e90c320f641b284af2c62445496388a3146d1c5e0e48abe887b034c3e5843d1a451c3639f8f468ce754ec50b8215173914e61c882b686d71624395427184e2051c14392bd06961b2c369836b0c723f841cd954d00ca1174a99919f22ee1224a00946724ea525a1b5c271028e1b4c30c861723360d2c95e8287066e203415b80bd0562467c796853906d6) (ReplayFast.packedGroup 6 0x339cab092530d7224443d5828c80ab536c996805300aa52426e5c24318e24cac02d805f29211af635e946e91c74ee44714db783fe0cc4ac44d6d8dea3d4237ccf950df254026abc0b718f5277e32c89de9a6748d446089109a5f37dc1fe8ff0939f4d2c9a689ce9a53467c00348b584da015c45a4d27a102001a690c07713653476931833501765002457c8af0975342606983169a0352945d54cb981b64a82659c11d1e1d327e0b88b468e9b1a343a64c79a8fa296a62bc575129d30a670b901e97e31da41a492d8913348f444c428380de08543ae828307712f763b08cf697af2e4c53d837d170d2d6e143890a969f059c3ba4b1d8c4e427a45fc4d103460012386c31106850ec62f7802d04fe08fa006cfd5262237d445f8f810e1a3d2c788826f169e3fb400687b1286a2c72006c3b11fc60034788870d1e9609bc3de824b1fb633cc7ea43b187622c7658e8e58812f03f404b43b1969e3fb4788870d1e9609bc01894350f621ee44028787267900367888b4f1fda17b43868f4b04de2c7472c800d286a1ee43da878710e60ec47f192e301550ec63868f4b05763da49928fdb07623f525a7cfd51b7e39647ea95b90e1a3d2caa48df5008e3c44756817102711c365958df5163a39647c08f11006209f43868b458f7208ea386cb2b1bea1c341fe8fda8e1b1e1c5958df50e1a22fe1ff8fe88e1b018c3058fd507ea56947c08b1d1cb22cac6fa80e51e2234846799407088e3f8c05880ab1fda10a48fe8feb0d72488cac987530e1a22fa595c28900ad2c768cf8fd4962b0c7485b877495f314c49dc4ae3a27e014c0078c57037a447254eca5b07062b4254bd23b2b2128a636c838122c9288e3e3801d18c527f61768c9f116527ce5c292971735277e36f920093471174233920b13650e5648b8a8c857f0e541cb88ff057e25ae0a387610c2e18648cd492f80ee52b215fc5f311fe0e541cb81470ec2185c355892f11f21ca48bb896b0146072c15882bf17bd25ae3b088ff072e17cc0a383950c2e23e4394892f0ee625048b089b303ae0ad45ef829b158234224a0c21f124523fe1ca8397028e191447f892f8d460e6a491c07705a923fe491806511fd248e49191d091ff0e5c323839511fe185c79f48ff872e1c543228647028e31f21cac773125e250405e896b0c8e0194155839528ee124c4d9910305a6225468488fe92d70e5c4978941017a25ac4d185f3028e1dcc35189df1266245ca51955093bf051c24986c70be62444304807f1c21268e051954124a9268639f936892d725041cb956d017a24bc3b99131092626cc7cf8963934614747514941872e25042f882b6928324bc9db806528ee001c47f492fa2ee467c2fa8962924736fc4d044b7a46e12da487c06b12d5242e2fa9102920f3b4c76884271d9524162d185a1185123f639186df0dba0e6a47dd5a904e1235e018932727b5234e26091690ac923361d28247212d1f060c886ed2472081a3c2c3f1115d1d368ca89ee8e6b174c2e788d327211b9e86a92d525051a866e590fc8ce74644afd466983961a822e0c5032b6a15443a945af83ba362c1fe9031085639922a8c533153914fe202878b104e46b229cc28924e9143e12192748a1710148d644b58d76497a1dcc2e9067e0ee2259c75d13e5118e32784631f8911b61c591d887f3015c083431780ae042a182c1cb157d0a8607b8c572b190a563b9907e848f08943b483c3006e4af401d8349279e091c1d290d30022415a123c03f00c9063e032853883070054011814a82ab5524032410989b633ba07dcb4f15a503e6310829480ef015c03a8619103e01dc07c8057257a2e4a03cc2e30e6a19c203bc18301f228dc07d80f900f201dc22e805703060a241459415021249d45d58155031e3dcc1bd87c0831f530451c4155968a0cec4fe41018202435c5fc4101843a461207dc63901f201dc22e8057257a060c14480fb091249d44ef40fb80ae0a24145941501f2060c51b40f980ee015c30c861703060a2c2448101088203e4989862901f6586207cc07701f203f4159410181f201dc07e82b301f2015c0c18077091203f430c92bd00e601d40038101045a53ac9ca82af13962fc47b889392c41040600380f900ae060c03b80fd0c32185c14580fb055e4a8c38e95ca81f74af40a38397087903e6003823700ae0a240c18077091201e430c861700e601d4145824701f203ec49995ca81f708dc24489210cae1d0493a80fd08ba015ca758f2b11461f0407d92b30b3503eea7583631146458c33a864b257a09b40718195071607345469645010602a49fb80fb26fe1a249349041162a032a07dc6731d5618f49f8927e81f3015c03a80730512185c30c8077030612241238237020203f4145830511be272c8a5891104a6228c07c815511ae2d749b387c081f34dd42cb818f0ca501e603b80fd00ae186430b828900e601d4145810901f601e400380f9048f19ec794830481f3001c11b943b20ce1ad441586a32b96244203cc00700ee03f41598079048e03ec03b810901f203f402b8619030601d414594eb262608b49ca8aef055e272c5f8807b211d091e03b810900ae186407e874b22964e5498982b280f303ec03b810900ae0a2c30b861901fa4af40c182470e96452c9ca82b300f24a3a123c247287641ac2209545028e2442123d6490882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d7ca07442f80ee124a212d4c5088215fc24443ab9d7a17e46df82af25b63af42fc83d5084a3b1435583aa884b3af46df82af087617e41ea85830b124ee4249842487573af46df843b1c6a10bc2148ec31d82124c62288e2875353ac58e43a581a60a5c16887d704aa02ec02b93e886ef0a5c84682d104ae1d1c919961106ed0dc61c69494853b0a5c1b881f91131096600387410e9627ac14e418d8e8e09641bb818d031218140a38025074e38ec1d243a784ae54fa14ec8cf06f60e9212cc297053e55420e0c0070e821d2c1bd89eb0382467c15b41c1800e0a7422087410e9627ac32f875106f60704560825929ca0d8a12cc29d0382197c1d441c1874e0a7412c86570c0a1d041bd8147090e186495981c0874f0a7412c941e853b0a74aaa80070e821d2c4f5865f0ea20e9c560952724e606bcb1943a7853a0c0432f80772a4e30943cd8b6c853b001c32f87410e9627ac1d3829d0c0a1d1c467837b056e2034146919f2a4e2b0430c91ff28ba521c70843a78ea20dec988807715822034a779632853b001c1bd87410e9627ac15b828b0cbe467c36882711582549a12cc0070e821d2c4f5865f06f6111412c828b056e467c3688271074d096600387410e9627ac1bd82b7000e233c1bd87410e9627ac158829d0da2112422281471c52467c1d58a9d017603fc55f88ef256e08141038259128214d45a143ab800e467c1bd865f0e821d2c4f582b11c520ea622283a795822b2a1d2c60505623bbc14b86608407178c3a8902a8403130434d41f382de0684002400799320e941d583a9000e08044d381f31c8a3e6a0f9c961074a22d400383a70e8607cc2fa919f056e080c9eb90da92c3326465a800718e2090caa4828d0da233324a9c95312c2275a64cc077193133361d28cb5000e31c4121844b1e1d32d665a83ab074a22541d44cb580ae3266003919f2b5122d68bb800684070ea4003820303e60eac1d2867f29510ea61d48cff116a1b4468948b5999a326465a85ef09a622d45cc87b7271221b4685931725fa33f264ccd271a2633346948c9924fa33f4003867921c2133c8c98d0e87530ea419b92fa87530ea41d28339066e001c638824303e60ea41d2828d249e420427186ab266e32d4687957f2c3a05cc9824f0fa6220a3260cc60b18313a264ea8a5b00d2257a1a9c06d00de2552160c6f706a60b0217ec1c5012a14c499182530c9a177c9d342c185820bf248ac117215505660ac89149b7305c46ec4a238a6253145114425884a3b0a58bcb172a3535fe6bf8e89005636e274ec753040a320c3774a1d860e523c50e812324e12b8674095491b2600b457080e722ee564c2608e9d0cee032a786c0571b252a3eb2184d707ba00440098a8e9dcf17b49cd883a8ac7072c2b1922c9dcb09fc9834ee38bda3b7a770ce4727553b7e9c4887e9db700048674ed7a19e00243ca4ed5a5e6127a2a0c4d7240d07ee0fd85409d9734a4af24ae3807e4d02182cd2906091d266948ae2872b08dc1ca43b9842a0ee235ec3a72b5d129e00984a68d231d2434845e58bca1af248ccd2912311cde3b1873696fb0634b0f426384d2176c11a85cf16fa098a252c2010949037649080dc95fb17cc57e4ead8c5a446a632c03b18c93a8e1d591128307060c9d242db875a0b6a598c3a72bb515060f685408167087c0594aa5846e2cc2256d44509591a662f786988d231a445524abf9a522afa35ec5db0d790176304805c9d1b051c8cd48df8be6237a733c9692b09399635595849cb3089c440c57d2afd1cde37094dc88770adc2de82ae834f03240be8405034e1e7c413884308761cdc44047a582f61e92550c03f09be46724a9c20b041a083c4a94a9d84e20d3a2dec0770b7a0aac08345bd8c5616f45ea48ffaac6572a2dec2ab0b7a23fc323862b046e23eca9248ff8c8e0aac2de862b046e23fc47dc761126e1b5403b88fa91ff191c155862b046e015cad48761286e24dc8c4860923321b848c093b927290c0654e8ade84bb0c042f3825d061516f603b862b046e2dbc3828711055656a48c4896887a7034c69142cf8c560aac15482370be2389c93a85bd11fe1d043a382cf07a62a8403b940e9543075c22595ca91ff18ac1d582370c2e1d3a2dec5f10c56389c14b83ab055223fca9294bd0ec22a84a1482d70f962d5c5eb8f9303e216f44d94e3b8c4a198270bc0d3123537d61c386ee9b4b31ec8aa4da19b7e01926bfc02d00663682663ccc70eba1d6461d4cc797f61d545fe494189824db240bc2b72c2e0aca32dc65b0c12114a30ad2750c2a4a82129d3230a62177c32684bd278a456a073ced50bea207c0078df5233e35fc71d8da51282039c1fe83ff1dae3b7c9e5867b04a610e476d88171dc524fe876893e81cf038c07384931dbd25062fa881f001e467c6fa8da512823b8c70b860907ea4f2c92991150d724b441a6844a928317d440f8011001e3a348cf8e3b07aa331c72c8ed70c120fd49e5861b087209b435c8767286a17343d887c7100a250272ccdf507fa3692722c0392455385e1fe8ed69beb4c4476a494188163b6a129c5f104a601944c38df484a717c466383fd1dae3b54304919f2106474400780151bea572c67392a30d72094c96887750926250492d81670bc6423c7704df7a7ae08a42254df58bf2019c66383fd103e3b5c00780150c12) (ReplayFast.packedGroup 6 0x30de00395de97fb001c8c14bfb800e5632361c0070d852fe6003942297ef001c9204be9800e50da5f0c0071eb92f160038cf09753001c5e241f5800e07d25b5c00716d52e8e0038d6a96cb001c8e740e1800e03825abc0071fc12d4e0038c62961f001c8cc45d5800e175225cc00709712c3600391c495f7001c8de4aed800e46c2551c007234d2a6e00390649517001c8d14a73800e49c22d4c0070b51297e00391888f57001c3d5468d800e1a324ecc00722b526b6003911c934b001c8534911800e2442486c00712192616003909e91e7001c479492d800e425a462c0071ab11d4e0038752840f001c10347fba522128caa347bf80ae38420c2c5f31c5e001c3df85f3046e2f7c36686170736469c34286870d12575c9ab9551118a0a9ca2e8a9503da07dc0c2828d25763604196933304d6003c3fb944121651fde2ca88a7168622623f0c007059a2daa3dfc5f30f7e186a1f2c3e5256a3f44629856d18a110362b68211243e441463443db84264822184c30907b50ed61448e10872f3b2c02b435b800e1d9caf84319a842122217ac3972ad90626008840c829f0e2c08ec297056103ee07d89a5128e297a07dc14f141a26b45c9835b14be26b44ec8cc7134a03ec10a833b076a1fec3fb87e10fd6062408e828f14f62e1c90a8bae840701dcaeb411d934a03ec52f833b135a2764663821506b60ed43fd87e103123f2c19d8a5f135a2764663821506b60ed43fd87e1134a4fcc07d82570312511405d80b50d6204744d2918f236a196487c833b198e08541da87fb0fc24fcc12192bf0e8e034ca22839905ea089c07f94b5130a119c10142f5800e081c4758ba6823b0cec52f89ad13b2331c10a835b076a1fec3f089a527e6090c95f80fb031204741cc80e914f62bb46664189a88a0a5c8f293f30e8e090c12b831905ea0de449681890d624fa21adca5f135a03ec4d2837b06ee2f5a18dc7fb0fee1f843f5835b063527660a78311135a269407d8a5f13b22f5c53d8bad141a2e4c5c3916f0eba2a8c1da87fb0fc229cc12192bf174e1f8c5d18ccd01022e9407384cf1a7929ce4d68b9306222834551916f175a1d741da87f70fd6269407d89d9170e4fcc3e5828f0b7a1d043a391dd175203ec4d287e32b0a23242a68ccd1a79053e0a78b7494bf26b457d49d790b61e8442c87eb13ae31a251cd4e1056d27661c683768fc71aa43518e16879f083c512414f81f626941a58255029e0f3c3f149ad81f64af407d834d0fc50dde069944506ed0f3e069944524ba09541e782990f962394aeb494781a624ba449caa317251f8e5068afb078a147c5d54667a9b60aba332c0810a1318649594469ab4a3842206c01d14e50e76241846913590966a9e8946820315b420640fb81f62b4c4c782eb175903ee0038893134a034c03b80fb0ed2561c11290d3112e467c19b86cb0f560f0c9ac91890ea6192c90e82a705a2090c83a8b6503ba2eb45c38baf16ea2e9c33287e281f701dc4d280d311265114a568a5f15160e7405180bb016a199c2a680fb21fe089c612876702022894105850918d22f848f28259144a082c0d681ab196a05f472c8bf68a13001c3cf88430a2e2fd435c88eb2c06142424a9241193104065698007041e0e0c4d280d3288a0ba451c833f28621ffc3d38517035630b40bc941681f7199c2a6839d0146224c5458077134a034ca568a5f198e04045868b9301f62a6c8da91e3051e485c5f4466791262a2c03b89a501a652b452f8cc71726576458680fb1536224c03b89a501a652b4aec89d914be2a2c5c98383073a46d433382a71e4209f47054a9b8cbe119a07dc20f243e219440080fa873b001c4498a8b00ee269406994ad14be331c15c82cf290611740808b0d13b216c4432880101f62fec512839d23ca0a5c3a5874105a227ac46e439d8b62216c43787a110b21fac5eb8be10db205ec51487f1259231a4887914f073a4f4ca9b92fc81f70e0c07d83b495172a6c5fe49d9961a297c4ec856d1535297e5458a5e961b30dc5864a9b98760ba458849d993b22fe2449c89315362e4a578c6b925212a6e56982e91759224e8e48b57226226944b286d111261974a918b529127001c1c988bd12ca429c44888932b224cac9a24a8b95162a6a333cb1100ae269406994ad14be2c342b68b0f0eaa46d48f1828f15e243443339072934b2694a884ce3800e1b2c9218e9c934b269411292bb1fa533365068cb5826a2e92258c4a70962141a64cc52d17ed31c628b8c2c97471d8435580070d721b5403b827096db4df458e86b10082009258ec01305fe413a4ebd1d72429273e73286ab0dc21b7436047f3887e1fca4b0c9610c6112ce5c98bad174612cc4c74961800e0d8c7cc963291c707e4221854a8753001c2f987cd0e360ea245ac11f2459226680d83fd1c0d1f5e1028d2311291e6e18e8e6f290d03a675e919f1d7a38d407493111b3103a674280e91d8e1e6c4418e968f371e6c1ff8ec28f373af43dc87870f6220140748ec71d0a00c41fe8ebf19e64cf476043ab99c61ec2167c077020d03a675e8dbf059e03a4761843b092503a674b8ebd1b7e38d498882cf08ba041c4dc843907563b0432d952304da03a21d5c007262236640a38d4507f63afa074c0e91d090b3e75e8dbf0bf23a5c89a83ab08760abc96d82cf139d1d0e3148c25137a)) (q (ReplayFast.packedGroup 6 0x47441ec954909820414452873115d7039449ec5ef04fa05c476b485390a617c403286490b46167c3b088ab0daa24dc0a3801b29a624f2429c0af15d6019429486290c5634946a08cf5011a20843dd885319ad2bae1de8ca0927724ec4f04ae7898a3522570d5d10a51214e2f7827b27b502be1de80af0a511f162f7938888df1eec42a40af8b42167c64d8ccf015e11bc68884291a0e341431485f923a20f642608cb710fe06843dc88530af61bc45ea40af815e3444237cd050bde17e41ec959315c23b7c68640af9a0a17e48e883d9098232dc057887e877b0ef46df8d04877b0aac2d183bd1b7e22a46df8065055a124c2469135231e26041f1c76711550ef61f182ad055616942d0859f233e01941de846f0f8a2ffc62482e9024e2c4a3e2c59f05560f8c23782ad09123114093956688df0ab48cf8065077a03f48c78c25024e2c021f1c0bd055a0aac2cf87c50e6211bc03b85f1114a09f4016823b0f62201404685d70c524d7c99894d1184a0f8c9144529963235f42948caf1b7e3552294cd5515ce35a42948cf31abe2bac1fe8c8e95cf2c646be85a11aaa56e48e880e70982338457384291af6564c6bb95c1138220d469b881b0552023467d4b1999c22c646aa4b5184fa08fa58ccb19233e32ba58ccb1916a20ff46af4b51963214a46798d690162345258ccc8f15d74c446aa4ae781f63452348c7450d220cc2492c04b06711a7e8c7829b1c4e49d22acc6f5099e1a7a2a5ce031bfa10c46c343198b060c62181c077189e30da093c0771b7e019414682ad016a02f405d83bd23fa049c2de87750c16051c2f88ac5236a3564135931300be0c0c92892ad124a1d9c59888ce860736fc5fd8e10824f182c0a380650b7a01dc2f89265060623bc12d86bb123e179c4a4804b004a2d5c4c286291b3a156488c81272a0e1d9c2ab854b0fed2b16ae5862512d253aa492c077113112e602689250d61112625c8d1308921232554d0410856131481d4a9f972e2e945e08bbb132652c48a94a498b5e291e07d8aca892b125429649ff80ca0ada44fc3371be106b60fa93ca80eb06b44ff851f00e91e760b086b080eb2d9c03a83ad0f3a06b45628b1913fe0cfc5b4833d0ffa21e43b3944119a22d820d6c1ad0f3a015c58c80750116227c32f8c2524ea463c1218a4714220cfc5248c5505070ba41414a4981a6015ca568a11067e0a6c2de91e3149215341ab86e10c16399a524c3ad12f643941749498948f197c8c7845d212229649dc86e12b01227e58c8075177e28443ae83b90ffa21e46688bb088c71534a1341ad81a61e7402b94ad163201d444f90ff184a520c22e80a3177e0eb45a182e9035a2924518863d155106b6174875d075a2d0c19f83b90ffe1ff43d3887908c606b46688c410aea305a231ccd1153d06b610a81ad199a2f042318bb0913f01d41d680d30f3a015ca568b431632291c57380d300ae52b417491b90ffa21e444f851f16a1227e522889f15d52d4619f82e9050633441219275187d2c663ce8ad6948f291c28f8c5495cf087410a8a44816702cc9f04aa993b6478451e48ff91fe2842553ca7f06fa2e2a3cecb39128e1e7247fc33b16f11e7603b8b3911fe034c03a83ad01161864143891b0bbe2a9c3ce843b15520e64ae591e29553034c713929a8f3b2a9c069861912361ad414382570d6250b405191e906ee2efc3ce8a10954f034c30c891b0bbe095c3f187e1154e1ac48f494cf05612a9e9f4909908752a4e45180fa91ff2ce403a83ad00ee23fc1a58a238da22a724ebc6b111ca520a47fc0d30f96080c168489f95ce29223d1c63913ad0566368827080eb2ce403a82251422034c95e87692b0e43dc684805707860cdc081837b014648748e48811055a0a9c8c793f304c641d402f81591ece1e7653f8bc1171652c495c8ba482ef1d5444f41598146015c2448b03240e0564abf854d11fe082c0d687a30f3a05dc0378517163123fe5538aa9152618f40ee45c182a200dc01d810280eb022c5a88a1100ea147c6044075abd62fcc3b3822701a6284424385172302301c35c917700ea02049238be70b82288c32c87cd11fd2f9e06995a507e21f2c8db82971916544a511c6b9160611340b08165000e1ac460940758d72121c3b3822701a602f4a7d94ad11c2015ca44807518c60a645f344cd9bbe3eec74d8f011f6a17bc2664007800e288a2b1c0070ac5094e0038252953b001c54e42fd800e0bf250ec007143938be003944682a3001c0a84d33800e34ca02ac00700a919a600386689c2f001c9c34551800e1542150c00705412a5e0038a968f83001c3e04271800e09c238bc0070e2d1d3e003874e939b001c4e6474d800e1d320ddc00703751636003858c895f001c2574e0b800e52f26ccc0072bd12b960038ae49ad7001c7304369800e0da26acc0072545351600390b298cb001c63241b5800e06d269ec0071f311b2600386c89a53001c8b64d27800e3f9a689c0071fb9343e00394909773001c5dc49eb800e27aa57ec00715f9342e00395aa9897001c6254c8b800e322a46fc00711bd2f7e0038bde8f8f001c3e34cff800e3cba03dc00700f502ce00380b28a1b001c2864cfd800e552a26ac00709a933c6003951e998f001cb244cb5800e47aa64cc00729e5318e00392aa98a7001ca424c51800e551261dc0071c99) (q (ReplayFast.packedGroup 6 0x34ea09ec62926261f34382871d0e22051c52f880f07da14942208bf8823333ac5958c76820b42040184095806202546499081194103ce340811926f502566508095098200c42d1859f09ba17ec65495c1106620f497f8c6b02e2148204acca100a316dc01840498c4e2612018c04922ee00c404a8051195a01240828529098203cc65484d7195606c46528cf319460ff49888c6a81e700c404a80f3192614a42d08ed5192903ce9978048812b467c024c529012a574409e80950062014429485a10b3e32846a88d4d0dea06c46a080490f6221342bd8195289a11bc65d40498062328429480511aa202546a681b11a821bd409e85a10b3e03cc2bd8195289a32ec0248241111903ce29480511aa203cc42a87bb03890126294876f020a01446a880951a9a06c46a086f501e616942d0859f1976012469d843f09ea30fc61e8737188101262d285a300920fa42e4908881e704f400d80950062014429485a10b3e32846a88d4d18ee1bd40dc81b11a8206bc0ca80f30af632ec42a82418f7611ba0d8c427080d03ce2d0859f032a06c40de857b135a21344028831012642e40798d4883730254570413d837204f4082803100ce328465d80ff01ee00eca56892c838b449c66b413d825e02540828cd509ea04f40b881b9820a00c465080fd18ed04f62d2859f148a121c51e4095820a14a42d085a30b3e10240dc81c51976134c04a80fd18ee05c409e8a4514a6128c526413d8b4a16842438a3f0afa28f204accd7027a0414204932b0a52071465d80511aa216942d0887f0f621ee44028797012653bc63b90af00160ff469d867b1a82187c2074093812a024c3a141c5837254ac20441b9881206e465d8305020906e62948ae71a9242e4418888700a235442f5931a827b14a40288d510bd610242d081cb039e32ec69584d30dee04f46a493eb093d04f62948409039e34ac0e58cbb00a235440ca84d3027a33d41608d19017e02dc05e81470372071408282fd02563504012808d1b9607d440c8ceb1a761dc447d413d8dee16942d08cd70066090486e87b10f721edc6a488050f2e21b457c813d20ee350400593b488df21fc66b442b887e19ec04e84890b6a07d2204c031194104164548031233e1aca018c4090a5201442ee803110d61cc426785768063102429480510bba22a42378587151e175c39885a5081620843dd8789085611bc2c3803110fe4c7448a810488df131485c883b0f76218c3984409909e1f6c45284090a5224f4639846f1962330c2bbc85310aa1eec431446f8a52102445285770fb6213c49e8c7308de19046798d5b26220ff46434641914a102402885290b46167c37a843310a6215442887bb10ea21fc8318ccb27722a8439b864088df33646b28cbd10a611bc43f484f8fb615dc45284090a5224146b190b9107620d43dd884f10a635948c98cbd10fe3362482c7db0812168c2cf8cf3120a45dc4d7844d1856271499784ee938b168c2cf858315d526be67989af13c21cfc2e649af80a21cdc4528409014614a4b1785a3090e271455589af139218f44e34aab8e7207840f487330b462aac6178c1f185a1bd42be91731ae6337c99d94349557029c558863d155d27162c0822323e24efa482c5a50b42168c2cf8b13120a3164621848718b6271431e80a718ba0afc5554b1399e61132575cc610c7a317a550cc27094630ba320c64118451f6e2948cd7081222942bb8d4108ae1f6c6a484331a9a028c57c805105651f6e0188ee7217115de4528529081210ac2bb84568c8316842d1859f1856128c61845778b4a102c40e87db2172201443888210f761e24215861f0bd61ce40f081e90e6615dc55080ab286a45cc3204aa199ba24f626b91768aef10ac2d2840b103a21442bb87db217235cc66f85a5081620843dd8789085600c443f931d198624560ca8aa0914b14a426088a5122a46ccab98d4c922b13042048529122a24f48c98aeb1a8242ec2ef8ce527a12bae2d28cd7081620843dd90c0927b1304269893ba2ee32ea48ad30f15cd23ee2d285a3287122fe2158d40914b133c29443bd810e16942d084292b7e0ef2204c0511aa222940288d51117e10241fe8d5c917f014429484d3099e33148c98d78881301446a88cf31ace1024452cc890bea014497f8d508813021c0288d510a5216942d085f5117e102440e87db10a242e46ba84df114a331245fc0510bea00a429485a108520f541ec8d79198a135c0b889151ae922961de95d31af1137e26f95e090a710cc2bb47999ede34123a1ccf5011a350222bc0fb1a090ef62d0859f0852570a057c0fb196d014629483bd015e214c45280510c5233cc84980112776110422b801523a217e497f85a30b3e1d0c49d84930afa4c4c8ab8c452c7e26023a1c6290b7a1d0ca6891b5262623ec580405190a617e429483bd25fe56e48e884c100a2324c64a8c6b194a21fc3d887b9100a20c43cb808d2172325c65482a909ae32746558171117d01464298529015e474426095b90bf24bfc0288c7f197a2bac66c405190a614a405791d1212603ec2fc92ff08521e640288c8509ae321a3ccc0e501f610a4adc91d109821e6458984d7198624f466f4b13998224f466e4799810e16942d090b9107620d43cc87bb1036023420785c3162632c413e93da96274f0443f8cd30552332a452c6b30bf2) (ReplayFast.packedGroup 6 0x3dc25c8a6f15960f1c0ee83e901f60454a04849b0bda08fc83e87b527ee1f4c31e82f3176e23445e5418d8c0a121c11387410b76138436885f300ee1d1c0e29471158a13ec07b818d017600641848203074d0c2603b86d10e8e1d040e294710c0a121c11385bb09c217cc56284fb01ee12e433480bd27f619841c2862f08261c7c1848528831b1b4403b87470e820714a3886050be62b1427d8669017a4fec3a584ff0026007465a89d916ba16643f1871f031a14a656583c71132491ca4c82e30a4b513c59c44fb8c0a01dc27d44ff8d6213ee6278c0089d32c0ca0081650f3913863a083f307de544c00c84d917ee388a267d55502b2133a26ac6050e8214248bb44cfaafe0b64ae544c386c63ab4b1944bd889a1a1c91b449f80aa4b34996449ba81200cc1e3449989d62bb4360446f89a23a6222bd263069d10ce3a286b9139901ee25184ff00f6165a029c05308b501461f9948d02ca0142205c2b705660e2c0e693511525102606484fa880f58c41cc43fb9d6e40448078ee320190fb628b914287d3345c6f543c79b360ff476443bd82e2450a1cac02d2a310d16824903707f63862190c0bf00810bfe346906c85fb4ee454940e184aa02fc05b801b04b623bc49c80e0858341ac07d8f84810f021c46b931d0b864dca13bd4df1add094e3b5957513ca09dc8ab857d04a509de13b913506f62b7456f863d0eaa279452d820b15b21ea48ef80a329922b5213bc9e504524f5c129c51d15ad092613e82771cfd08e614b8ac083c3007417f82a482570c84194828c82471a24a08871f0e261c7438482391cca1aa412491911242245c129812b215a544c1c6839318de0c34009812307ba229c15981e117f646a403a8a4f2ad20b8c7a7412b8256446445795570979094e344835d125600741ca4249871a33a2120cdd707fa3e1a0f0c38d03c107a61a5828c83c31a2415f94d4838b17cc52f861a836f11141f741af9146230a045c2b90116245a09ec6b91221000e00192ec8233000c3bd410580061df207ec7130e121d4a079cefd00663a62057d155209d02ae3b088fc812f463c470408d85962f82028cd0f265500c62f98aa30bcd000e0288003006202349728d3a811b000c08c88a9011a025c63b408d8232341408c8cd7006202340b886d11a4a09fc01588a90006168c2cf92e90f621ee43db88050f2e21043f38e1f0a420d146a484c109a20ebc6a68d2b04a60a9c3a1408d800600c404692e5197502360468003037a02ac018408d8006355c018808d015742044548abf000502360558003007600c42d2859f0392072c0a38c6509c205440828d491152353422384c3011a30fa055c051035e00c204ac0950e3a024c0a3891e812b08b47ec804881271c144c2405180620254343800301260ab40a3891f009217643038fd900a21c143a94049923e17cc02485e68127024c08c8d50812b025408c8d488127046404a8d49023222a4055809300ee00c405792f526d502be03b90b500ee006c001803507be4ffa049c0ab000621a403b803109b2130400d8003006a04642d0859f19d6353447d880b1012214440d809329de065424685790af6109c37d8d411a56110c26a81c3036e27646b888ef18a502ae08c83fd18ed02560018031012a130426184c7127602bc07980ab2102158c6a6409580060254419877111f604644548ceb07fa31dc01a80fd2161046601885fb214a000a057c8330ee200c48408118812b16942d085a32b8203cc24d84990012043c2e483e91012206c09e80af000600ec1fe803109d23464049809518ed04f6001919f197502be0018ab3127502ae0018031100622d443540958e924552046c767234a0202039c5cd0e7e02aa028c5f70e221922001c03100e617ec001805107aa4a3427190830022005436686c70d4a33c43e385e725aa182c6d482b280a317ec314965d07a9000e01880730bf6025405780511a0e000c6b3871d026e53ac02440038062420465e82d91aca0684219931118fe039400187870f72220c66c4051806242040288cb705b206e466140518062169416c8051098213741de8d732b8220d440d840b011a35e41548cf8815f00c403985fb2102025416c83d5251a130409e81c5077a10a405741c58b4232f46968cd91382358a09ec5a119be330c69a89c11ae501ce01885f300e635344548095038a115c219813d1aa1071604a80731a0a35346a081b9885203ea055c73d0ff501ce04a80310b4a16840398d510bee1c6c0558d41010e20ac3e680650c3a3494207881d107e1abc01885a30b3e1304273852102e632ea055c0310e3617dc9894073812a06e40f08c77015622a46a78489091a16cc02b8073038a1b0c69d41e1915207846a0809d1a9e12242da85b307fa297c5d48d3a83c316940148798837302540dc80ab115210fc69d81c587fa01dc63b41b99152025401885a5038a06e426084e709b232ec6a495c1106620d43b8881b0816350421f8d3b02330ff447d8118837302540dc82410157350445f8cd70b4a102c402887110421eec3c4873903c207a439985ed286a02ac8b990be848322a401884410a6e26120dcc0310b321c7c04a86390b4206e412488be838b22a424985a10b4616042c581c5189a147452541c5915216840dc88bf087e00c435c83c68373308428e8a34836310cc07d41afa102)))) (q (q (ReplayFast.packedGroup 6 0x21c0d08b990f721edc3cb886d0b42167c3d592db051a39b476d80e30b47124c24692d1231e1aec99f45a1aace167e378869a834309b4139925322060ff479c40878bea0f542b192ff010e09b488194cc810f17d41ea8563233e395440f8027001e021c2cf40938342024c2cfc5f507aa13040b88794834317bc8cf85f507aa158c72a8093103e003c0198087822e3ef4ac98fc103423eac8cf8e5519e64f2c7d984390852021a049c5ef0bd209b413995552ace440c0498f428b1f4ccc3f0877484a7094c56945878ea60d84586457b950e04d450d4579a94e150e0af93828a53520495244c5807a03046df880c81b3417482d84c520c10176229908b00ba39bc06c4503863a0a32277c0fb1bad11ee62582688887286431e8a1a8787141c2818165279506e61c1956483473c6c71f8f1703723bea058c0b126223812058cf1d052205c4058901707863fd40d189d5233e07621e1c2910162405c2688443233e397c1e1800d077a09f47c74443816213bc8bb43c3a232492486a83511eda0ff48038cf30c22402c21c8429114102c678e829122ee4c4426084d71c0a404c0b8811701624064705826d0f2902c69888e05233e397c78e8f8f01620ff48058cf3200d0a460d88ebb1d063a5475882911b2e467c1e18e3285234c4475841b19d6206c42948eb70bf211ec6cb881f2b26003c1fe8eb32ac2382c3048ce7051a1ae48568557198e1dd414d8bd483633a542a18e331d7214a475b857903623aec2f88eb12126474407d8011002a10a475a8629277622ec20e84410886163c4b2874f0dc2176c3058a5f1a460a343b1829083633a542a18e3303623ae22bcce950a8638cc75c847b03623aea2b1c0950d4e20aa2a1d19f1d6114a67588529233e38ca294c3ff1b2e11ec74a8ebb086203ea267c1891de911eeaa48eb0878702c41fe8eb51d6633cc07d84311d6d0b7631e80fa84df57fc07d4245aac22b2a085c10b04de08a4249826f0452042c1368057048a26cc778424584de08a4085824504da015c1a48a5905b909be085824504da015c87b826f14b216fc16ed16713661a82137c76921ea0f0c1c98387258243dc0858245092616ec13789a50cbe0b72137c26d040a320c02b86ef0afa14ec23d8081152e09ba085c24504da015c3b480d5112e561c112810b02060f0c0c2919f134a4d648b38dc685bf262c4af89990fe22672151cc1b01f50916294826d00ae1da496084cf0692320c122913f18f65644151939323de089412388cd01ee26f407d90831b910a8e1a4826d00ae158c151854313721a82122c4cf04da015c12282df04dd158e02b8577231509be1248d8f04de364216fd5a516b60f1a122c2df0ed24b04b2084cf04da0d2450c8a8500de04cc12282a3074f147c5e742a380ae08a489a857725890916267834917021b4413680572486459c16e8b3f134a462c12282a31b4e0e9c6e142df899e09b41a487692582015c16f8563231647241c3857719c627e428f944f1592396459e4577844a44046278185054e562a2b1c4cf04da015c2a185bf13721a84ad28b5b1c21150e3b4854309220eec9624547a9ae03ea267c26d00ae1da49fd83c5099e151a2a1d1350786089424845298a5209b402b87690a864fec1e2854793723bc22a1c26d00ca43ec6df83f90b7e26e44c386a08a53122426ac3c505921eaa267d3fb078a1242264c8df056512e60378d9287cb3e944038f9c86d316f48da426589924e32101c0e52605070613d92e8830b06341f284890cbe080c0c28265112e40f20c2c1af01fe0f9405d818d0912197c05a80f70c0a080c6de8235088a195c05e80fb09364a540c282f30e821d2c03b827127f618641cd84b904d600641b494750382133c892838d2a9d133e07d92c727ee2f2486290510c7a3aaa0e0c6050e96526c0e092c724dd0da60fb948f06d20ac2101c1850e821d2c03b8203031a06bc2448445016a02ec1798077058a1d2c95b8dc716450f960c68489088a0bcc03b8aca870b491c47f82e3289d06be03b818505e6063430295cb04e2548c2448441088a29220c2c18d030a195c244418580ee1d1c3a081c5209617cc0c686050e960fac4b485e70d0e06bc0db81850efe4ec20dbc081043e17020d7c0d501a623ca0c2c60500ee1d1c3a081c5209617cc36882f3031a06bc07b94ad0c0a01dc3a38741038a412c2f985e70d0e063417986d1035e4a542a1896907d606149fd83e5036e45244679020836f01dc3a38741038a412c30289690be6179c343818d05e61b440d792950a860fac1f2868927f61d2c146839916fa501c5b683c71ffe491cb0e851911fd06be2f386870d1225a41f5874127f61d1c9f494012b2a151c8e381b70fee0e645be914d05524f740d742f3831a01dcaaa82f30da2412caaa84890cae1352179c0772aaa1d043a58202831b01dc11384cf044e121c3a0818d05e602f41c295a509f6490c5f385ba89f701dc270c2710519126e0939522870b0634ae582f301ee121c05e818d044e01dc13882c5040a490c27482b9070a231486643a791b2373a1c2c227061201d467f90ca8613130467e90c285e7063411384870e821d2c03b8c4f2486080e13886d4831b089c24386050e8e1d043a580770be61b440e293fb28e216ec56284e1031a1304969858b256639642738659223e51c4136845d01c6) (ReplayFast.packedGroup 6 0x1a144c2805f01c256442f981ff03ee07bc61b891b0d4a42840f7805f01c21d0487a81f7186e05a409282b901521c0c7c28075169503862f981f70c1608d40af811b033e42840f780a90e0603845088741165643d4736853d04aa14a2070c5f30e824284305823525661d04193815f0152017c85081ef03ee182c11a86590c4a195c31784f904ce16b487a84ff05660ac4070939709d9067e343936b09b212fc2f3862d1441046e366811b06561d4c3058235006218cc313815f00be2bd4159411b86561d4c3058235006218cc0fb832709f217cc47c8627214207bc15890f5073102a6850805f023602a40d0860b04d2059c0cf803b2a46351c9268d4705b30acc132c0fb2876557499289e6833f08d408d805f004a428405491d303fe07bc14c82650be2067c1594265a3a6247432c8741046a182c95981508343474c01f891d15c6572a0cfc2350076009457a8c7a815302a499782892142279c850819f2005053667389e68153017c08d90a1265e08d405480250076396c34b860b029a4d8468d8ffd0cee4384789414da1420682054d32f0512017c85081ff03de02a448c89e7169e0c72054d32f051242846fc90a104da4cbc72d82650106182c0728f1301520ff40ca8ff7029a4d8426085ef047a1edc436869d25fa19d433b8fc7064e41c2132c28904da42846eb8efb005a3e142fa90812ae6137c7c784e51f1617bc7c6823f25f209920d8c6b1189d068e0ff81ef03ee004c00e83dd228236f20d0c28913cd067e02f860b19ce4d84856858e82d74e7c92382ed1ecd05262f9805f03fe095448d81690b1e1a1c226413d8be61f84352813981164232065c1b3037e081a039c57d00e502ce1a9890f13d1024e50c8c390a2e2f1a043c999167a2f445e78a17018e421c8a283da8003002404383c5001217d497f8001220609e40494001810e1d9c2fa83d50012207c00a92ff233e185c95985df019602cc000822723524fa418182d91a7d00062fa881f002a0024043876707aa185c95985df019602cc007848d00024dd436a85a3232210cc8bc872d04d500062fa881f002a0024043876707aa185c95985df019600048cf84c8819717d440f801505e64dba059c0091e1d024e00485f525fe0f540438767259e207c00a80112aaa2ad46419103126e4b4496982d9251a55fc8c0830103da07bc0f886bf08b60ce420e81491a5d021e00485f5103e00540088493091206140438ab51906440c9ca893701261072058c7611191024e1ea92ff13c23d12043c493091203540c28009000217d41ea881f002a003c97f919f0c2e4af4a56940127d20acc46f8087127e02ac9dc939d19ce519c88f85e6810f124c159843b25fe500424480d5295a4af41ea881f002a003c26b93b326ea0fd49ca91790c6a1ad434a8be9080d01ee528851314ad0036ad195a680131b4c3688009000217d41ea84c1103e009c00a801125fe0f648cf82b7056601ec52f89a505e6124c3179555130e123496785e704da0d3493a960f080e19d41a88ac100e200347408ef902d63c1a006c0cb01ce0ef4006407b8e8e43ac4c3942880e336ac6f388d91ba900262fa881f002a003c00486092ac204f467340098da200042fa881f00220f540388761134a002446486df083901c600085f507aa0bcc9fe849280134e7439793d71dba1232000c00101621eaa000c5f5103e00540d083d50ac600049ba876114be2522000c0010bea0f6400483d50ac6039c40f80150342247c260802700264bfc45d939d25a21aec18580711d0e0ff46c7407191b23a9c1fe8d94801317d41ea856307b20004073881f002a068448f800f25fe467c55a860919ce4f2c223826d0bce419c35c918f0c4e2d5c48889a50ece06c4249940109c210ec05992910a0e09ac03d85e306223a2c6d18553076100062fa881f002a068448f83d50ac61304013800f25fe0f648cf80090126559c3d588bb25b63f641368f35010e339c9e584470d72463c968849301c65004270843b01664a44283826b00f6178c18881a31b760d0c3f487970f0200040384087a73a4b4435d8f350026003c18580870b4646d41354087810e369c6d791511b59021e1fe8eeb1e16454478a40098012021c058c5f5103e00540d0891f0022467c3b086cb134a32644888b0f0dc61b84304918128424d92043c009034217d41ea881f002a4b4c005c6071291002600485f5103e00540d0891f07aa158c31c84c10026003c97f83d9233e559c09b87ab11764b6c7ec826d0c3a4ba43db87e7010e4b443b386b90d7610cc185800b0272236c0b980b0827305cc6f4400ba5d21ee43cb87b1100a450c5068a130f2a001450d8a191bda36146f7800b022e044c2ba875507c2067c8e1840e810f4bfc136881f002a003c1ea8493091250049f491b509c238bc712826b0bc6165c1888e0102e60d0a004c5f5103e00540d0891f07aa158c260800f25fe467c043827d0126559c3d588bb25b63f6414685a301c650049f491b51c4a09ac35d92d1091238bc2f1859702e23b5c3ca85ef001204e473e459fa7ee285450c8a41142d024e2fa881f002a068448f83d50ac600448cf89490c16181ca148c9908764d94a738492810f024c04341a18bea0f542b1881f002a176c2ef86b510561b745f482f309264b445e69220810f17d41ea85630982207c00792ff07b2)) (q (ReplayFast.packedGroup 6 0x3c01b828d0c1609ac8c7803b055e18641ee803f092253aca028c8101f50f7615f83dd01010fee14d8ea287c312342a343dd801e00dc146860b04d600fc30c86ab0ec21a7c455848d25610f6e35d861912210d863b488bd253a46441b08d2887b31d9c30c898518f90f5e5cd8ba10a5a29e21d5ced309a641521cecfa71d323e9477e887f1f3a0eac7244373853e0dca014c7d91b6600a4720438f8c2e2bf21a9cccd01d10d16a4d91e4813344dc3e3809929ea081a195c63f01f50c9e46f86d4862f15e49f64315873a307423589b48627130490987de8613123c2a34253918a24644728102844b08941298309069a117418b80d5162d0c26129845d044a09b418b80d52cb5094e8c58349257a015c189830904a62b6c5bf810b00de15dc8b383151679094e1a48769044a462c1c38345257a0c4c193825300ae042c037832b03d236ac01986d1000254b40384345943a034c572432b821612e2193d2bd231652dc112824718f6233465981ff01a657ac5fd91571906382c9c943139432472495e881123160dec1c389e514362834085863d0cda21f44378a0918ae2752184d18b070e20448e4851f1432286c4ea8a0908fe487c2b68a2904221e8a02cc45d2bd6119a029c05900a50c0e34481230d5d099e0b9930683d30bec74d8f9f2622377c01582671f1207a47dd8f010de64ba43dc87971c3e4a347da426783d21b447dd41e99f3e4c4478085ef05f63a6c34b8ddf02e207a47c486f327b227943db84cd04ce1f9c38690d483d30bec74d8f011bbe17d40b885ef09a60c0c35083fd17324c1c7d49389022a18247da8f7d21aa49a40f48c8286070bec74d81711e0217bc01984d3193e3ed49178f7d022a222c97e42fba65e3e7a179c5ef26020ec2133cf9f04ce3cec7808ddf02de3df408a826d05e60c4417d930709a63eec1fe858f1f510bee7be8ddf1e0200ac08a826d0bda3ee45a28f0102de00ac3cb8dd31c3e13447da95931f6d0bce780816f0056045413693991f760bcc11f95170b8a3ee417d83a90fba3edc3cb84d11ba50bce13687e484cf0cdc121828d1efa0c4c08a826d1e0200cc9cc8fbb1f3e493c26e8fb50c46448470f4241a1163b3c06e41b198da3a420d1c4c12aee45d4a1f41a184f609fc6ec419f986a27ec1a241818102491c148415f8e2a1c2c52f85f10e42051c38d814dab963562096c49b020d04a60c2849282371b145ce40f58a3e286a05ccc1301f502a602586bb163a2394a004095812a1a8c415405f80be02a400c9171003a004c11a86c70b1e4adc0a6405f80be02a42f980192b22182c1358013046a0f7436686c70d4a1f8426e83eb027a2d5c678891703f218dc09695c519d102a600990831e26182c00c91712b2209b405480b904d60ae4148810f01ea4f643dc87972006279c08d90af1bf9046e18e8d5300ea03861f18492817345c400990831bf2117405c40a98032564430c80a90c16006413580e1098256448b882910026017c1ee952f0252046c0f8891a8237081c06f948d13cd02a607080a90982004c2e986b507ba4b4424989b31ff5038600c860b04d6004c07085f30982182c11a83dd0fc21c0c15986870091038600c85f30982182c135801300be08d407089172426163c38186cd130a2c0c3728d1281c302a402f80130e7607b40c08d4481530064ac8860b04d602a42f980d302360384381411b8d0e246a070c4c11a0502a600c860b04d645c406984c10026251c0549483020e10ec0ed845d06f60f5c260829121d2153492390e52a0502a64a384c10522004c054822701fe0f5ca9790e91ff6164c298909108cd02a606989d9233e1ba202fc11b0152284402f81671691017e08d80a91422017c85081ef03ee56448b88c3725760ae403a8993169641ba054c11b01c24284054829100be057c1f1819f2b2205a430c8013024a0f74a97419fa14203840af832b25a1057e07080a900be42840ff81ef046a067c0b3815f17e206841848205051209547c2920f1581068602f816719ce057c08d90a103fe07bc11a890b249e09549078ac10481067e07090a101520a4402f81ff03de56448b88619033e54bc33f89b309262faa0cfc1ef00be564495d81f7186e45c408d80e1214202a4148860b046a04949b081b12b960904a7f816b22ee0c8208dd0a100be02a4070819f0c1609a40af8327046a07bc0ff8b2b241e1304148929d163e046a0cfcb2b09820384054805f214207fc0f781f70c1608d495d81a11536067c0af920e8343068c30c80e10152017c85081ff03de095448d86b5046606820d1c1ef2576186459584c101c24284054805f03fe182c33f819f04aa246c2ef86b503461a4c970838f0d3e4b4409b800113660fec78c41a38d6a07bc02f90a103434dd4252419f852207bc0fb8a9b064e2b0408dcdd71eee3bec7c7802b11b1038685080a90522017c0ff81ef03ee182c2f980e10236137459581a104da04f495d8a9b0cfe2b041888327033d068609e91d2823707fc0f7811b064e29ba08dc0e1249e4284054829100be07fc0f781f70c16046c54d82670622059c0af826d1722067c715810325762b020cfcdd71eee3bec7c5802b0c0208ea08dc60b023617cc30d411b81c217cc30581a30291038602f81ef03ee03840b381612b22052461b40e18be6017c0ff81ef03ee0384ac88c371236) (q (ReplayFast.packedGroup 6 0x507c01d8149056e0dec1598049006e00fc009800f040a41b40d181af0d9a05320d7cadd249a549c565814d07c611749e5876915b649d45688f731575068e007803f006e0124ac88169a16e49320a6d24d159622ac30488de8293052401f80370092494c5654149806e0a3430585f1002a02540a68037051a17c4024803f00764b6c15781490eea2b2a0a4c0370be253ac98992db10560254024803f0076003c35d92d10292041ca0082d5273a122402581f1037e339c21c8a43036e496c84783510bc60f343c94149806e17c414692db012a012400785a313660bea070c2b3051e18c41c58391057e0dec23690eb26a2177c209854903462fcc5f28a311842085428a83b2815318bc31989a480fb0b5c1918206809301f4024834b02d202a493a803b007e01f403293f9009200dc00a80130022081435d906d1a3a0f82054c03b01c2052401f807d00ca05a451393f913fe02a4024801500260c9412a88dd01fa314454985c7035e174c93d88d3139e14f20d7c26105362fa20b4c07d007e00ec0328149009200dc00a80130022003c0cf816923a601f40248011002a00ec01b8149007e0194009819f050e05a60b486bb1a39067e836818f8bbe3d520b4c34b112902a601f807d00ca02a20a4c07d06920122054c037007601f4024803f0022003c15b832b039a0d2415982b7015258c414b814925620a1c34141499a624ac2054c0a906560e6415285470e1e1c64257407d829201f4024803b001e43dc0f783610e96549419988dd23a505260a480e10102012435d803b056e01f47998a27080e49aa0a4c07d009200dc00a85f12206494c9f6831703fe1f5a054c635054501f601b828d0c16012400a80e100fa02a43b380811ca61422054c03b001e00440098015009200dc146807d0be2182c0a482af01c202a42ef86250c8a18a41b0839902d2165c2cd819124b632fa0b4c07d0152191401d800f0022004c00a8049006e0a342f88149055e038431283610732095407d862906f618e401f8421237e52742cf81690a3e29c45ce91e7167905a61d3859e815300ec0078011002600540248037051a01f42f88149055e038401f8027073619d405481691072063c1b0896529d5063e146860b04aa09b41cc86f107b61c8407d812912e618340cf4169809200dc146807d0be2182c00780110026005401d8149073602a433a82af01c209b401f8027216e4a74040831d07320fac37883db0252067a054c255002a004c007825d015256ca0a4c255055218ac9b295c504ba0dd4054c1f7009501f6070803b05660adc01b828d0c16012400a861900fa18bc14f8aa507b60e6203ec037009200ec146825500220acc00a9393054a3d540548ac0809301240a4807d007e005436886190c2e1b2c03280e1010205a49fe891082d30204024803f007601f49fc89ff00ca1b2c368814928be0054b078407223e57141cd869509b612a417e404982921d9c03e945f006e00fc01d801500260044007828d0c16186413580e113ae02041ee8a272566177c14d80490eea168c7084149829205a403e803f007600441a6828700ca52a41e59275092209ba0b4c07d006e05620a4c07d006e003c146860b04d600fc01d814924b20a5cad282b302d212447084149806e00ec0a4845d020e26ca0a4c07d006e003c146860b04d60ae4136803f0076009c0088149051e0acc8c783f102d2124461a818f0bde0254824418f847e1ec49dd87c3111240e20a4c03700fa003c146860b04d600fc01d81490566463c0b484911ee905a608381af06d1052603e80370c32003c146860b04d60fec01d92dd006e186400a829b126e0a341fd95d701c2182c1cc8769064d01f601b803b001e01f40a48df1078a352c4b28169056e0acc1c3828f2b0e26cc7a44169801e01f40a480371a960f141df958724ce0aa40f8826305a227d428f8ac6829300fc032807d00760adc1c382b3002205248758a8d13490526007959100fa00ec15b82b30776091c01f92750612003cac89275258901f61a78339007e01f401d82b3006e099203ec00f2b2201f444a81492a4a0b4a0a4c07d112a00dc01f806504f2038414b82a91ce2494c44c407d80fa0d3c19c8037007e052483a89e68293034c01b803f001e46dc4f3407d869e0ce401b803f00760b6401b80e1007e279c03e8081006e00ec083800f0a3e2c049d082270b9e17649eb864881c300dc01f803b002a00440078141031e052407093e927c6087c20580651b3214f428e807c829300ec01f818f02d2103c0a4418f831e37c2207c34b006e0a3412a86bb1be20054008800f028225fc15f803f0076102c4d3851b13061d9c4f54169857e00dc01f803b087650049f1838b08160194a06804a829300dc01f803b029250049f493e3043e102c0328bb927d9052600a8011001e05044b140e1802a0044007814112c60054008800f028200fc01d80e102d207340a4832a82d30afc01d816881c30afc01d80e102d30adc5b782ae81c30054008800f028200fc01d81cd0292102c54980e11de9052601f80650552103a070c1bf03660054008800f028230dc14381490596038410341498076103c15940e1850e06fc0d98c370026003c0b4814901c1103e30c83dd081e53ac3b3803b055e003c01b828d0c1609ac30c83dd002a004c846916b03f255644be8398881f) (ReplayFast.packedGroup 6 0xa2c14482ef00ee0afc5ea83cb1be22b021cbc45705df03841cb805700ee00d414582ef00ee42d21cbcb2b00ee03842178d2103d24c441f58397099e2b021f5c07700a9038622c842f00ee006c988805705120a2c30c861701c2306c31f84630566535c04f8da90c6a45e49dc8af924ea122cb18949f056e205c22683eb2399118e9888c1b00ee0efc85a8ef52cb20aca070c0570c2e18642178d2103d20a2c144845900ee006c988809501c21da41df83c12576118c39082a90b2e07b40f89313105622ac65f82d12516350a070c0e100ae0a2c144846b0796057c5ea446b80ee10bc69094a903d1038602b80950c3210bc145845900ee006c98880e112e61d843148c7c88c725940704457a622019422b445980ee26cc07d842f03d1115e6418bd52a4602543b086b70da90bc632c95cb0cba0faa0a0d10505e1034610f81f9019e03440a081d285e3083c2aa82f0889b1ad434a44378ba2177c3148a1e8867535c18a441da9ae0aca209c8f90eca438a1cbc1e9120603ea0ffc1ff0902120c52a41ff92b611fc4ac41f7a5ea4a0470b910683532f3c5c78a8513362f4c48481a883ab15f461284188397532c75741c998f22792065c0cb227d061e32890de83072eec53f8bbd17821b5c3ab852e82db159cb0d81f682bb08a495d80571ece44d41c3837b0ed60b248ab90a30a9a117416c939f030628440b6815c8307134c263857b0c7a1c0444e8825086e029c52d8e8905d637846ed8fd71bcd057653f8b8b02ba2f020bbc20d02bb029c0bb4151a03e4074811403b8442061c0ae803b03a9052e0c1800b124e052c535855d02a229920a5c183001615d42af814b1651060e005857314c215d4590414b8016249c0a5815193a6148c28b81508297002c493857513ee148c28b814a8017060c0058ada837b0bb40f4400b88c607242b88ad7039215342b8855f0396006c37086ab0162215c20981bd0952002a0e5cb1b12de11dc053896f164e072ca3f8afe839727c403589fd066e0cec7998ae8839307244e9851d14c107260c18a670a9a55fc0f7947f14ba1cbc4ae95cf08ba1aac4e988cb00d601fc28b8a6307c61ae45819467066e56dc0008ba311f223c4534920d13f9060e2b58182837b549464c41838a3e274a0a8ca6300e629920a5cb2900e62c9206cc7070b2902de2448e2f0b3502362ba94310706491201dc0bd0076072c9668492807750cc01d81c9028e02348cf8e10811b02dc632403b807607249a9403b837a00ec0a586cb007606f406c81c9028e2bec0a8935b069e060c9e3808d2a4610720a8c6cb2496182c22b414b83fe054206cc6d119ca07240a380d9072e09c206ccf2501b2512c01d8cef039655cc2b240d9807633bc0a58e471e4a072c06c8e0e88432b040f4441d8562072415944138b1230cc00084ea881f1bac986427789b209da0d3c465034d0dd639e837485070cfc14141fb83f207ea205c2252b0d0dce375837281631aac05843cf805a2d42105c20b079d0ee63ae83b8881319144ef40238046129a1f0c0fb1a010f7626084b687131d941c443b381f624c21d3c6730ea5069e2af81a686eb1d1c2a84353866e2532124c2491d1d0cae0a38b4c8653191c6ac42a180760a82193d16b0652161a191d18f140649d2184d2112a1d0c1e53b927485ff15a4a5d42fda27e00446d242fb830a1232123c24714f506860d08db085b31dac11293fa8547463c93a826f8c320fea12ec49303d1091e0408352848b1944607424181f6226a0fbc867125106ce07d80012622420c9979177001e06ccae78c330b7e4aa4af5813f09ae138c2be8a7b03e257b4ae58ce708b20c540d88a251476255451a8a33081228ba0d9d19f265e4c4400081b3059e26ca0dfc9210cb609020d9c1b11419067e000819e834703ec4a181d914f5067e93c80fb03d217e44d9831507aa30cca7588bb1ef105de31e8176831f0ab4333416980ee4cb20a6c2b923a505269d68fa282531f1c45140e18c7e4c4c4b940a986762e0a01bc8931419009e24880148023052401f8065004e00ec159829702d2052415b8049001e0044513960f0692091c1dd959124ea12349628015937207a2008c03b056e0534024803f002a00440078141039a4b3431889d12bed009e0a4800f0da600ec15b82b3002243ac52f93c701524e4c4d286cb01c2004c0cf814d009200dc01f8027002a020426080710252136c34a839b069e347426180b28253012401b803f001e063c0949526831f0914ae740e1829200ec15b8337009200fc00a8011001e05040d981cd01c105a60a4814d00760adc007803f006e01243b086cb004e004ca938fa7048a0bfc62889d11dfa23647bd414d8da205260b48037029a0a3401d814900260044b18830720da09540c74169806e0534146860b0076052415982b7002a00440b487410c5e575c236866482d300dc0a6828d00760524159816905960a6c14b8255034609b415b837b009200fc01380150022003c5b58619073654c47138937073205049f181cd17fa0d6c2f28f851366153cb0e89891bc63c0c8d7806b0f6505a601b814d051a182c024803f001e05a413541a3806e0534146860b001e068c1b0826a834700ec0a48037029a0a34159801505362dac3b4861918f9053601d814900260534102906c829b00dc0a681a304f106bead6937e829b))))) (q (q (q (ReplayFast.packedGroup 6 0x279c70580951156063a1cbca2b15de01541cb839509190e5e577906b0c5226f402a8a2b281e0e5621f89e6870b0a5c376431da092134c7664319830a3142043cbcf2a42021a186c3bf044b08941a48319063a0c341c290d50713430c27881c6870b44d41129433069a0c6418e830d001a0e142608389021648c21c4cd931bce375446d8daa870b0d34112913526ee042ca9681c686570e5485e432580ca0ada18ec6d1077d0c661df918b00ca1da48cb8a38861b0efc03287692252204426282b685f7110c50642ef936607a2166c1e90362269a165c3af14150a861ff83fd200909fe30b86cd0da208dc5ef850884df15a4506426b8dbe2612134c149174909960b88d42845700444964193937243e4481415182a2442461441679c2a05bc766407d8be655aa038c51d1419017e1c28081078d003e01485f1001d00a601485f1231e017c244802080bf005403e805f005217c43b0918f064a008417d908d18a21412014c01500be0c9415c807d054e0b34628807d002a0a1c39a83930bea17c415f80570052059c197807082cf020400881451cde273a038c28705de13d429e806d00e1017e03e8015050e0e4c1a7401580fa17d42f885d1045600540b3825500be0a9c7c280fb231e43e48628ea9032606148da405f845617d47c280150be20acc14485f50456099200ac07d072617c43b0816700be0a9c00a870f2b96097e8c88cc8802b463c89291b504fe124400a405f8ec217c402f8235a2fa1b5202fc23500fa059c15c8761045617d42e9870f04d2097c1fc818501a60c64628919100ea06dc35c805f128109a683a94252321097e11a85f10926008211ac5f500fa0e4c115816700ae520c58f8f84845737cc03e83930c320ce20c9cdcb091a463c99f407d8c3201f41374015963e005203ec26b0be20adc39582b1057e38a42e8822b26ae0b2c15c880d2936182c11a90a104be09a4150830d271e01f42da849280fb526c03e838903261b84ae6430d8be20adc2fa80ff0d62276467f90c300e90a8615094e084df17c4010425f84be372c8978a9c84d717c44d0942c845717c41c6860b0dc6174450241678ba6182c3b0861923a6459c93b8019061a1b8c1c68944801f16b40108001001e0a1c9f2916715962fc413a400f8ec2003c30c86d50d76459a007c5ad046a182c0108001057e1bc430d8987082609b43b0896b071a572c36a88ab07b62d9435a831d04d6279ca0483e9001e006434c814512822dec1f680e68043182c11a81670bea242c209828912d6467c1c6810705660fec9a8822b07b600848fc422ba666115443b842082cf059c115832b04de0fc2195c22b063a059c143933312d60e34a30422b876a059e02a8761057e384418e907527ca167403194251ac21ae40b391ed0dc60cac1c98c512b9e0e5c0b3822b040e386c9d94397a6b2439a195cc830e560cac9d9932313fd0cae3b088aa8643384c70a42ada18e42f213fd17d25a1099e49980fc845b496401341c7991a057640881c702ba2e920e3c3c5069a02041648bbf038e270c4b681130459071e1a680811422071c56b422d80ca52ac75041c7822601a47864155a5ce2e92096c0811ece0a42046c0a70119044e085853c81c303846bf8a0d28323fec8248ecd1c2a0ec413f85ef09a61ee43db8ed70f66099c3cb886d0226001434d83e70eb20e0c4bc8a5480bb0ab402e80651fb220ac11682a90be2186c070891f252604b4249939d27d250040c78af1016d04b603280e11fb204b44d981b103d2269c1f88e1080bb05543a085970b22071c0a38fd9105617c4070929320ce0cac4d1832100ba124c05e93e680bb019431c805d025a06c450c905312a2282c36d8a0e838f16442788597038e0ab40328fd905520e2c88c85f10c36038416a828d09262c5470841558b22165c41580651156572cb1d80e125260064673939d1c2101ee03d851f255d01960aa80650b6e055436786c882ab0554225834d072d055604a839702aa09c21cbc397073a559cab18df72ace558c1ce87630d910e765458bd5072e1b44225806500022d6ca92839d112258340f4439d93660e5e0328da100020fe2197c4f519aa01d218ac081273e0a42037c393227901b618a806f00da255a18ac96d00d627b2018c6cd00610bbe3688cd4855711dc0cf41cd88de3e8a0c7c9cb0a0501fe0fa845107ed0156070805500ee127a02ac05301c201dc00d931100fe50cc59590b500aa0acc15b843924ea43ac0c781f7039a0f645ef86350739073603b9433078a2b020c7c05300ee2cac988805524ea0acc0709433078a42d43a586050c5e3d541978ac1098600dc7c240558566123402a841d01f50156246843303d1014e03b801b08ae0a2c02985f10c0a2b12029c0e1012a115c14585f100ee006c02986450ec631f2029c18f01c2025422b828b078a0a2402a85f1262201dc5ea8fd926260f2c96883e32296014c0f8845b091a0734943831503d107364c08517134d014e968914b07c61d9cabf813f091a014c22d801b25ea4a042c685991a16238a0c7c0e1012a115c14583c5051201542f8931100ee1dcc1118bd510564b6c98992f50c4e0f2c15791cb2afe4b3c1f1837b039a25044bf8a9e80ab063c070807704460154abf418f855601dc0c740e180ee038417782ab072e063e995818e872f10bc690839703d2) (ReplayFast.packedGroup 6 0x2bda042c08515ba2d7c60e8517185a02243e8882d23f60f7c0d9807a811303ec066907b048650545ed4085842a03ec19e87fd10f202141228ac2810b03ec7ab8cd116b101c60af9426803301dc0ac8029044e0b642438019031a26941a7941b24f60d941b681ac8033089cabf802905b201dc038818d0da2269436585330d1e14ac00c812523a60cd454e40179a9e027420c94c50c9a081c00b801d074d01c60388e59090e320c00081e5082e4b3c03283370052005416c848700ee11742d78a0d14f6082c63893a901f617f41e84071844e55fc0328015090e01dc0388ba5031a00044d281e51a9e16ba038c227002a01dc03880cf020501c60328015090e1b446418001083601c47358aa9209900a600a822700ee313a00ac015013602ec05a80bd05b20af4044806501ee089c2438077031a1b443698c83040a00042dd89a50d96021427480e117f614ec5e2802905621c5c62893a281c30b6400a8089013602d405d82bd2bcd026e03b8015090e089c0448065031a1b4c4d286cb016a02ec0428001159500a61b7809b0dde1f2c0148e26810b0b1464181ad03ca569497583c31a4e50a41b380848113022400a848700ee000403e8aca81130054243800100fa022403d407d83ca01f41f14089802a063405d80b505b20af43b380f7044e022447786912321022600a82d90671005603b81590029021604d82b0802b0224093860b090e56940c68077233e51c405e80f7044e0b6407080150562038c2e88085119e2262071c60b017602d401893570572096412b8cff046e01d200ac60b017a089c1cc82a7240a509c38791090e3e18dc00a8be881c302f407b82270112049c3058487031a01dca3880bb016a0b648f28dbd03224424207803106e2038468f83d881c351c4158836f07b1022603b828c810b1d9c746826b12d1013602686b080c3382478f8ff3205a40a433b82f2809f4cbc00f4047803e4c44350826d1215010e042925727a5007e0f4804f008e007c70a8089057218241f880db052e186c2f485d30be617c482490471e4e00b413e83cf0f621edc3de886d0d720384ad283f3291a3d4c0218061049e0c441878fcf0ab2236482284c1036a0c72070c04703d2013c00f8e150c12022430d8f2704fa2b742f890470be6038c52c927517e200a416e8b2e80a300448aa404781c23fec1438089009e182493a948d05ae0fc414b83f300c2047c7a981751c2a011c15c826d03d2019436891111e4e0f3c3d887bd049e0c443db886d2092411c0719513262a3f3c2ac90450242080c0288e68824305c476684db0369047e04480e11ff60a1c027927503c903860278337031e0224117918f05320a6c848865f009e05d470a81e9066e06a47938201079e1ec4418860901c6006c27b803120920384a43810f02ce047c0908fcf208619e425085230939059e19b81a9011208bc8c78299009e0384a43810f1e4e1824071801b0cbe0a6c018817504da3b340b3831d0f290386027860901c6006c044822f0cbe463c14d803120920a6484883371e4e05d40f480491d9a059c447904327a2573c070422f809e0cdcad281a9809e022414681758a724fd2044c1e901c62b0407181e92c1a022419b80e302ea075c0d481f7251506a60f480e31a8505d679381e9011209ec100823d0f6e1f9c0ba83ad066e013c70a828d00d64ccc188834082eb3c9c0448337078a37c44b283ad03d209ec02783df01c626744af8999243e080442e8813080200b40ba87b281133fec044828b1c2a038c0f481a904ca3b320d4c0891ff6038c0f48011069a269c28e85170a3e1b2c369897f1302260c011943c81133fec793804f03d2007c9f29363035207a4027801f1c2a05c47668011005a1b4482480e300d6147428f88d912e23f3c0448d9c8353013c9f28f531e4e07a400f8e1500ca1b4488882031cd207a4027801f27ca4d8c7a980e313c60b8415d8f75054e0c32027c7bf009e092c0718420809f013c1a68ffa809f0cdc1d4824b206616b47a98603009e0efc79382010b5a3d4c19b83c51be2259413680e303d20e1c0d481f71d9906a611780330352172c17282bb05bd092e1d8826d1e4e0ae481983b504020a247a9824b0f7a1ec411e43b587fa38521d8c057075108062f685ef0761038e03b80e302b2041c05a80e31c2a080411381ef23fe0a341d4818f290e0ed4784858e876b3fec0ba80e102424eca1d4ce1507fa40ca100c07728d649445398c0c81c757ac0f483f901f602f479380571c2a09f40a5904501c617b42f7904707524122071c0e31ff607a41fc80fb017a3c9c02b8e1504fa052c8228add28d6102c1e787b710da382c823863d06724fb488185f3001e4124100859a81c707a479380571c2a09f456e83f901f602f403290470bda18f41e787b90f2e1b448248065208e17b407186991f9e538c766831d02e23b6a1d8d049012a411a1cec0771fbe1382077c46501dd0e5e4a186f9150d0bde27890c3174a2efc03a8c1328160d8a129c0fb2a5908de11b802504a6276486141a39146068a128c01119dd01ee02a89e680bb396c1cb805d2aba41a421589e680bb0e5c0af8fd925260bdc4f3805d291a503c246405d872e057c128882b17aa189c4f3929305ee3f6404a85f1088e0e743b48767092624bc9f485970ca632fc03d89dd155a01741c18fee873b)) (q (ReplayFast.packedGroup 6 0x3dc0938191152a2fec18f8a6e809b03dc05e80ff045601dc074804d01f636e4506404d80023e4409186d1020600940008077024a057c026812924dd013607b80bd01fe08ac0918125002a002c0a380b5017601dc2cd84d90396580c4f280b5017603fc07b840b002a1fb40268934825343e421f8898824b00047f74123820603dc05e80ff0456000403b8123024a03a4094812d1fde01dc0af81cb025d057e14081a0825f02f4005840b002a11744f28a171416286c17d89d514320b8c51489f906ee2822096c0e90016009403b8dd91f2e3e0c0b78442825303ec5068dd902de3e0a092c12301ee02f407f822b0016102c0128001002a1174b1c87510ebe049c2cb90ef024a241a093c0bd0816002c467807703224f3454a8bfb24720a3413c8300824b1d44b1c949d0b2e178c87785b1218a0f9442c83af1086491ca2983d68247051c05e80b50176002c20580250002005403b8271153a23bc5fd81230ea2233c0c8859721de0f9413a83a50539048e05e800b002a2f2407b80bd01fe08ac05d8147016a102c03b8a9d11de2fec0bc8271066e0054a4e80a300160094000845d02462e7c5ce875f0b62216c3d090f314f62a4431e962b205d048e05e840b002a5274051800b004a11748728bab179e531c3ff87a703562ae4533863d05d23e5a081c02502062f7c15841038bbe174407b81031a46048c05e800b0816009400082b1053e233c13a8f90824713ec081c5d901ee02f407f822b016a02ec005840b004a000400a845d02060ac4777829b0c6a233c6de8bc907c258ac937404d84b60132081c5d9004a0ac431788de81ab009400081cd07ca2e92005c00b0da2035206cc40b010204b40c0829105d2072206ac0d50816005415f949d0016117435486ab0d460364325808b020604b40c082750bf9040e00586a30d520364045874b01aa102c01280770672040ca3281231266048415893ef207d040e19c874b28da183c1a940d980161b1c15f800b0d5602043b080250002005407e875305621b7c37086e301b2040c5b587ca82074d5c9a881a281ab002c03b94710d5602160c2838e8017002c19b80d51e66021206ac00b08160cdc3b088ab011300543f64085804a021415f8088810b0214387800b081600540c2958118a21ae43f640858ec2002c19b80250469002e20580250002005403b845d0016021415f808102060dec06a8a9d0d760c64ac286e106ae43949238ed082070afc0428025011300545ee4085804a0bd4042840b0d8a002a042c00b010a040c012837b0e561534044845d12f60dec39585830ec202dc4b588ab25ee0b6a044c02506f61cac2a6800b081601dc22e8271016e0222081c00b00021174872854d09ea5364008814481ab0604872854d1b89022673893bd293101767368a0c8017002c00a8baa80170afc2058025002a0224005812f00ba040c05b9229030a0352090c1630a850356205807704e257343b08a9d0002035438784f481ab005424480d5273a1aec0128001028e4ebc07f80bb016a1d343cd92628207017404482bf081600940008015218a50ec0c2939d02063fbc05b9228820703fc07b858300020e34628850119fe30ea03dc015081605c4a50405d801604bc04480011352002c09780890816009400080772772531402e82712b9a13d438782b080bb000402e9109087e01ea02ec00100ee0172005c089057e0094000807700160a4463d8abf287641ac2c183950831002e04482bf08160094000801500ee2a7435d87610162002c05b922902060484ac29191298a04941828362824b000474c412181621d8438784f50e2e31ec0944103804a000439594af01d20c1463d848b275d02de1c681fc8017009403b840b04e20afc00a8b0100160e341a2400b881600540054089857e102c012801500ee02dc04482710ec233dc1c6810300172e745e7875d05d2299c0058af282070afc00a80810002040a08fd52d1749040e15f80891d3102de04082910113540c5de402582064af4081806500ee51c404a85f1030a02dc2de8001002a049c1ce843b0c2e4fa404e832907324c4cae283790112541c17e8327008208cc39f802526fa0c2a081c5f100ca01dc16292532206102c08183170671040e929800100ee01944f340b78206185c04a818506d2019403b94710be2561c31c8001002a117424d832928024fa4989848905aa02dc06a8e2f041206dc0b6832f19aa2e945df83cd0ca24fc49c5410380ca561c2de8639002a01dc22e848901aa463c0db94ad293a040c148812d0302149413a888482070054b1b85192cc5038ea3d8a0c81c3197c8f240cd8c7a29ea050c21f002a0b5204ec21f002a248a04dd459275d022690c80a0810b0054244407d85e246d2025d40100320adc203804a80e3500415983d32bde017e0f0906c805302d406781db092d006610f94ad017a07e40e940178d7212f200ac0190052005411382d9090e01dca0793e9019e063400081ad0ece0214044957f159601c400b81d51a9e16048c8805f1d5501c6113801500fa006403b848727d206b40008767005201c45248e531b3102160008a4680e329240388bd480fb021416c833900ee121c11380150032000403e8767031a4644abf8e0b1a9e2922042c019002a01dc042808980020172042c01900520b64243807708ba03ec5068085157a) (q (ReplayFast.packedGroup 6 0x49b46df81d9117618e443b909115820aac4cd898d226625dc4a586510cd5006600a93110032573c4d94019802a0aa445d8065012a00641468b1500ca18e4ae795cb0362114c50d8a19142e283c4a8826f1e45006602380650362279200ac8bb0016005400c846706aa189409b402980520054005803101a6302c3e7403180520054069800b23aa511405180b5017603ec23a8473009649d432f8615231e42449508cb901c2018c1b4891d051e0a6c153849d11d62c148c585d50b5243fc104950d156e2fb41be817b233e51e401881ab00421e7c94c8c668097016400a4029801600a41674037809202ba014c015005201dc61287ce805302f40b4800b002a03ec23a802915ba0e748cf8468805309b402b801501f611cc22f847508162c046128b631805009614b8d392a09008e70c84d31b350056005801f26220054005919f003d006600595ea802b041c005c00b0816000400a845d0032008c3638025017a2afca4e84f121862efc03a8b4300f22e5a012c0190d8e1ae430380230e8a1cfc2058025000201dc014884b07ea0fbca56843f227e0bda014c0190d96000403b89e700321aec35c840b0111008e00c86cb00321d2c01180bb01ee03fc4ec802904b21ae43458cfd017a08ac00080770d721aec6cc86c70a6900a600c868b004603fc07b86b919fa130435d90d5017a08ac2058001069e0ce401482750d8e55f2014c023017a00643a5800b081600048f28399119e3fba011c00b0816009403b802327c6289a011c019002a01dc35d86b90d96008c8b38f448047006435d90d50d960094a09807727d21a2c005840b00020e6c27c809d0732233c15a809b006e3fba00cc077009a028400c800b0002005401180290b361dfc2cb8537130a26a2014c023009600a4000804d004a02e202ec399119e03a2025c02900460134012800100ee01c4025805d143101c6205804d00ee005400c94010016423c556405da9f203ea025c02900ba012c0118077009a5004012800105c601c494880fb1b1653e403d8513140101c60058019002a165a02ec025009a002c2058a268097006400580150b3500a600a800b00ee0134a008019004a00041b1908f146d008e00c801102120bf404084e718f600a42458695002a002c2cb8025009a504c03b9401081612242088023066e0e6c4924023802202040a2802300521fcc000807713ce31ec00c8029002a1dfc24589a480530064008810908160054012804d0016000401485970e4e03ec8fb94728053004400c8109009a002c2058025000200541b187510e4e3e4200cc04d0016009400080150052228c549804b0032004404081450956178c7d1401980020094451800b08161d4400a845d003246fc042404b804a504c03b93e90002087ca5681d301a20944134402980ba00940268077005252b49f180cf293d00a6025861900ee0134a00800b08160094000801508760acc513802921d6101c9dc8185134a249460c82791f0a2c8c3fd80d880970174026840b015a0354081812100e2012c19c802500020b02025c00b00ba01dc02694010816009419682fd009501c62ed93b9013e0094026941300ee102c367834f00e2183c13090d9054904862ed800b04fe1aba081c0ad0c2e02b4305802500ee102c05680d5013e040c54e85db00ba0134a098070820701340818001004a102c0058a27067209d47c2410380ba01dc02694010016102c012832d06660bf413082a506ba09d41cb40d5809a009415940ad80ba0094026941300ee4fa4005840b0bce02b434385ab2772426415a40ad80ba009402694130bce01dc9f4800b0816000405690ed27720ad41cc955924d20bf427940ad80ee0134005840b004a0004040843b080e289c056827119aa14f4abe40ad809a01dca00800106623354205800129022e5c5088b7906763e1200cc00b08160094000807700320e640d140858bc60f8203ec63117490176026800b0816009400a807729e2447a026c07d0bbe03fc07b800b017a0054205804d07320a9c2e881390bc21bac35e86b10206021411580250002117402e80ad030a103a056c40309ea33540c1405d815a102c00580bd009a0e6415380f701fe01f42ef85d10272178437586bd0d62040c042805d0d9a33c2056c0d5001602f4205804d07320a9c07b80ff00fa177c2e881390bc21bac35e86b1020602d405d88ef17f60d7c827850d0159040e205800b0732005403b85971dda06443e089ef03ea529a03ec04d054e102c00580bd073203dc07f822b0002005403b807d0b2e166c77681911b3e2fec090823313dd01f602682a70816002c05e8399004a000400a807708ba0214877807d066e035405683b307ca056415e40d5881601dc51140ad801602f4205804d073203dc07f822b016a02ec47781bb17f6498c94f825b0da2102c00084f519aa14f406a408580ee06446cf86ed17f60484373407d809a03dc05e80ff0456002c20580250002005422e85e321de017403e8907218a05cc27a8cd5142101f61bd83e080bb02f402682a706f603dc07f822b004a000403b807d07ca017203ec40b002a52740058025000203ec48380ad218a09ec0b9843d13ca167c03e8084809b03dc05e80ff0456002c2058025000200540818123009a1d44092859721de0f9448386d1218a05cc1654125817a102c00588cf01fe) (ReplayFast.packedGroup 6 0x1b441438acb04da3cb40798efd047e1ee43cb87b1100a1f0c30483f3087254b4a93845d0cf63e747d28f591d323e9c79b8ddb222e38b48a3934f084e0b0c76b87a50009012e01a8393233e0a9c0b48111231e0fc4022c09b1c2100d6016834d005100ce23b8475014100b60168035233e0a9c08780332562026c8c78110807b026c0e5801e806700a415382870732044430c8785122500b601482a70182023c0168387050e0b44088402dac1e00a68cf8029005a00cc0148057054e00f470880fb00ca077404d810b15ba463c31e8174807b0a9c014803300ae0184708403380520a9c1f8815a805b0e4c09b4029a33e015c5658029005a05b407980570206043c74c8ddb00ca1b44a9a823f0f6220c47d38ce709ee1b4401984fd2a5a549c1de86d32ac2161c7bd40339f4245fc9a34029805200b68cf8efc805300a402b816d054e040c08786d1005a076c022803d1b2600cc1244045a99a00ce2a08032807b21fc2a080330f8a3cf41398de0806717d401e91d3032e4f242568747089900b6087816d00ae1b446ed952d1d320194a9a832b0f721e5c07981711b8e04ec0cb81151ef500a602b816d054e043c1bd8113009600a409481db010601143688065005a00cc139807701ce3a8203bc00103d210b4aa140339bba3792016c0652a6a29ec0168de31bca364c0198076805b0194a9a802d04e6024475080771d3d0246a9a80e700ee3d7c6e68faf01223f02073cfc31ec23ec47a08091829a38b203bd0bd0f62201403b86f50ac23d8c98f8fb280ef42f43da8873213a26dc7ad404580ca3c147818dab1de63a0477f8ef7046200ac1e4842714f606740cc86d11e0e17ac37a88370c86149c43887c3100a011407c8293269e10e49a186550fa21fbc0d9824d06b100a60e680651b8e1b440cb84f500522e92025c11300963e8c0a58ad28097044c02b816d054e019409481db007a024418981f5029629ec584804b09ba151458585610d562c42025c0771b56012c7404077aa6a039c6f38de51ba2364c37a803300ed039ea9a802d047e1ed4439804b1d42039c6b68e9283eb05b4089803d0626076c0418057054e040c0328e9f1e063d7c7df8de30bda0ef49ec8f7f0f621f0c07c835110724464a8a4113a33e1b440b684f519aa044c27a8cd515ad018604d918f04e900a66ed8fa51f4e3a647d1814b1dd23decac883110051002e00580608027002c009401b8036099a0f6c00b10ed0066005801883cb002c1c440878016021a0f0c00b0599076e00588b883b3006c17841d5803610da0aec00b02b9074e00593788397002c4dd41c9801608b20c9c00b0325071e00583148383002c0e341bf801607da0dec00b03fd06ee00d8412804f002c01341b780360f6a0dac01b071d06ce0058240801b002c006416b801605aa0d4c00b0471069600584488157006c055406d801601b20d1c01b096106860058952833f002c259419b80162cba0c8c01b1a65063600d9384830b006c19441838016184a0c0c00b1a8505e600d928482eb002c4ba417380162d2a0b6c00b29c1059e00d8d2681bb006c06e4163801644ca059c00b0165057e00589b082b7002cb0641598036580a0a3c00b1311051600d8be8827f002c9cf41398016514209bc00b163d04be00d839a825b006c0ad412980165752093c01b126d049600d89328247002cac74121803643c2088c00b1581043e005932a8213002c4d3410780362482081c00b271d03fe00592c481ef006c48640c180160302077c00b1161038e00588ac81c3002c4c940d98016262a06ac00b1339034e005898c81a3002c4ca40cf8016266205ec00b12a102ee00589668173002c4cf40b5801625da056c00b13210286005899a813f002c4c7409d8016257a04dc00b09190226005848e810b002c4d5407b8016265a00dc00b003501de1568f50805319e484a93de801701dc0058029233e041a03cc0e3174901d603a80011c0d01d67038e09233e01d470682cf002501d6704919f1b1210c407d8dd880e30d241e240619366097202cc00b0925013647f8b96805300a403b800b2a4d012e0b88a0c808b0114088876c807f39a40278e39007e05c49888d8c807f012c73b804f1c7200fc73c80471c862e643dc879709a6374c08a8e57000a06543db886d10821f147398e690d361bc437a8e7509ae12ec27b93c30a41012e0278e39007e39e40238e4317321f1473987b90f2e134c6e981151cae1a4c08787b70fce019472e834306220c2a01fce69009e38e4721803f261e013201fce690bf6011c08b8115007e012c7398e5709460c0c02c8d8d1cc605c43688e5d03d20ebc0e08b730f6d01660cd8e68809b011c3ca81730da23972025c117022a39cc72b84dd29bd00fe0878117172239ca01cc0a701dd00c6107837d076d006693a80268027117400989b318664742009c5f9212653ac96d803f002a00e400989b31b7e01941579567051a1d9c193401580ca17e431c88bb002a006c00c854d2a92564c4158001006226cc0d88a1912a2285c0df821b2702283a018c0010032474426080652a92067c09b9593012a16fc2c58031073213e40f6813e80630dcc4678061039611d450c4019800200546df801903b200c44d981a5008e296c0eb895f150a29e417682ee806336fc00c81d9002a49b401881a5150a257c0de8a788063)))) (q (q (ReplayFast.packedGroup 6 0x8c03380610b1206f402c89dd141a029c01f82a702da00840f0828d00ed018600b87610daa1ad401b93750e46572c45582bf010200d4506917708ee284400b87612186250418e935d1a26062ca2180588047005c01a82bf00c2020402a917700462842030c0170ec21b5435d803726ea1c8c4558589037a016402a87ed1bf900d601a806b0016018403195bc801f006c1c6876102ce003ca314061806a002c2c4806100d6018a030c0610a3a2e92031c00100aa376a030c47703d200d6088851f00d600d402d8037002e1cdc00486170c3206342c4809b01f645dc02a88e1064100d61518008806302c45d2401b8036005c01b896a8037002400b803700360dac005401b802e00dca5786e3061a0afc0048081057e45dca968a7f172e2e2c1be8f90802f1d8435586a9006200d404a801b11821ca40c881b50dc218240048017244e052490382b68037006c35186a90d8e03f4045803500621aac15f83d50102018a00dc6c700361b441e28061004d0076370801c80c7073428e8108806b00d4383809b024a261201ac707130a00d438d871f0d461aa435582bf020e020407480630afe091c1ea815080c700c415f85192a0501869948008806b00c428e86a90d46018401a808b0a9a02f450c8a1713f244e489540358d461aa4030808b020e0afc2bf803513aa02f40c08a19141e283403f8a14806b1c7c89a86a30d5201840458107057e0444031809d150a29f4238803480c700c428880630d461aa4030808b022215fc3a5871f0d5604d41be808f012201b4068808301b1024635486a3020e1d2c38f86ab1766020c5c4408f8afe01843a5871f0d461aa435582bf174e2f5c041d23704ee0484770837280db00e40d3878b17862f2c4138dc1246d018e2bf86a90d46018408386ab057e491c5cd8063172a29e40d380d280c701843a5871f0d460afc5eb8bf504ee141c7708a9880c31c1c4c2403180621aac0e086a30d520afc3b08a7f01c22e5c030837b06fa2e2c0368107006e2ec45df81730e52153403181eb174a2eec03fc53f007101b68c8875316620a7c0934063977a0384083808b08ce2ce45df91391e61018635581c102e61aac15f8a7f03822e945cb8bbf23761ffc3c78a1101c211f403580ec80631aac0e082bf0dc61b8453f80e117162e5c5df81730eba00c43ff87a724c20df40bd8154806329fc0188b8a80b7311c0674039841a00e2007c5f3001d007600e913a80a703ec0cf404f82c2068a024c47905fd011e35c835a808b05bc7724037802a019404a83e325a21adca91818f00aa0a342f881270c521ad483386bb2b961354a2a8111267e016c22d81ed006b026c0f4401d89aa005602c8065006a015414687cf00aa002c01a861700ca0254ae581850be22f54989882b25b600540ea84152122037403187750d722fc401b81e0802b17c401a861700ca0254ae581852626002c07d87cf00aa09b4ad280471c2236d46bf8dbf103e474411d803f09821ee43cb801d1c3a135c54080e5002a0a8200ec4291db238840f99008802b00d400e8065012a185cae58185008a01240a383bf0ed20e1c02c805316ca3844997801480934ccc02a8065051901160328095003a011406d88ab0ed2051a022c06500c2119c0448053008e06c405e401d80ca00d404a801d2b9612d200ec6bb0be2019404a861726fa2fc400e81af07ea5054595804500a21f3c02c81e0803b019404a95cb0c2e06dc5f886bb26fa0074024802708ce0224084805518d9012603295cb0be201649898452803b019400880af003a011c02c8178808f119c044804e808b56942ab926900b2105201ac00b0013056c09b800900da204436886cb044a0eec02386050cbe00d40f2804918f632cc496815900fe011201ac0470cbe1814036822507761b4490e88110012023c01a80830122070466a8c8b279502462518d6b09e900d64088035011f0124a454035808e197c32c806d044a0eec30288110692487423d8189083e0e4c08580570012019407d89e5006a53e2041c0470cbe0112023c06d044a0eec36586d106921da490e881100122694afa8047011e49d406f872d0c16020c54b847b03ca41e40fd408f80da0d2402380458012015c0224047a0ea182493a94ec801301b40048349026d00260368ab500124a8405b808f08ce011a047c0b70bea0244302806d0da22ad4032808f069e204490e82250376030400282b281830a3c7a440b780da00242df834e812301b42fa898700da2ad4afa8b0300124a8436982d703e2428c23380471645023e22e945a80db01b409b876921ea07c416b8747038a572a036c13700da0a3c1e2810b243a25946f888151e91020e1b080cb2b2101b609b876921ea07c40f783c5021637c402b808f231e27940418049019631ec0364083960e02240d8406d8c1601b4ac880510105023e186813681071aec6db4077a6ea572c12f82d280db0b4484682630e9602ba030c0592541012e1d180c7020900a636880050ee605a42c49207020636042bf8763016e526c5a981e5218625ac0368075154e2e5a002c04b005204dc369804b005200140e782a700c204448c791a5011101860258029022200140e181cf0b720a9c01480fb231e019414383cb233e064a025c391000900a600281cf259a002a002d19f02da012c0b48029054e043c1bd80a300ca) (q (ReplayFast.packedGroup 6 0x231c9538019167900a60098029069a016a014c02b00262f3c01080cf0052008c3ae88b313fa22dc96580a3176a078c0f380c7167a072493a804722f62e341218325051e2dfc1bd831a80530d34009c029002600ae067806b142d00a601581d3037e285c8ae802880570154148801302e2285a014c0cf00d600a4b0e803c8053008c014805b0056011459e402b819e003c5e74029819e2b6cb1a8069008500961bd801a8043120c019809e802f02f406a82150c7a061a007c00f05ca002c00288490045003e17280078016000401b82fb00c50016114876b21ea0d340048007001e057489a8065000a009401586d12aa5003e0038009005616fc114888101fe55fc967800700ca01c4004876b0002081464186cb061a001400789610132013c22081651bea0e9a003c071045202cc00392cf01fe22042df832308ba29ec0918ad3175a027c5ba80f1166d001e02080790059000602c80070b6a0a54000400f80560d8a000c017000200843b186d480030084014800700b200042bf800f0ec61d143a5898521860f8c68940218d96001c2bf800f00b2000401486d12186008401b85b50ec601340258252809b0004392949b0dba0dd40fd83dd088e06b2014c059000e00dc010800f174a00a4000801b0d96012e0028c51084a304a014c021001e0a44037804d002e2402010c773001e04fc7b380070afe01642da845d0ec6026c01087790a4a19441728029066e0b240d085fd248d00a63b9800f00bd00860078773027e001c01b804b00520082025c773001e012c02fc13f004301bc010404b801e1dcc003806700aa016400080370b6a1b448618a1129f210ac5aa816b1595001e00d803700ea001c3b9800f0102001402f86d10012012a02fc00716b6017a03ac007050e017e0038763002e56148be91250dbe1b748ab85bb03de07c409782d7069e001402f8334800f0164000807d000e003c3b1801707c602ac03a81c12cc5001e0078773038e0e4c003407d965a003e00b80370b121d8c39186dd0dbe1cac1c9912522fa232402c85bb03de003c96840758e46489c265405980b230cc8bb405998661dcc02a8037002e016403a810f003600141f192b080eb020403a85ff07560c7426984311c6d016600b8c330ee6020402c407583822efc040800708ea04fc766406d85f618f405440678b1201e202fc05f0565014636a86a50d5a04f46914047a31e009a00cc243003101168bd8026808320441a7401180220afc50d82bf00d60352008c0110a3a4b3c15f8bc0802301540088a0d0056376a012c02b0c6100469448011057e01b45e9401184460094008957e804b03ec15f8085182a4fdc0cd8c05259a15342c08c11008a142c5ec882904aa2114012920300cd004615f93f7033649d412b918f0532197c06f82230b0200e484887d501ee004405f804700020a140204045857e28b40ab83a1182a021407d847d04264fdc0cd8c050c9e0324966854d0b023044285840510523244411817f00ce0e2c0128297053a035c90d825700a2074405189bf056100e69dc8096805701d403e863900aa464c00081e90862467c6c18e311c9600ac0b88a8f1c9e045c2638e3d0bda011401c86d1168e395203ec00103d210c4216919f1ca101de6f386f51bc501d601b806280db0bb406a406797c602e41768bee80c701546f28fa507fe00040f4406181aa033c04e87f101b1016607d811e8097335403e403f943603540348ade8073396c01c800107fe00fa021c057002500f602a801280734c44009c0131bfa00046fc401389de37e40098e0308ba10b4211854b1c0237ec98c8a8f025204e47028dff032a073c14880750dee43746d740358726006a016c0fb01023c32011c777004610e4016811b0afa00e2016c0d3008629e41068023087200dc5cf8471172600e40538035174215d491f863d02ee00f459a905f1cf62e1409b810f02064f341c291bf25aa0a5c096802d21aa04ac94a81428087008c21c803701a62e7c2388043172e0afc5d0804b259e2e745c980890c7a15a482f404b80862e5c01184390b0a00e2021ca0b0086146c5ce4043804610e4230803880472e54505811b29ee034c0038ba1173e4b3c53c8b93247e05dc01140399726034c5cf8b9b006e2e542858829104e2114437887b008600e45d087550c7a476c66d866f170a0dec0d482b48073034c5cd8b9f17262e54285882710b2448c5ce882f0f2220a442287a1080a00dc3b98a79041a029c01c404381a62e6c5cf8b93172a142c413885922462e7441787911052211441187a1080a00dc23e80a300862e843b98a79041a00e62af817d007206ac4f9811106f60472021c63d0aba10d201ec0c9108d00d600380d280472e1492c8b34803f15b4895885b10de1e8442c87eb10ca12143ab839f0dfe4b240bd8c690db21fc405286fd0cf2054c02580230231001e0038035141a11dc01e8059003d00f601a801b0042001415f8a0d08ee000401f80a713a9001e0108065006a005c3b08737000e30cc9eb93fd0b1207bc39186dd0dbe003e097834f001e000424c4007a2ee0afc040801b002e001c506800508ee00fc18e80a713b5001e15f808100ca005c39b801b0ec2284466a90c30e1e00a42da81a5141a1ae4a1989a5000e00f422285ae804703140214021806a0afc00d80170ec200dc9ba88ab0e46) (ReplayFast.packedGroup 6 0xd2c0494013800600045e9800d150a0e0c0048a1900d61d641d68b3f0222031c01380ea801b000c50c92cf001714745df4007801208640018001000e2f4c5d687590066286419f955f03c614740468bbf259e2a12003c02104da00240018001000e22cc3fe8879001a27f400980a7002a002c543401580060004967801505f61474a584015800e002445987fd10f20084173866c802709b40068009000e22cc01087fd10f219c41d68b37141a014c28782828017008400482e70025001e19f800905ce001a004c003000a008c05e80a1001602ec1dc87fd10f20024010800101aa027c009c63d0cd9002e0058003000a008c05e82150142008400080d5006e027c31e8013013a058c2ba91e70612005c05a801500f622042be9457028e4052009c0a10006000406a809f0c7a00dc031809f0006000406a92cf01c215bc01b800500460444230807b0026005e00180050222028400080d5013e18f401180bd042a1b5c66d9027113a051c676917b0159005600180050222002c000816b0102071c018805c80170cdc0018005004602f400080d5002a4b3c04e94310ffe1fd400b834f0a2e002a00bc33700060014011800101aa0054967809d28621fe44378163014200841a5809f0aea005c66d894f016a01ec06c857d0dce0e1200ac0bd0a3a0382009c37b06fe0ac414b80d880170344001800101aa01cc856849500f5000e005801d002a035400981110046007c04e803b000500560098111026e006419b802d003a038400a80b103b200e430b86190812051200cc019002700d44088003070e00a2001c01d01aa00ac0108013013a487c42c87eb0ada084400d80ef01c61d6c06c86d900c205ec1c08a290c42113c024863b0cc6000c01792c90cfa4d5408a8783021a47cc3d74019803a00ac01080130046044400c80d50202007c04e40198046007401580210026005415f8019013a03641be90e50306027a00dc013003a009404e802b0042006c06a840d01b200ec0118387061900ee00e802b0042004c1d681b9020204dc088803183520cdc92e814680370074012809d005a038401580210026005401a801b0162008c1bd807b02824432012c02b003a007c05a8651057e035400980bd042e00940188111007900c61c5802b003a007c05a8651057e03540188012804b004c00e80bd042e00ac00f80b50ca20afc06a80d9004a008c1c88031805200f2012c01d003e02d415f80d50056008400982e306fe239c04f401f803a009400f80d8804b00540a7401f803a004c4088023043a0afc06a802b06fe1b64024809e803b009400f801d004600ac009801500360afc058837b0ab647d2012c025003a0444009802b006219445a0803b166e18f43d6403b804a00ec0094031804a00740888013043600ac0188b41194e2cda018c00f0055007e012801d0222004c10d802d00562ce4328801f1782329c5d2401f803a008c016802b0026006c15f837b14fe00c48fa401d803e004c00e839301e9007600e81d7003e00fa00ec0410056004c00a8b5504420ac414782c7003a1f42020c01f004a00d45a0401f902200ac0218651003e0024009875b004201048e0404380560054012801f0012530c031401f804a004c015875b004220440eb837b070e010c47488ed13f229b4599856d02f6007c098844e80872044009802b0eb6008402082e50ca24702020c02b00260076430801d225500ee2b48b36804b0094020854d003a37c41c882bf0076077a00ec54d179200742ad4041804600ac176800a806300b40158013002a56c42b58555178200c45dd4025802a004c0158041004647d41bd912b10ca20040218025023a008c0158ea50772414a020c041008e1da435d90f7069207c40284047804a010c016801502be0116a588062804b00d40158013004600948fa4043808200ac1a3802305da0112020c04100862e0c01a8041002600ac89588651002010c5c182bf14ea005401182ed23ea31d41bd811d16e1010e0208a07002600ac8958041008e012c53a83c100460bb401580150086018a025c013005644ac020804711ee23d442d87a1043656c4011921d03ae2dc41bd91870262007a023c8651002217c3c68013043600ac0108acd05d6281c03490a9077244b4061802316ee4874408865f16e242349908a74808718f45ba4041802600ac895886510020084020802305da47d44bd833b008623541bd802b002a018c158863d052e2e1a021c37b0036286a020c041008600d401fc02b15be0bac4088a8700262ebc01f8b3a80870104408802b002a010c52d82eb019a018a021c041243a004c01582b9005a008400a8043159e0bac031863d170d010e895885b10de1e8442c87eb04361d6c36c8c690dfe1fc49648381221e453c9e982f926121f22020c02d03820d3495d81f10ed245044558040803f44ac42d87a10436007c09991868083169c009403d994e027a016c519002500ae84280128053075c0044019871a0062013c0a7175900660d482b08027004c19b8027003225945e84019804e00645418bab179e033c91f8177167a48745c6402780b6002a00cc89f0027004c01480568027004c0158029179e2b6c06782eb004200546f281e9004e1b446418019004600d41a4830d010e2f4418383bb0cbe57d469e807680332f3c0148adb019e0bac015875d0432))) (q (ReplayFast.packedGroup 2 0xbb4010806303d218f404d8a7b24b2463c5c3828f0db22a22006c00900160bb40018001006e4b3c00680448027003c004400d8012002c1768003000200dc031851d05f5002e001800117a6001c56e83ad001228640068a850706004c00580151d5650c43ff85170f4e2f1c0398bcb0ac205f49738bac802b) (q (ReplayFast.packedGroup 1 0x2450d806b175e001c56f82ed004200dc54380a713fa018c0f4806d22f6026a006c00b00120034007801500122cdc1f38a6c802b00dc00680090016) (ReplayFast.packedGroup 0 0x300020014011400180060034008800d0006000400580131682)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34729 : (runProg 6 (evenMask 217) (s34729,get4 s34729 0) p34729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h26 h34 h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h116 h120 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R Z7650 u34 34),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R Z4960 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u36 (R Z1841 u34 34) 36) u52 52),Z5728,(R (R u36 (R Z1841 u34 34) 36) u52 52),(R (R u36 (R Z1841 u34 34) 36) u52 52)⟩,⟨(R u49 Z2609 49),Z6825,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3830,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z987,(R (R Z5110 u26 26) u90 90),Z987,Z987⟩,⟨(R u36 Z2048 36),Z6003,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2932 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z397,(R (R Z4400 u26 26) u90 90),Z397,Z397⟩,⟨Z1274,Z5264,Z1274,Z1274⟩,⟨Z2235,(R Z6358 u88 88),Z2235,Z2235⟩,⟨Z3202,(R (R Z7208 u82 82) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z645 79),Z4807,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R (R Z5518 u26 26) u90 90) u120 120),Z1510,Z1510⟩,⟨Z2378,(R Z6714 u82 82),Z2378,Z2378⟩,⟨Z3357,(R Z7500 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R Z7693 u34 34),(R u65 Z30 65)⟩,⟨(R u79 Z787 79),(R Z4987 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1926,(R Z5797 u102 102),Z1926,Z1926⟩,⟨(R u49 Z2707 49),Z6856,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨(R u86 Z1059 86),Z5172,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2109,(R Z6063 u34 34),Z2109,Z2109⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z7093 u88 88),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4518 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,Z5297,Z1371,Z1371⟩,⟨(R (R u44 Z2265 44) u60 60),Z6446,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3223,(R Z7244 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z689,(R Z4850 u102 102),Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5541 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6741,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3452,(R (R Z7525 u34 34) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3730,(R Z7747 u34 34),(R Z87 u82 82)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5032 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2006,Z5822,Z2006,Z2006⟩,⟨(R Z2776 u22 22),(R (R Z6907 u34 34) u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4066 u26 26) u76 76) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1136,Z5211,Z1136,Z1136⟩,⟨Z2136,Z6147,Z2136,Z2136⟩,⟨(R u127 Z3061 127),Z7120,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,Z4694,Z492,Z492⟩,⟨(R Z1415 u26 26),(R (R Z5430 u26 26) u90 90),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2340,(R Z6539 u34 34),Z2340,Z2340⟩,⟨(R u127 Z3250 127),(R Z7318 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,(R Z4886 u120 120),Z710,Z710⟩,⟨Z1655,(R (R Z5571 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u49 Z2509 49),(R Z6765 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3510,(R Z7563 u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,Z7829,(R u65 Z129 65)⟩,⟨Z961,Z5066,Z961,Z961⟩,⟨Z2032,Z5859,Z2032,Z2032⟩,⟨(R Z2855 u120 120),(R Z6982 u34 34),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z349,Z4210,Z349,Z349⟩,⟨Z1190,Z5236,Z1190,Z1190⟩,⟨Z2172,(R Z6231 u82 82),Z2172,Z2172⟩,⟨(R u127 Z3153 127),Z7169,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4757,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,Z5481,Z1480,Z1480⟩,⟨Z2358,Z6603,Z2358,Z2358⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7409 u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4920 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1770 36),(R Z5654 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2536 113),(R Z6800 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,Z7608,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,Z7660,(R u1 Z9 1)⟩,⟨Z758,(R (R (R Z4967 u26 26) u76 76) u90 90),Z758,Z758⟩,⟨Z1893,Z5734,Z1893,Z1893⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6832,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u116 Z1006 116),Z5116,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6023,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2947 113),(R Z7046 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4411 u26 26) u90 90) u120 120),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1283 u90 90),(R Z5278 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2240 u108 108),(R Z6374 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3210,(R (R Z7217 u34 34) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4813 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,(R (R Z5524 u26 26) u90 90),Z1530,Z1530⟩,⟨Z2386,Z6720,Z2386,Z2386⟩,⟨Z3380,(R Z7505 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,Z7712,(R u1 Z36 1)⟩,⟨(R u79 Z794 79),(R Z5008 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1933,(R Z5802 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2732 113),Z6868,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3978,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1111 86),Z5177,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2115,Z6079,Z2115,Z2115⟩,⟨(R u124 Z3002 124),Z7099,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4596 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,Z5306,Z1382,Z1382⟩,⟨Z2304,(R Z6494 u34 34),Z2304,Z2304⟩,⟨Z3227,(R (R Z7253 u34 34) u82 82),Z3227,Z3227⟩⟩,⟨⟨Z694,(R Z4856 u120 120),Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5554 u26 26) u90 90) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6749 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,(R Z7532 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z7753 u34 34),(R u1 Z92 1)⟩,⟨Z935,(R Z5041 u76 76),Z935,Z935⟩,⟨Z2013,(R Z5829 u120 120),Z2013,Z2013⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6949 u34 34) u88 88),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4110 u76 76) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1154,(R Z5219 u120 120),Z1154,Z1154⟩,⟨Z2142,(R Z6170 u82 82),Z2142,Z2142⟩,⟨(R u124 Z3101 124),(R Z7128 u34 34),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4726 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u124 Z1427 124),(R Z5445 u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2345,(R Z6547 u34 34),Z2345,Z2345⟩,⟨(R u127 Z3256 127),Z7330,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z714,Z4893,Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5577 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2515 49),Z6771,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3522,(R Z7578 u34 34),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z158,Z3769,Z158,Z158⟩,⟨Z967,(R Z5070 u120 120),Z967,Z967⟩,⟨(R u36 Z2036 36),(R Z5915 u34 34),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2880 u52 52),(R Z6994 u34 34),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z369,(R (R Z4313 u26 26) u90 90),Z369,Z369⟩,⟨Z1200,Z5242,Z1200,Z1200⟩,⟨Z2182,(R Z6254 u34 34),Z2182,Z2182⟩,⟨(R u127 Z3164 127),(R (R Z7178 u34 34) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4773,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,(R Z5491 u120 120),Z1490,Z1490⟩,⟨Z2362,Z6627,Z2362,Z2362⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7422,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4928 u76 76) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1791,(R (R Z5677 u102 102) u120 120),Z1791,Z1791⟩,⟨Z2541,Z6806,Z2541,Z2541⟩,⟨Z3586,Z7617,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,Z7672,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R (R (R Z4972 u26 26) u76 76) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,Z5746,Z1911,Z1911⟩,⟨(R u113 Z2634 113),(R Z6839 u34 34),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1045 u22 22),Z5147,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6028,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2956 113),(R Z7058 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4438,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,(R Z5284 u102 102),Z1341,Z1341⟩,⟨(R u44 Z2246 44),(R Z6387 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3214,(R Z7226 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4818 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1540 86),(R (R Z5531 u26 26) u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2395 u102 102),Z6732,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3399,(R (R Z7512 u34 34) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R Z7733 u34 34),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5022 u76 76) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1940,(R Z5807 u102 102),Z1940,Z1940⟩,⟨(R u113 Z2743 113),(R Z6887 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z3995 u26 26) u90 90),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5182,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2122,(R Z6103 u82 82),Z2122,Z2122⟩,⟨(R u63 Z3036 63),(R Z7108 u34 34),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z460,(R Z4618 u102 102),Z460,Z460⟩,⟨Z1390,(R (R Z5418 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2326,Z6507,Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R Z7293 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R Z4871 u102 102),Z702,Z702⟩,⟨Z1623,(R (R Z5559 u26 26) u90 90),Z1623,Z1623⟩,⟨Z2478,(R Z6753 u82 82),Z2478,Z2478⟩,⟨Z3488,(R Z7544 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z113,Z3746,(R Z7764 u34 34),Z113⟩,⟨Z939,(R Z5046 u76 76),Z939,Z939⟩,⟨Z2022,Z5843,Z2022,Z2022⟩,⟨(R u63 Z2815 63),(R Z6955 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4142,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),(R (R Z5224 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2149 44),(R Z6186 u82 82),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z7133 u34 34),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨Z512,(R (R (R Z4737 u26 26) u76 76) u90 90),Z512,Z512⟩,⟨Z1447,Z5457,Z1447,Z1447⟩,⟨Z2350,(R Z6563 u34 34),Z2350,Z2350⟩,⟨(R u127 Z3261 127),Z7346,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,(R Z4902 u120 120),Z718,Z718⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5583 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6779 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3542,(R Z7591 u34 34),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z162,Z3810,Z162,Z162⟩,⟨Z972,Z5098,Z972,Z972⟩,⟨Z2040,Z5966,Z2040,Z2040⟩,⟨(R Z2884 u52 52),(R Z7000 u34 34),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z378,Z4327,Z378,Z378⟩,⟨(R Z1204 u22 22),(R Z5249 u102 102),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2186 u108 108),Z6290,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3177,(R Z7186 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u44 Z580 44),Z4780,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1494,(R (R Z5509 u26 26) u90 90),Z1494,Z1494⟩,⟨Z2366,Z6651,Z2366,Z2366⟩,⟨Z3320,Z7437,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),(R Z4932 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1813 u100 100),(R Z5717 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6812,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3596,Z7634,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,Z7687,(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),(R Z5790 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u124 (R u116 Z2688 116) 124),(R Z6847 u34 34),(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1052 86),(R Z5161 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2104,(R Z6046 u88 88),Z2104,Z2104⟩,⟨(R (R Z2987 u26 26) u60 60),(R (R Z7085 u34 34) u88 88),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4478 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1362,Z5292,Z1362,Z1362⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6411 u34 34),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3219,(R Z7231 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z678,(R (R Z4822 u26 26) u90 90),Z678,Z678⟩,⟨(R Z1549 u90 90),(R (R Z5536 u26 26) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2399 u102 102),Z6737,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3420,(R Z7521 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3704,(R Z7741 u34 34),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z5813 u102 102),Z1977,Z1977⟩,⟨Z2753,Z6894,Z2753,Z2753⟩⟩,⟨⟨Z284,Z4022,Z284,Z284⟩,⟨Z1129,Z5189,Z1129,Z1129⟩,⟨Z2131,(R Z6130 u34 34),Z2131,Z2131⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7114,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4646,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1399,(R (R Z5424 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2330,(R Z6534 u34 34),Z2330,Z2330⟩,⟨(R u63 Z3244 63),(R Z7311 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z706,Z4879,Z706,Z706⟩,⟨Z1631,(R (R Z5566 u26 26) u90 90),Z1631,Z1631⟩,⟨(R Z2502 u108 108),(R Z6757 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3495,(R Z7550 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,Z7781,(R u65 Z118 65)⟩,⟨Z950,Z5058,Z950,Z950⟩,⟨Z2028,Z5853,Z2028,Z2028⟩,⟨(R u127 Z2847 127),Z6970,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4174,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1181,(R (R Z5230 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2168,(R Z6203 u82 82),Z2168,Z2168⟩,⟨(R u63 Z3128 63),Z7145,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4747 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R Z5473 u102 102),Z1470,Z1470⟩,⟨Z2354,Z6576,Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R (R Z7401 u34 34) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z722,(R (R Z4912 u76 76) u102 102),Z722,Z722⟩,⟨(R (R Z1761 u100 100) u102 102),Z5607,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),(R Z6795 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3557,Z7601,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3823,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z978,(R (R Z5104 u26 26) u90 90),Z978,Z978⟩,⟨Z2044,(R Z5992 u34 34),Z2044,Z2044⟩,⟨(R u49 Z2921 49),Z7021,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z386,(R (R Z4374 u26 26) u90 90),Z386,Z386⟩,⟨Z1248,Z5260,Z1248,Z1248⟩,⟨(R u44 Z2191 44),Z6335,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3196,(R (R Z7202 u82 82) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z618,Z4800,Z618,Z618⟩,⟨Z1499,(R (R Z5514 u26 26) u90 90),Z1499,Z1499⟩,⟨Z2370,Z6695,Z2370,Z2370⟩,⟨Z3326,(R Z7490 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4952 u26 26) u76 76) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5721 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2573 113),(R Z6819 u34 34),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3615,(R Z7644 u34 34),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7651 u34 34),(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R Z4962 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R Z5729 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z6827,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨(R Z995 u52 52),(R (R Z5111 u26 26) u90 90),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R u36 Z2049 36),Z6004,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2940 113),(R Z7041 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4402 u26 26) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1277,(R Z5265 u120 120),Z1277,Z1277⟩,⟨(R Z2236 u108 108),(R (R Z6362 u34 34) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3203,(R (R Z7211 u82 82) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z646 79),Z4809,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R (R Z5520 u26 26) u90 90),Z1516,Z1516⟩,⟨Z2380,(R Z6717 u88 88),Z2380,Z2380⟩,⟨Z3372,(R Z7501 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R Z7695 u34 34),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),(R (R Z4993 u76 76) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1927,(R Z5798 u102 102),Z1927,Z1927⟩,⟨(R u49 Z2719 49),Z6862,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1063,Z5173,Z1063,Z1063⟩,⟨Z2110,Z6067,Z2110,Z2110⟩,⟨(R u124 Z2992 124),(R Z7094 u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4538,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5299,Z1375,Z1375⟩,⟨Z2295,(R Z6454 u34 34),Z2295,Z2295⟩,⟨Z3224,(R (R Z7248 u34 34) u82 82),Z3224,Z3224⟩⟩,⟨⟨Z690,Z4852,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5551 u26 26) u90 90) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6744,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3454,(R (R Z7527 u34 34) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7748 u34 34),Z88⟩,⟨Z917,(R (R Z5033 u76 76) u120 120),Z917,Z917⟩,⟨Z2007,Z5823,Z2007,Z2007⟩,⟨(R Z2778 u22 22),(R Z6910 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z300,(R (R (R Z4068 u26 26) u76 76) u90 90),Z300,Z300⟩,⟨Z1141,(R Z5213 u102 102),Z1141,Z1141⟩,⟨(R u44 Z2137 44),Z6155,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3062 127),Z7121,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z503,Z4696,Z503,Z503⟩,⟨(R (R Z1418 u26 26) u60 60),Z5432,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨Z2342,(R Z6542 u34 34),Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R Z7319 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z711,Z4888,Z711,Z711⟩,⟨(R Z1656 u88 88),(R (R Z5572 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2510 49),Z6766,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3517,(R Z7566 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z964,Z5067,Z964,Z964⟩,⟨Z2033,(R Z5863 u120 120),Z2033,Z2033⟩,⟨Z2863,Z6985,Z2863,Z2863⟩⟩,⟨⟨Z353,(R Z4218 u102 102),Z353,Z353⟩,⟨Z1191,(R Z5238 u102 102),Z1191,Z1191⟩,⟨Z2179,(R Z6238 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3154 127),Z7172,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4759 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,(R Z5485 u120 120),Z1481,Z1481⟩,⟨Z2359,Z6607,Z2359,Z2359⟩,⟨(R u127 Z3293 127),(R Z7410 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4922 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1772 36),Z5662,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2537 113),(R Z6802 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3579,Z7611,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7666,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R (R (R Z4968 u26 26) u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1894,(R Z5735 u120 120),Z1894,Z1894⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6835,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u1 Z211 1),Z3848,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u116 Z1016 116),(R Z5139 u102 102),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6025,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),(R Z7049 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4418 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1285 u90 90),(R Z5280 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,(R Z6378 u88 88),Z2241,Z2241⟩,⟨Z3211,(R Z7218 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4814 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1534 86),(R (R Z5525 u26 26) u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2387,(R Z6721 u34 34),Z2387,Z2387⟩,⟨Z3392,(R Z7506 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7714,(R u1 Z37 1)⟩,⟨(R Z810 u76 76),(R (R Z5009 u76 76) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1934,(R Z5803 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2733 113),Z6880,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3982,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1112 86),Z5178,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2116,Z6087,Z2116,Z2116⟩,⟨(R u124 Z3003 124),Z7100,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4597 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1387,(R Z5307 u120 120),Z1387,Z1387⟩,⟨Z2312,(R Z6495 u34 34),Z2312,Z2312⟩,⟨Z3228,(R (R Z7255 u34 34) u82 82),Z3228,Z3228⟩⟩,⟨⟨Z695,Z4858,Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5555 u26 26) u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6750 u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,(R Z7538 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R Z7755 u34 34),(R u1 Z100 1)⟩,⟨Z936,(R Z5042 u76 76),Z936,Z936⟩,⟨Z2015,(R Z5832 u120 120),Z2015,Z2015⟩,⟨Z2806,(R Z6951 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z317 15),Z4122,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1167,Z5221,Z1167,Z1167⟩,⟨Z2143,(R Z6175 u82 82),Z2143,Z2143⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7129 u34 34),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4733 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u124 Z1429 124),(R Z5451 u120 120),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2347,(R Z6554 u34 34),Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z7331,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z715,Z4894,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5578 u26 26) u90 90) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6772,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3524,(R Z7588 u34 34),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3771,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z969,Z5072,Z969,Z969⟩,⟨(R u36 Z2037 36),Z5955,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2881 u52 52),(R Z6995 u34 34),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z374,(R (R Z4314 u26 26) u90 90),Z374,Z374⟩,⟨Z1201,(R Z5244 u120 120),Z1201,Z1201⟩,⟨(R Z2183 u108 108),(R Z6255 u34 34),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7179 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4775 u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1491,(R Z5496 u120 120),Z1491,Z1491⟩,⟨Z2363,Z6631,Z2363,Z2363⟩,⟨(R u127 Z3300 127),(R Z7424 u34 34),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4929 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z5699 u120 120),Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R Z6808 u34 34),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3589,Z7629,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,Z7677,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1912,(R Z5747 u120 120),Z1912,Z1912⟩,⟨(R u113 Z2635 113),(R Z6840 u34 34),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1046 u22 22),(R Z5158 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6031,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2958 113),(R Z7068 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4454,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1343,Z5287,Z1343,Z1343⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6398 u88 88),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3216,(R (R Z7228 u34 34) u82 82),Z3216,Z3216⟩⟩,⟨⟨Z669,(R (R Z4819 u26 26) u90 90),Z669,Z669⟩,⟨(R u86 Z1541 86),(R (R (R Z5533 u26 26) u90 90) u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2396 u102 102),(R Z6734 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3412,(R Z7515 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R Z7734 u34 34),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5023 u76 76) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1944,(R (R Z5808 u102 102) u120 120),Z1944,Z1944⟩,⟨(R u113 Z2744 113),Z6889,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z275,Z4006,Z275,Z275⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5183,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2125,Z6106,Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z7109,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z470,Z4630,Z470,Z470⟩,⟨Z1392,(R (R Z5419 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2327,Z6518,Z2327,Z2327⟩,⟨(R u63 Z3235 63),(R Z7308 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R Z4872 u102 102),Z703,Z703⟩,⟨Z1627,(R (R Z5560 u26 26) u90 90),Z1627,Z1627⟩,⟨Z2494,(R (R Z6754 u34 34) u82 82),Z2494,Z2494⟩,⟨Z3489,(R Z7545 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R Z7765 u34 34),(R u65 Z115 65)⟩,⟨Z940,(R Z5047 u76 76),Z940,Z940⟩,⟨Z2024,Z5846,Z2024,Z2024⟩,⟨(R u63 Z2824 63),(R Z6957 u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4146,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z5226 u26 26) u90 90) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2152 44),(R Z6191 u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z7135 u34 34),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4740 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,Z5458,Z1452,Z1452⟩,⟨Z2351,(R Z6566 u34 34),Z2351,Z2351⟩,⟨(R u127 Z3263 127),(R Z7355 u34 34),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,(R Z4904 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5585 u26 26) u90 90) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),Z6792,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3547,(R Z7593 u34 34),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z173,Z3813,Z173,Z173⟩,⟨Z973,(R Z5099 u120 120),Z973,Z973⟩,⟨(R u36 Z2041 36),(R Z5974 u88 88),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2885 u52 52),Z7016,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z379,Z4354,Z379,Z379⟩,⟨(R Z1205 u22 22),Z5254,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2187,(R Z6310 u34 34),Z2187,Z2187⟩,⟨Z3188,(R (R Z7188 u82 82) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u44 Z581 44),(R Z4781 u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1495,(R (R Z5510 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2367,Z6659,Z2367,Z2367⟩,⟨Z3323,Z7440,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z745 79),(R Z4933 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1814 u100 100),(R Z5718 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6814,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3598,Z7636,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3665,(R Z7688 u34 34),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),(R (R (R Z4978 u26 26) u76 76) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),(R Z5792 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),Z6848,(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1053 86),(R (R Z5162 u102 102) u120 120),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2105,(R Z6047 u88 88),Z2105,Z2105⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z7088 u88 88),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4482,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,Z5293,Z1366,Z1366⟩,⟨(R u44 Z2255 44),(R Z6412 u34 34),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3220,(R Z7234 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z682,(R (R (R Z4823 u26 26) u90 90) u120 120),Z682,Z682⟩,⟨Z1553,(R (R Z5537 u26 26) u90 90),Z1553,Z1553⟩,⟨(R Z2400 u102 102),(R Z6738 u34 34),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3433,(R (R Z7522 u34 34) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,(R Z7742 u34 34),(R u65 Z66 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5028 u76 76) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2001,(R (R Z5815 u102 102) u120 120),Z2001,Z2001⟩,⟨Z2764,Z6900,Z2764,Z2764⟩⟩,⟨⟨(R u86 Z285 86),Z4024,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1130,(R (R Z5208 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2133,(R Z6131 u34 34),Z2133,Z2133⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7116,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4658,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1400,(R (R Z5426 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2331,(R Z6535 u34 34),Z2331,Z2331⟩,⟨(R u63 Z3247 63),(R Z7313 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z707,(R Z4880 u120 120),Z707,Z707⟩,⟨Z1644,(R (R Z5567 u26 26) u90 90),Z1644,Z1644⟩,⟨(R Z2503 u108 108),(R Z6760 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3496,(R Z7551 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7819,(R u65 Z126 65)⟩,⟨Z951,(R (R Z5059 u26 26) u90 90),Z951,Z951⟩,⟨Z2029,(R Z5854 u120 120),Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R Z6972 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4178 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1187,(R (R Z5231 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2169,(R Z6207 u82 82),Z2169,Z2169⟩,⟨(R u63 Z3140 63),Z7151,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4748 u76 76) u120 120),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1471,(R Z5474 u102 102),Z1471,Z1471⟩,⟨Z2355,Z6587,Z2355,Z2355⟩,⟨(R u63 Z3272 63),(R Z7403 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z723,(R Z4914 u76 76),Z723,Z723⟩,⟨(R Z1762 u100 100),(R (R Z5622 u102 102) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2531 113),(R (R Z6796 u34 34) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3559,Z7604,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3826,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z981,(R (R (R Z5106 u26 26) u90 90) u102 102),Z981,Z981⟩,⟨Z2045,Z5995,Z2045,Z2045⟩,⟨(R u49 Z2926 49),Z7032,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z390,(R (R Z4378 u26 26) u90 90),Z390,Z390⟩,⟨(R Z1259 u26 26),Z5261,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2193 44),Z6347,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3197,(R (R Z7203 u82 82) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),Z4802,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,(R (R Z5515 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2371,Z6699,Z2371,Z2371⟩,⟨Z3327,(R (R Z7491 u34 34) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R Z4955 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1825 36),(R (R Z5722 u102 102) u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2575 113),Z6821,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3616,(R Z7645 u34 34),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7653,(R u1 Z5 1)⟩,⟨(R u79 Z755 79),(R (R Z4963 u76 76) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1873,Z5731,Z1873,Z1873⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6828,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1004,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1004,Z1004⟩,⟨Z2050,Z6007,Z2050,Z2050⟩,⟨(R u113 Z2943 113),(R Z7042 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z401,(R (R Z4406 u26 26) u90 90),Z401,Z401⟩,⟨Z1280,Z5267,Z1280,Z1280⟩,⟨(R Z2237 u108 108),(R (R Z6363 u34 34) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3208,(R (R Z7213 u82 82) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z647 79),(R Z4810 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5521 u26 26) u90 90),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2381,Z6718,Z2381,Z2381⟩,⟨Z3375,(R (R Z7502 u34 34) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,(R Z7696 u34 34),(R u65 Z34 65)⟩,⟨(R u79 Z792 79),(R (R Z5003 u76 76) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1928,(R (R Z5799 u102 102) u120 120),Z1928,Z1928⟩,⟨(R u113 Z2727 113),Z6863,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z249,Z3885,Z249,Z249⟩,⟨Z1075,Z5174,Z1075,Z1075⟩,⟨Z2112,Z6071,Z2112,Z2112⟩,⟨(R u124 Z2994 124),(R Z7097 u34 34),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4542 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5302,Z1376,Z1376⟩,⟨Z2300,(R Z6455 u34 34),Z2300,Z2300⟩,⟨Z3225,(R (R Z7249 u34 34) u82 82),Z3225,Z3225⟩⟩,⟨⟨Z691,Z4853,Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5552 u26 26) u90 90) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6747,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3455,(R (R Z7529 u34 34) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R Z7750 u34 34),(R u1 Z90 1)⟩,⟨Z922,(R Z5038 u76 76),Z922,Z922⟩,⟨Z2009,Z5824,Z2009,Z2009⟩,⟨(R u86 Z2788 86),Z6919,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4078 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1142,Z5215,Z1142,Z1142⟩,⟨(R u44 Z2139 44),Z6163,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3063 127),Z7124,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4698 u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1420 u26 26) u60 60),(R Z5434 u102 102),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2343,(R Z6543 u34 34),Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z7321,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z712,Z4889,Z712,Z712⟩,⟨(R Z1657 u88 88),(R (R Z5573 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2511 49),Z6767,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3519,(R Z7568 u34 34),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,⟨Z965,Z5068,Z965,Z965⟩,⟨Z2034,Z5865,Z2034,Z2034⟩,⟨Z2874,(R Z6992 u34 34),Z2874,Z2874⟩⟩,⟨⟨Z365,Z4238,Z365,Z365⟩,⟨Z1192,Z5239,Z1192,Z1192⟩,⟨Z2180,Z6242,Z2180,Z2180⟩,⟨(R u127 Z3162 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4769,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,Z5488,Z1482,Z1482⟩,⟨Z2360,Z6615,Z2360,Z2360⟩,⟨(R u127 Z3294 127),Z7412,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1773 36),(R Z5673 u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2538 113),(R Z6804 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3582,Z7612,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7667,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1896,Z5739,Z1896,Z1896⟩,⟨(R u113 Z2632 113),Z6837,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3849,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5144,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6026,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2953 113),(R Z7052 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z405 u88 88),Z4426,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1286 u90 90),(R Z5281 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2243 44),(R Z6379 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3212,(R Z7219 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4815 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1535 86),(R (R Z5528 u26 26) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2390,Z6724,Z2390,Z2390⟩,⟨Z3395,(R Z7508 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,Z7717,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1938,(R (R Z5804 u102 102) u120 120),Z1938,Z1938⟩,⟨(R u113 Z2738 113),Z6883,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z3993 u26 26) u90 90),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u86 Z1122 86),Z5179,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2119,Z6095,Z2119,Z2119⟩,⟨(R u124 Z3005 124),Z7106,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z455,(R Z4606 u102 102),Z455,Z455⟩,⟨Z1388,Z5309,Z1388,Z1388⟩,⟨Z2318,Z6503,Z2318,Z2318⟩,⟨Z3229,(R (R Z7256 u34 34) u82 82),Z3229,Z3229⟩⟩,⟨⟨Z696,(R Z4868 u102 102),Z696,Z696⟩,⟨Z1606,(R (R (R (R Z5556 u26 26) u90 90) u102 102) u120 120),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6751 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,(R Z7539 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3742,(R Z7757 u34 34),(R u1 Z102 1)⟩,⟨Z937,(R Z5043 u76 76),Z937,Z937⟩,⟨Z2016,Z5838,Z2016,Z2016⟩,⟨(R u63 Z2811 63),(R Z6952 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4134 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,(R (R Z5222 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2146,(R (R Z6178 u82 82) u88 88),Z2146,Z2146⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z7130 u34 34),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4734 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u124 Z1438 124),(R Z5455 u102 102),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2348,(R Z6555 u34 34),Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z7333 u34 34),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,(R Z4895 u120 120),Z716,Z716⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5580 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6775,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3525,(R Z7589 u34 34),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3773,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z970,(R (R Z5088 u26 26) u90 90),Z970,Z970⟩,⟨Z2038,(R Z5962 u82 82),Z2038,Z2038⟩,⟨(R Z2882 u52 52),(R Z6997 u34 34),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z376,(R (R Z4315 u26 26) u90 90),Z376,Z376⟩,⟨Z1202,Z5246,Z1202,Z1202⟩,⟨(R Z2184 u108 108),Z6270,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7181 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z578 44),Z4777,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1492,(R Z5503 u120 120),Z1492,Z1492⟩,⟨Z2364,Z6639,Z2364,Z2364⟩,⟨Z3317,Z7433,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R Z4930 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R Z5702 u120 120),Z1809,Z1809⟩,⟨(R u49 Z2548 49),Z6809,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3591,Z7632,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,Z7683,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1913,(R Z5751 u120 120),Z1913,Z1913⟩,⟨(R u113 Z2636 113),(R Z6841 u34 34),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1048 u22 22),(R Z5159 u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,(R Z6035 u82 82),Z2083,Z2083⟩,⟨Z2961,(R Z7083 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),(R Z4458 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,Z5288,Z1355,Z1355⟩,⟨(R u44 Z2249 44),(R Z6399 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3217,(R Z7229 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z671,(R (R Z4820 u26 26) u90 90),Z671,Z671⟩,⟨Z1542,(R (R Z5534 u26 26) u90 90),Z1542,Z1542⟩,⟨Z2397,Z6735,Z2397,Z2397⟩,⟨Z3417,(R Z7518 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,(R Z7739 u34 34),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5024 u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1948,(R Z5810 u102 102),Z1948,Z1948⟩,⟨(R u113 Z2745 113),Z6890,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4014 u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5186,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2128,(R Z6114 u88 88),Z2128,Z2128⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7110,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z472,Z4634,Z472,Z472⟩,⟨Z1393,(R (R Z5420 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2328,Z6519,Z2328,Z2328⟩,⟨(R u63 Z3237 63),(R Z7309 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R (R Z4873 u102 102) u120 120),Z704,Z704⟩,⟨Z1629,(R (R Z5562 u26 26) u90 90),Z1629,Z1629⟩,⟨Z2495,(R Z6755 u82 82),Z2495,Z2495⟩,⟨Z3491,(R Z7546 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3749,(R Z7768 u34 34),(R u65 Z116 65)⟩,⟨Z948,(R (R Z5051 u76 76) u120 120),Z948,Z948⟩,⟨Z2025,(R Z5847 u120 120),Z2025,Z2025⟩,⟨(R u63 Z2826 63),(R Z6958 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4154 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),(R (R Z5227 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2155,(R (R Z6194 u34 34) u82 82),Z2155,Z2155⟩,⟨(R u124 (R Z3120 u108 108) 124),(R Z7136 u34 34),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4742 u76 76) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1464,Z5460,Z1464,Z1464⟩,⟨Z2352,(R Z6567 u34 34),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R Z7360 u34 34),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z720,(R (R (R Z4907 u26 26) u76 76) u90 90),Z720,Z720⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5599 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2528 113),(R Z6793 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3553,(R Z7596 u34 34),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z179,Z3814,Z179,Z179⟩,⟨Z975,(R (R Z5102 u26 26) u90 90),Z975,Z975⟩,⟨(R u36 Z2042 36),(R Z5990 u34 34),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2912,Z7018,Z2912,Z2912⟩⟩,⟨⟨Z380,(R (R Z4369 u26 26) u90 90),Z380,Z380⟩,⟨Z1235,(R Z5255 u120 120),Z1235,Z1235⟩,⟨(R Z2188 u108 108),(R Z6311 u34 34),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3194,(R Z7189 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u44 Z585 44),Z4783,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1496,(R (R (R Z5512 u26 26) u90 90) u102 102),Z1496,Z1496⟩,⟨Z2368,Z6667,Z2368,Z2368⟩,⟨Z3324,(R Z7446 u34 34),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4934 u76 76) u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1815 u100 100),(R Z5719 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6817,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3613,Z7642,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3666,(R Z7689 u34 34),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R (R Z4982 u76 76) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),(R (R Z5793 u102 102) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,Z6852,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1057 86),(R Z5164 u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2107,Z6059,Z2107,Z2107⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7089 u88 88),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z437 65),Z4498,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,Z5294,Z1369,Z1369⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6422,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3221,(R Z7237 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z684,(R (R Z4825 u26 26) u90 90),Z684,Z684⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5538 u26 26) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨Z3434,(R (R Z7523 u34 34) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R Z7744 u34 34),(R u65 Z68 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5029 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2002,Z5818,Z2002,Z2002⟩,⟨Z2767,(R (R Z6903 u82 82) u88 88),Z2767,Z2767⟩⟩,⟨⟨(R u86 Z287 86),Z4034,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1132,Z5209,Z1132,Z1132⟩,⟨Z2134,Z6139,Z2134,Z2134⟩,⟨(R u127 Z3056 127),(R Z7118 u34 34),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4678,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1402,(R (R Z5427 u26 26) u90 90),Z1402,Z1402⟩,⟨Z2338,(R Z6536 u34 34),Z2338,Z2338⟩,⟨(R u127 Z3248 127),(R Z7314 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,Z4883,Z708,Z708⟩,⟨(R Z1653 u88 88),(R (R Z5568 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2504,(R Z6762 u82 82),Z2504,Z2504⟩,⟨Z3498,(R Z7556 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,Z7822,(R u65 Z127 65)⟩,⟨Z952,Z5062,Z952,Z952⟩,⟨Z2030,Z5856,Z2030,Z2030⟩,⟨(R u127 Z2850 127),Z6975,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4194,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1188,(R (R (R Z5232 u26 26) u90 90) u120 120),Z1188,Z1188⟩,⟨Z2170,(R Z6211 u82 82),Z2170,Z2170⟩,⟨(R u127 Z3151 127),Z7154,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4751,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,(R Z5477 u102 102),Z1478,Z1478⟩,⟨Z2356,Z6595,Z2356,Z2356⟩,⟨(R u63 Z3273 63),(R Z7404 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4915 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1763 u102 102),(R Z5624 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2533 113),(R Z6798 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3560,Z7605,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3827,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z982,(R (R Z5107 u26 26) u90 90),Z982,Z982⟩,⟨Z2046,Z5996,Z2046,Z2046⟩,⟨(R u49 Z2927 49),Z7033,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z392,(R (R (R Z4386 u26 26) u90 90) u102 102),Z392,Z392⟩,⟨(R Z1260 u26 26),Z5262,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2229,(R Z6350 u88 88),Z2229,Z2229⟩,⟨Z3200,(R (R (R Z7205 u34 34) u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R Z4804 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R (R Z5516 u26 26) u90 90),Z1503,Z1503⟩,⟨Z2375,Z6711,Z2375,Z2375⟩,⟨Z3342,(R Z7494 u88 88),Z3342,Z3342⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4957 u76 76) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5724 u102 102),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2594,Z6822,Z2594,Z2594⟩,⟨Z3617,(R Z7646 u34 34),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7659,(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4966 u26 26) u76 76) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1892,Z5732,Z1892,Z1892⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6829 u34 34),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3842,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u116 Z1005 116),(R (R Z5114 u26 26) u90 90),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2065,Z6015,Z2065,Z2065⟩,⟨(R u113 Z2946 113),(R Z7044 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4410 u26 26) u90 90) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1282 u90 90),(R Z5277 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2238 u108 108),(R Z6371 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3209,(R (R Z7214 u82 82) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z648 79),Z4812,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1528 86),(R (R (R Z5523 u26 26) u90 90) u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2384,Z6719,Z2384,Z2384⟩,⟨Z3378,(R Z7503 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z7705,Z35⟩,⟨(R u79 Z793 79),(R Z5006 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1932,(R Z5801 u102 102),Z1932,Z1932⟩,⟨(R u113 Z2731 113),Z6865,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z262,Z3886,Z262,Z262⟩,⟨(R u86 Z1110 86),(R Z5175 u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2113,Z6075,Z2113,Z2113⟩,⟨Z2997,Z7098,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),(R Z4594 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R Z5304 u120 120),Z1381,Z1381⟩,⟨Z2303,Z6466,Z2303,Z2303⟩,⟨Z3226,(R (R Z7250 u34 34) u82 82),Z3226,Z3226⟩⟩,⟨⟨Z693,Z4855,Z693,Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5553 u26 26) u90 90) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6748 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3456,(R (R Z7530 u34 34) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R Z7752 u34 34),(R u1 Z91 1)⟩,⟨Z934,(R (R Z5039 u76 76) u120 120),Z934,Z934⟩,⟨Z2010,Z5828,Z2010,Z2010⟩,⟨(R u86 Z2797 86),(R Z6948 u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4106 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1153,Z5218,Z1153,Z1153⟩,⟨(R u44 Z2140 44),Z6166,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 (R u116 Z3099 116) 124),Z7126,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4710 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1425,(R Z5440 u120 120),Z1425,Z1425⟩,⟨Z2344,(R Z6546 u34 34),Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R Z7322 u34 34),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z713,(R Z4891 u120 120),Z713,Z713⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5574 u26 26) u90 90) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6769 u34 34),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3521,Z7572,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨Z966,Z5069,Z966,Z966⟩,⟨(R u36 Z2035 36),(R Z5870 u120 120),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2875,(R Z6993 u34 34),Z2875,Z2875⟩⟩,⟨⟨Z366,(R Z4242 u120 120),Z366,Z366⟩,⟨Z1199,Z5240,Z1199,Z1199⟩,⟨Z2181,Z6246,Z2181,Z2181⟩,⟨(R u127 Z3163 127),(R Z7176 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4770 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1483,Z5490,Z1483,Z1483⟩,⟨Z2361,Z6623,Z2361,Z2361⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7413 u34 34),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4926 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1785,(R Z5675 u102 102),Z1785,Z1785⟩,⟨(R u113 Z2540 113),(R Z6805 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3585,Z7614,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7671,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1897,(R Z5740 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2633 113),Z6838,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R Z5145 u120 120),Z1023,Z1023⟩,⟨(R (R Z2080 u102 102) u120 120),Z6027,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2955 113),(R Z7054 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,(R Z4434 u102 102),Z406,Z406⟩,⟨Z1287,(R (R Z5282 u102 102) u120 120),Z1287,Z1287⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6386 u88 88),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3213,(R Z7220 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4817 u26 26) u90 90) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,(R (R (R Z5529 u26 26) u90 90) u120 120),Z1536,Z1536⟩,⟨Z2393,(R Z6731 u82 82),Z2393,Z2393⟩,⟨Z3397,(R Z7511 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,Z7728,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5021 u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1939,(R Z5806 u102 102),Z1939,Z1939⟩,⟨(R u113 Z2739 113),(R Z6884 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z3994 u26 26) u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5180 u120 120),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2121,Z6099,Z2121,Z2121⟩,⟨(R Z3016 u90 90),Z7107,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z459,(R (R Z4610 u102 102) u120 120),Z459,Z459⟩,⟨Z1389,(R Z5311 u120 120),Z1389,Z1389⟩,⟨Z2319,Z6506,Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R Z7258 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z697,(R Z4870 u102 102),Z697,Z697⟩,⟨Z1617,(R (R (R Z5558 u26 26) u90 90) u102 102),Z1617,Z1617⟩,⟨Z2454,(R Z6752 u82 82),Z2454,Z2454⟩,⟨Z3467,(R Z7542 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R Z7758 u34 34),(R u1 Z104 1)⟩,⟨Z938,(R (R Z5044 u76 76) u120 120),Z938,Z938⟩,⟨Z2019,(R Z5840 u120 120),Z2019,Z2019⟩,⟨(R u63 Z2814 63),(R Z6953 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4138,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1171,(R (R Z5223 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u44 Z2148 44),(R (R Z6179 u82 82) u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u124 Z3110 124),(R Z7131 u34 34),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4736 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5456,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2349,(R Z6562 u34 34),Z2349,Z2349⟩,⟨(R u127 Z3260 127),Z7336,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,(R Z4898 u120 120),Z717,Z717⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5581 u26 26) u90 90) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),Z6778,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3536,(R Z7590 u34 34),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3774,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z971,Z5091,Z971,Z971⟩,⟨Z2039,(R Z5964 u82 82),Z2039,Z2039⟩,⟨Z2883,(R Z6999 u34 34),Z2883,Z2883⟩⟩,⟨⟨Z377,Z4326,Z377,Z377⟩,⟨(R Z1203 u22 22),Z5247,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R Z2185 u108 108),Z6278,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3175,(R Z7184 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z579,Z4779,Z579,Z579⟩,⟨Z1493,(R Z5507 u120 120),Z1493,Z1493⟩,⟨Z2365,Z6647,Z2365,Z2365⟩,⟨Z3318,(R Z7434 u34 34),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R Z4931 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1812 u100 100),(R Z5706 u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2550 49),Z6810,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3595,(R Z7633 u34 34),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,Z7684,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4975 u26 26) u76 76) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),(R Z5789 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u124 (R u116 Z2682 116) 124),(R Z6846 u34 34),(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1051 86),(R Z5160 u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2084,Z6043,Z2084,Z2084⟩,⟨Z2965,(R Z7084 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4470,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,(R Z5289 u120 120),Z1356,Z1356⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6410 u34 34),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3218,(R Z7230 u82 82),Z3218,Z3218⟩⟩,⟨⟨Z676,(R (R Z4821 u26 26) u90 90),Z676,Z676⟩,⟨(R u86 Z1546 86),(R (R Z5535 u26 26) u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2398 u102 102),Z6736,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3418,(R Z7520 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R Z7740 u34 34),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5025 u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1950 u34 34),(R (R Z5811 u102 102) u120 120),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2750,(R Z6891 u34 34),Z2750,Z2750⟩⟩,⟨⟨(R u86 Z281 86),Z4018,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z5187 u120 120),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2130,(R Z6115 u88 88),Z2130,Z2130⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7111,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z481,(R Z4638 u120 120),Z481,Z481⟩,⟨Z1394,(R (R (R Z5422 u26 26) u90 90) u102 102),Z1394,Z1394⟩,⟨Z2329,Z6531,Z2329,Z2329⟩,⟨(R u63 Z3238 63),(R (R Z7310 u34 34) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z705,Z4877,Z705,Z705⟩,⟨Z1630,(R (R (R Z5563 u26 26) u90 90) u120 120),Z1630,Z1630⟩,⟨(R Z2501 u108 108),(R Z6756 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3493,(R Z7548 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7778,(R u65 Z117 65)⟩,⟨Z949,(R Z5053 u76 76),Z949,Z949⟩,⟨Z2027,Z5849,Z2027,Z2027⟩,⟨(R u127 Z2846 127),Z6964,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4158,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R (R Z5228 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2167,(R (R Z6195 u34 34) u82 82),Z2167,Z2167⟩,⟨(R u63 Z3127 63),Z7144,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4744 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,(R Z5461 u120 120),Z1465,Z1465⟩,⟨Z2353,Z6574,Z2353,Z2353⟩,⟨(R u63 Z3267 63),(R Z7400 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z721,(R Z4910 u76 76),Z721,Z721⟩,⟨(R (R Z1760 u100 100) u102 102),Z5601,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2529 113),(R Z6794 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3555,Z7599,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3817,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z976,(R (R Z5103 u26 26) u90 90),Z976,Z976⟩,⟨(R u36 Z2043 36),(R Z5991 u34 34),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u49 Z2920 49),Z7020,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z383,(R (R Z4371 u26 26) u90 90),Z383,Z383⟩,⟨Z1247,(R Z5259 u102 102),Z1247,Z1247⟩,⟨Z2189,Z6323,Z2189,Z2189⟩,⟨Z3195,(R Z7194 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z586,(R (R Z4799 u26 26) u90 90),Z586,Z586⟩,⟨Z1497,(R (R Z5513 u26 26) u90 90),Z1497,Z1497⟩,⟨Z2369,Z6671,Z2369,Z2369⟩,⟨Z3325,(R Z7489 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z4936 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R Z5720 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2572 113),Z6818,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3614,(R Z7643 u34 34),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3668,(R Z7690 u34 34),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),(R Z4984 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R Z5796 u102 102),Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6855,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1058 86),Z5165,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2108,(R Z6062 u34 34),Z2108,Z2108⟩,⟨(R Z2990 u26 26),(R Z7091 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4502 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z5295 u120 120),Z1370,Z1370⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6423,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3222,(R Z7241 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z688,Z4848,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5539 u26 26) u90 90) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6740,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3451,(R (R Z7524 u34 34) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R Z7746 u34 34),(R u65 Z70 65)⟩,⟨(R Z887 u22 22),(R Z5031 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2004,Z5819,Z2004,Z2004⟩,⟨(R Z2775 u22 22),(R Z6905 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4038 u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1135,Z5210,Z1135,Z1135⟩,⟨Z2135,Z6143,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z7119,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4682 u120 120),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1411,(R (R (R Z5428 u26 26) u90 90) u120 120),Z1411,Z1411⟩,⟨Z2339,(R Z6538 u34 34),Z2339,Z2339⟩,⟨(R u127 Z3249 127),(R Z7316 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z709,Z4884,Z709,Z709⟩,⟨(R Z1654 u88 88),(R (R (R Z5569 u26 26) u90 90) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2505 u108 108),(R Z6763 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3500,(R Z7562 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7828,(R u65 Z128 65)⟩,⟨Z960,(R Z5064 u102 102),Z960,Z960⟩,⟨(R u36 Z2031 36),(R Z5857 u120 120),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2852 127),Z6981,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4198 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1189,(R (R Z5234 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2171,(R Z6219 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3152 127),Z7157,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4754 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,(R (R Z5478 u102 102) u120 120),Z1479,Z1479⟩,⟨Z2357,Z6599,Z2357,Z2357⟩,⟨(R u63 Z3274 63),(R Z7407 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4917 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z5632,Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z6799 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3561,Z7606,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3829,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z984,(R (R Z5108 u26 26) u90 90),Z984,Z984⟩,⟨(R u36 Z2047 36),Z5999,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2929 49),(R Z7037 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z394,(R (R Z4394 u26 26) u90 90),Z394,Z394⟩,⟨Z1273,Z5263,Z1273,Z1273⟩,⟨Z2230,(R Z6354 u88 88),Z2230,Z2230⟩,⟨Z3201,(R (R Z7207 u82 82) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),Z4806,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R (R Z5517 u26 26) u90 90),Z1504,Z1504⟩,⟨Z2377,Z6713,Z2377,Z2377⟩,⟨Z3352,(R Z7497 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),(R Z4959 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5727,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2607 49),Z6823,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3618,(R Z7648 u34 34),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34729 ok34729)
