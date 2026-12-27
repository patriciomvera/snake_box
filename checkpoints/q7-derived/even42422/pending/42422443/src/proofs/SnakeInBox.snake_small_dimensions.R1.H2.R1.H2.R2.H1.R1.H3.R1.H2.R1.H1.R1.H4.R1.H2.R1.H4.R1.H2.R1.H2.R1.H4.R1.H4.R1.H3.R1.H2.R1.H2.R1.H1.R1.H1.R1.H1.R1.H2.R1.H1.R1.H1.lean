import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855139796094808195088) (lf 57349) (lf 57349)) (node (lf 57727649128485) (lf 74773166784520) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995625029) (lf 127550328537100) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 1044938474622779440) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033517067) (lf 8855274910680699322396) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 127550328922160) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357961242) (lf 1044916484390027284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 8560262128882793775160) (lf 2105591) (lf 2105591))) (node (node (lf 117108525670547) (lf 131953073193006) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150619963546) (lf 6272559592575707807752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 1062942977795899428) (lf 7852564517) (lf 7852564517)) (lf 3473695)) (node (node (lf 221207) (lf 113262583201856) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 74772965359624) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1099008059235991588) (lf 7584211023) (lf 7584211023)) (lf 3227987))) (node (node (node (lf 2483101701) (lf 1179664) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 6376095756) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704738771155) (lf 882808885621522444) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 972888576092618800) (lf 2056315) (lf 2056315))) (node (node (lf 9731956875) (lf 9298113862040845713436) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 1044942872669577284) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555767837) (lf 1098959680723877908) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056881) (lf 107758314192964) (lf 1056881) (lf 1056881))) (node (node (lf 14429905047) (lf 116560447045686) (lf 14429905047) (lf 14429905047)) (node (lf 138551351550138) (lf 74772159692808) (lf 138551351550138) (lf 138551351550138)) (node (lf 15638257831) (lf 846777889042399268) (lf 15638257831) (lf 15638257831)) (lf 3408175)) (node (node (lf 270365) (lf 131955220676686) (lf 270365) (lf 270365)) (node (lf 15839346884) (lf 909808493555515404) (lf 15839346884) (lf 15839346884)) (node (lf 62129856913489) (lf 8707908129171172032550) (lf 62129856913489) (lf 62129856913489)) (lf 3440993))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (node (lf 2885984269) (lf 6375735332) (lf 2885984269) (lf 2885984269)) (node (lf 48934106587207) (lf 972888576092618764) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250171) (lf 1044953867785797680) (lf 16846250171) (lf 16846250171))) (node (node (lf 44533509398537) (lf 117659019165736) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968418983) (lf 115455097012306) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 8560199058696801173524) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 1098993765584617552) (lf 3260675) (lf 3260675))) (node (node (lf 6107389979) (lf 1736788) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241712) (lf 7231889363602151653384) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131957033582760) (lf 103360267517988) (lf 131957033582760) (lf 131957033582760)) (lf 3408193)) (node (node (lf 1315106069458231300) (lf 8043735292514105196622) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 8781650092016033906830) (lf 115454224138252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 7969840210036866383914) (lf 1990771) (lf 1990771)) (lf 3285391))) (node (node (node (lf 2751602697) (lf 95667980976156) (lf 2751602697) (lf 2751602697)) (node (lf 61026049777679) (lf 1098969576328912934) (lf 61026049777679) (lf 61026049777679)) (node (lf 729175) (lf 134148203970572) (lf 729175) (lf 729175)) (node (lf 141304224719037) (lf 7748524324844804292664) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570453523) (lf 123156577386536) (lf 5570453523) (lf 5570453523)) (node (lf 105565532897448) (lf 74769206706184) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892581) (lf 846767993437601828) (lf 1892581) (lf 1892581)) (lf 3440913)) (node (node (lf 51131384569877) (lf 131956428636256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459221260487139332) (lf 1062924286098276360) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16846250187) (lf 127550328799268) (lf 16846250187) (lf 16846250187)) (lf 3342663)) (node (node (lf 1035923583082487942) (lf 8265123247394833252438) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133605092925651) (lf 891806189405683724) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 891813885987192880) (lf 2007157) (lf 2007157)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 92368640737296) (lf 155659) (lf 155659)) (node (lf 31339370061833) (lf 81370235961356) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734814781461) (lf 972875381952888844) (lf 46734814781461) (lf 46734814781461)) (node (lf 1112522164304265398) (lf 945863679390810160) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13624369291) (lf 8855301932278463594524) (lf 13624369291) (lf 13624369291)) (node (lf 4362477585) (lf 1044932977064927282) (lf 4362477585) (lf 4362477585)) (node (lf 1126021967331868874) (lf 801722100888240148) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056439) (lf 1098979471933538360) (lf 2056439) (lf 2056439))) (node (node (lf 116558702747794) (lf 105564793733166) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738222026781) (lf 7453151213295266594824) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638241477) (lf 107756703318052) (lf 15638241477) (lf 15638241477)) (lf 3195173)) (node (node (lf 86441664369572614215221262) (lf 123158187999296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1486246157188947978) (lf 8560262102494514708488) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16175194347) (lf 891803990382477350) (lf 16175194347) (lf 16175194347)) (lf 3473751))) (node (node (node (lf 4630618117) (lf 123154966773776) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 81370236092436) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319253) (lf 945859281344233484) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 115454224498736) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 8855446047466539712540) (lf 11745222795) (lf 11745222795)) (node (lf 133053390676114) (lf 945864779774967878) (lf 133053390676114) (lf 133053390676114)) (node (lf 12839366271999406669852) (lf 7748461254658811691028) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8657969217) (lf 972885277826285636) (lf 8657969217) (lf 8657969217))) (node (node (lf 5972959253) (lf 138550679928886) (lf 5972959253) (lf 5972959253)) (node (lf 138551351550108) (lf 1044909887320260616) (lf 138551351550108) (lf 138551351550108)) (node (lf 16577781927) (lf 945857082320945188) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 270353) (lf 123159530176596) (lf 270353) (lf 270353)) (node (lf 1695823) (lf 81370034634764) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 882798990016774186) (lf 62129454063665) (lf 62129454063665)) (lf 3539297))) (node (node (node (lf 9597689991) (lf 9298086833846011674640) (lf 9597689991) (lf 9597689991)) (node (lf 4094042149) (lf 107758515421220) (lf 4094042149) (lf 4094042149)) (node (lf 135804250415303) (lf 6174670860) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727732084845) (lf 129749620588592) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87970662170760) (lf 138549740404776) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925142) (lf 118753631895640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471083827036192) (lf 1098959680724140052) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3350935) (lf 134148203970640) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 1966192) (lf 14698127515) (lf 14698127515)) (node (lf 106115557171361) (lf 8707628889501600137224) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742795) (lf 972886377069330468) (lf 7315742795) (lf 7315742795)) (lf 3547567)) (node (node (lf 10847144912192706764806) (lf 8265105228598277226574) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62128917192721) (lf 129749620129804) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332435) (lf 9002983978956046925866) (lf 8255332435) (lf 8255332435)) (lf 3506545))) (node (node (node (lf 756683911430455428) (lf 102265050841116) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 1062942977796333610) (lf 131403384971431) (lf 131403384971431)) (node (lf 794713) (lf 747678904554389524) (lf 794713) (lf 794713)) (node (lf 1153060609606975676) (lf 909828285973217336) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14161191059) (lf 8855364989270316662824) (lf 14161191059) (lf 14161191059)) (node (lf 12886417576) (lf 828737101985054728) (lf 12886417576) (lf 12886417576)) (node (lf 1990887) (lf 1044926379994693668) (lf 1990887) (lf 1990887)) (lf 3227925)) (node (node (lf 85837127663781805736280076) (lf 113261912113206) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468229559387799623) (lf 828737103596027912) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 8389501035) (lf 115454895603748) (lf 8389501035) (lf 8389501035)) (lf 3260747)) (node (node (lf 26940786663461) (lf 9298167939321234718810) (lf 26940786663461) (lf 26940786663461)) (node (lf 133604958691475) (lf 1044928579017981964) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664576213) (lf 972878680487821360) (lf 139104664576213) (lf 139104664576213)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 9297915697060171284496) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582280) (lf 6375735308) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 64327403610181) (lf 909828284765110284) (lf 64327403610181) (lf 64327403610181)) (node (lf 8658001977) (lf 1062957271447273520) (lf 8658001977) (lf 8658001977))) (node (node (lf 1946296333) (lf 123155772080156) (lf 1946296333) (lf 1946296333)) (node (lf 91882494649641645491159056) (lf 1098979471933562936) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9224371956382669815962) (lf 891794094777827348) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 909830484191166524) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 8855301942174068244526) (lf 1237015) (lf 1237015)) (node (lf 8389140541) (lf 747672307484622856) (lf 8389140541) (lf 8389140541)) (node (lf 1892455) (lf 118753161773092) (lf 1892455) (lf 1892455)) (lf 3326245)) (node (node (lf 1564833) (lf 8043708263219759530048) (lf 1564833) (lf 1564833)) (node (lf 13893197963) (lf 81366276538380) (lf 13893197963) (lf 13893197963)) (node (lf 16040943823) (lf 1044926379994775590) (lf 16040943823) (lf 16040943823)) (lf 3178845))) (node (node (node (lf 10000343173) (lf 102264245534736) (lf 10000343173) (lf 10000343173)) (node (lf 128654538793098) (lf 945837291984273428) (lf 128654538793098) (lf 128654538793098)) (node (lf 134704470204565) (lf 1062952873400696844) (lf 134704470204565) (lf 134704470204565)) (node (lf 114248065300118170422165562) (lf 129749620490288) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 13892968591) (lf 95668786282536) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 1098987168514957382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 846758099175309332) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 7969939304621831503942) (lf 17249050817) (lf 17249050817))) (node (node (lf 5973155849) (lf 131953878499386) (lf 5973155849) (lf 5973155849)) (node (lf 516143) (lf 6789149491433807593480) (lf 516143) (lf 516143)) (node (lf 7584161833) (lf 1062950674377408548) (lf 7584161833) (lf 7584161833)) (lf 3424567)) (node (node (lf 6509830161) (lf 123159664394326) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929432590) (lf 93461307228172) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107241) (lf 972870983906361386) (lf 132507192107241) (lf 132507192107241)) (lf 3309923))) (node (node (node (lf 11208351879) (lf 9298167898639304491024) (lf 11208351879) (lf 11208351879)) (node (lf 7315365937) (lf 118760074313764) (lf 7315365937) (lf 7315365937)) (node (lf 9076798002144061571270) (lf 972892974139195404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 1099008059235991600) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87970662170760) (lf 7822284270745919422504) (lf 87970662170760) (lf 87970662170760)) (node (lf 4362543159) (lf 1098997064119607384) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564909216) (lf 9002956945263654748180) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326217) (lf 1044950569250947154) (lf 3326217) (lf 3326217))) (node (node (lf 14698111115) (lf 123159127523406) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231151800) (lf 882780298319101960) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8255266859) (lf 945866977925742628) (lf 8255266859) (lf 8255266859)) (lf 3260741)) (node (node (lf 127005338443943) (lf 8855419053356566134862) (lf 127005338443943) (lf 127005338443943)) (node (lf 12396716473473078771728) (lf 846767993437601804) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16443662547) (lf 97861903990832) (lf 16443662547) (lf 16443662547)) (lf 3252619))) (node (node (node (lf 92368641532038) (lf 116558702215196) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664260774) (lf 108858027065392) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159866687700) (lf 828743699055018004) (lf 123159866687700) (lf 123159866687700)) (node (lf 1056891) (lf 101161244426296) (lf 1056891) (lf 1056891))) (node (node (lf 14161240211) (lf 100067235512366) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 74772159496200) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315726437) (lf 828755793682972708) (lf 7315726437) (lf 7315726437)) (lf 3375385)) (node (node (lf 103914654638229) (lf 7600923351756606799930) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736550504854511622) (lf 846751502105542664) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175177963) (lf 118753430536228) (lf 16175177963) (lf 16175177963)) (lf 3178833)) (node (node (lf 31339370061863) (lf 666607518017028104) (lf 31339370061863) (lf 31339370061863)) (node (lf 1089988771796639890) (lf 101158828245004) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 138554908754132) (lf 1098979471933243440) (lf 138554908754132) (lf 138554908754132)) (lf 3506559)))) (node (node (node (node (lf 80273610948740) (lf 8855220860888101011472) (lf 80273610948740) (lf 80273610948740)) (node (lf 128105521160329) (lf 115455096930316) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995510293) (lf 101161244229644) (lf 51132995510293) (lf 51132995510293)) (node (lf 7047159865) (lf 108857825738800) (lf 7047159865) (lf 7047159865))) (node (node (lf 5301739535) (lf 8265069172313467502620) (lf 5301739535) (lf 5301739535)) (node (lf 1378164162030886930) (lf 909834883244310596) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 68725718605909) (lf 972858889278455828) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 972880879779774524) (lf 2105473) (lf 2105473))) (node (node (lf 12282159251) (lf 131953073193006) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472891) (lf 828737101985251336) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 134148203610148) (lf 6912794663) (lf 6912794663)) (lf 3309863)) (node (node (lf 1826971) (lf 116562057658446) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212746) (lf 801722100888010764) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040714415) (lf 828753596270444582) (lf 16040714415) (lf 16040714415)) (lf 3293533))) (node (node (node (lf 1105927) (lf 116557896908816) (lf 1105927) (lf 1105927)) (node (lf 4094042155) (lf 1062930883168428052) (lf 4094042155) (lf 4094042155)) (node (lf 9002984002601856041108) (lf 972886377069330444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980598971) (lf 1044950569250865200) (lf 16980598971) (lf 16980598971))) (node (node (lf 26939175837705) (lf 102265856147496) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957911) (lf 1044946171204460618) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843423) (lf 7969876226739257507860) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 1044946171204436042) (lf 3162371) (lf 3162371))) (node (node (lf 1946378259) (lf 123158187999296) (lf 1946378259) (lf 1946378259)) (node (lf 1564847) (lf 8560036922513145774088) (lf 1564847) (lf 1564847)) (node (lf 131957033582820) (lf 909830483788398628) (lf 131957033582820) (lf 131957033582820)) (lf 3440955)) (node (node (lf 15100813469) (lf 131956025983066) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998051014) (lf 107756703219724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507124990184) (lf 1098971775351783466) (lf 132507124990184) (lf 132507124990184)) (lf 3309929))) (node (node (node (lf 13356032135) (lf 7084306414808068325404) (lf 13356032135) (lf 13356032135)) (node (lf 7315169293) (lf 127550328922148) (lf 7315169293) (lf 7315169293)) (node (lf 9076798001593970114710) (lf 118753430536204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 9002857885863061717048) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1812111379) (lf 113260972589096) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 1062977062656868447) (lf 4362543145) (lf 4362543145)) (node (lf 876647) (lf 1098959680724238356) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 1099005860212703324) (lf 3293453) (lf 3293453))) (node (node (lf 51129237069837) (lf 138552693194836) (lf 51129237069837) (lf 51129237069837)) (node (lf 178127595274309) (lf 945830694041813000) (lf 178127595274309) (lf 178127595274309)) (node (lf 15906726091) (lf 1098989367538040868) (lf 15906726091) (lf 15906726091)) (lf 3211591)) (node (node (lf 100617059360903) (lf 8265123246295321624660) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470404365078758055954) (lf 93461709930508) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16846315731) (lf 1062947375842476080) (lf 16846315731) (lf 16846315731)) (lf 3506553))) (node (node (node (lf 5033271307) (lf 138548935098396) (lf 5033271307) (lf 5033271307)) (node (lf 4362477615) (lf 115455096930352) (lf 4362477615) (lf 4362477615)) (node (lf 1794139) (lf 81369229459476) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 7969939296925250109496) (lf 974943) (lf 974943))) (node (node (lf 1946329107) (lf 113261375242286) (lf 1946329107) (lf 1946329107)) (node (lf 103916399583387) (lf 1044909887320064008) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852630117) (lf 93463857414180) (lf 7852630117) (lf 7852630117)) (lf 3490077)) (node (node (lf 103364630364308) (lf 113262180548666) (lf 103364630364308) (lf 103364630364308)) (node (lf 117661570228358) (lf 909801896888844296) (lf 117661570228358) (lf 117661570228358)) (node (lf 16980517101) (lf 127550328897572) (lf 16980517101) (lf 16980517101)) (lf 3293521)) (node (node (lf 57728185999399) (lf 891787499385962504) (lf 57728185999399) (lf 57728185999399)) (node (lf 51133264076883) (lf 5369102348) (lf 51133264076883) (lf 51133264076883)) (node (lf 974935) (lf 103359462211632) (lf 974935) (lf 974935)) (lf 7084252365015470014480))))) (node (node (node (node (node (lf 155653) (lf 6420223621556246741008) (lf 155653) (lf 155653)) (node (lf 31338833158153) (lf 1044909887320743944) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045651) (lf 129749620228108) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 1062952873400696880) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 105563585773596) (lf 11476787339) (lf 11476787339)) (node (lf 4362477609) (lf 129755190755376) (lf 4362477609) (lf 4362477609)) (node (lf 104576584825608357357895706) (lf 1062930883167944724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 8707836081472738623544) (lf 2105583) (lf 2105583))) (node (node (lf 117108525670533) (lf 138550143057966) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227823600260169882) (lf 666607514862911496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 97859890708516) (lf 6778560549) (lf 6778560549)) (lf 3490079)) (node (node (lf 778267) (lf 116561118134336) (lf 778267) (lf 778267)) (node (lf 1486246157188972619) (lf 1044909887320621064) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 7584210991) (lf 765703199339659302) (lf 7584210991) (lf 7584210991)) (lf 3277139))) (node (node (node (lf 4630585349) (lf 113259361976336) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 127550328922124) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119311307530389) (lf 891816085010481164) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615731) (lf 111056849027120) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956871) (lf 8043744272225569259548) (lf 9731956871) (lf 9731956871)) (node (lf 102266796662930) (lf 1062957271447494724) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725987057693) (lf 6936804515414115024916) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056865) (lf 7969939303522319876164) (lf 1056865) (lf 1056865))) (node (node (lf 963870385950048390) (lf 119858981978166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135012671898730652) (lf 945830694041714696) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 891813885987192868) (lf 16040911047) (lf 16040911047)) (lf 3506479)) (node (node (lf 2214830097) (lf 138552290541646) (lf 2214830097) (lf 2214830097)) (node (lf 1933514) (lf 81369229328396) (lf 1933514) (lf 1933514)) (node (lf 62129722695761) (lf 801734195516145706) (lf 62129722695761) (lf 62129722695761)) (lf 3473761))) (node (node (node (lf 4764852231) (lf 138548129792016) (lf 4764852231) (lf 4764852231)) (node (lf 7315218469) (lf 105015708942372) (lf 7315218469) (lf 7315218469)) (node (lf 103367511432038939215151126) (lf 111056849027084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846119099) (lf 1062968266563715120) (lf 16846119099) (lf 16846119099))) (node (node (lf 82208726765350394861289480) (lf 119858042454056) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135801968320663) (lf 1044950569250971730) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555800657) (lf 945837291111841812) (lf 53332555800657) (lf 53332555800657)) (node (lf 3285391) (lf 1044953867785797712) (lf 3285391) (lf 3285391))) (node (node (lf 10537361555) (lf 1753174) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 7453250292487068925960) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957033566376) (lf 1044938474622779428) (lf 131957033566376) (lf 131957033566376)) (lf 3440961)) (node (node (lf 1368103) (lf 8265096221399022469198) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 118753161674764) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255348851) (lf 846770194608521258) (lf 8255348851) (lf 8255348851)) (lf 3375473))) (node (node (node (lf 9740061023700435124228) (lf 95667980976156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 91277957943850287122169870) (lf 105014769352746) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510288981) (lf 1062977062656868364) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653501) (lf 909828285167910968) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10134659219) (lf 131952670539816) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 765686706262343688) (lf 12886417590) (lf 12886417590)) (node (lf 1925349) (lf 91264834125860) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 51131384569869) (lf 138554572243056) (lf 51131384569869) (lf 51131384569869)) (node (lf 15369674949) (lf 1098953083654111240) (lf 15369674949) (lf 15369674949)) (node (lf 16846250155) (lf 129749620490276) (lf 16846250155) (lf 16846250155)) (lf 3162443)) (node (node (lf 1035927981128999046) (lf 8855419057754612645974) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118211795902611) (lf 93463857414156) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389566565) (lf 909828284765110320) (lf 8389566565) (lf 8389566565)) (lf 3375485)))) (node (node (node (node (lf 1161938600137375748) (lf 7600815242275805528080) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57728186064937) (lf 105014769303564) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135158293) (lf 846777889042399244) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913385) (lf 972885277557686320) (lf 7986913385) (lf 7986913385))) (node (node (lf 13624500363) (lf 113260167282716) (lf 13624500363) (lf 13624500363)) (node (lf 7583834161) (lf 1062947375842844722) (lf 7583834161) (lf 7583834161)) (node (lf 999919527894007962) (lf 828743699055116308) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056431) (lf 9003074058645175894072) (lf 2056431) (lf 2056431))) (node (node (lf 116558232961156) (lf 7822284274044454305838) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723839311931) (lf 666607517010395144) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 111055640854564) (lf 16443613413) (lf 16443613413)) (lf 3227941)) (node (node (lf 1319067) (lf 131954281152576) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694858) (lf 1044909887320719368) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194343) (lf 91264834207782) (lf 16175194343) (lf 16175194343)) (lf 3539287))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 81370236190740) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704738771141) (lf 972880879511109644) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255332411) (lf 118753162035248) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892706443) (lf 9298167905236374257692) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322962) (lf 108858027245638) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12839492372788973043740) (lf 7969822183543728963604) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8657838145) (lf 9002983993249698086980) (lf 8657838145) (lf 8657838145))) (node (node (lf 3825377289) (lf 105565599039546) (lf 3825377289) (lf 3825377289)) (node (lf 532543) (lf 1062924286098178056) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 972878680487821348) (lf 15503777959) (lf 15503777959)) (lf 3309875)) (node (node (lf 532513) (lf 131955623329876) (lf 532513) (lf 532513)) (node (lf 44535523139655) (lf 1044916484389896204) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279995991999184976) (lf 909820588183650346) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3162467))) (node (node (node (lf 10134560903) (lf 8265096187314162008080) (lf 10134560903) (lf 10134560903)) (node (lf 3288637453) (lf 108858027065380) (lf 3288637453) (lf 3288637453)) (node (lf 119311441649815) (lf 127550328799244) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926889558125) (lf 134148203970608) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 87970662170760) (lf 100066832859176) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651826838) (lf 1044953867785855064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589668568) (lf 7969939277134040809492) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178761) (lf 1099005860212703312) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 2064508) (lf 12550627475) (lf 12550627475)) (node (lf 141300197728441) (lf 801715503818473480) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742763) (lf 108857825738788) (lf 7315742763) (lf 7315742763)) (lf 3178821)) (node (node (lf 10847144912193109417990) (lf 8855401038958056620110) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1513271053890756686) (lf 134148203511820) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7718199347) (lf 1044928579018391594) (lf 7718199347) (lf 7718199347)) (lf 3539313))) (node (node (node (lf 79174032212100) (lf 105563585773596) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971407) (lf 101159298072624) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709622509781) (lf 765693303332306964) (lf 123709622509781) (lf 123709622509781)) (node (lf 1153060609606910140) (lf 9002920936257845018680) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12013723795) (lf 8043735271623384268840) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 846751500762972168) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1062940778772611108) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 85837127663780156267462668) (lf 123157516910646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1468220762757849094) (lf 7969822176946659196936) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8389533805) (lf 1044950569250865188) (lf 8389533805) (lf 8389533805)) (lf 3293515)) (node (node (lf 31338833174565) (lf 9298240000213807661152) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361377491) (lf 1062942977795899404) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664461525) (lf 101161244229680) (lf 139104664461525) (lf 139104664461525)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (node (lf 101716168335497) (lf 107758515421196) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933972254741) (lf 101160438923276) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852597337) (lf 1098986069003108400) (lf 7852597337) (lf 7852597337))) (node (node (lf 9887580933094851559428) (lf 131951865233436) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1044938474623066172) (lf 1466419) (lf 1466419)) (node (lf 53332555817045) (lf 909808493555744788) (lf 53332555817045) (lf 53332555817045)) (node (lf 1958111) (lf 945859281344397372) (lf 1958111) (lf 1958111))) (node (node (lf 450583) (lf 9298023799943902789678) (lf 450583) (lf 450583)) (node (lf 68723839311901) (lf 765686706262540296) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 6174408740) (lf 7449944167) (lf 7449944167)) (lf 3162407)) (node (node (lf 1269911) (lf 8855365002464456196160) (lf 1269911) (lf 1269911)) (node (lf 15772377291) (lf 747678904554258444) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 1062940778772693030) (lf 16040943791) (lf 16040943791)) (lf 3195229))) (node (node (node (lf 13221568645) (lf 105562780467216) (lf 13221568645) (lf 13221568645)) (node (lf 128655344099466) (lf 972858889748545556) (lf 128655344099466) (lf 128655344099466)) (node (lf 1098997070630109380) (lf 1098981670956531724) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980599027) (lf 134148203872304) (lf 16980599027) (lf 16980599027))) (node (node (lf 7600842263877932630150) (lf 7822203205952626606120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 945866978798223434) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 7969840197942238478356) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 972886377337913414) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330573015638220111880) (lf 1572928) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 1581247) (lf 747672310303211528) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 1098979471933243428) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506487)) (node (node (lf 6510092321) (lf 131955757547606) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 3221520396) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419347177) (lf 93464662769706) (lf 141303419347177) (lf 141303419347177)) (lf 3342691))) (node (node (node (lf 13355835527) (lf 9298239956233342550032) (lf 13355835527) (lf 13355835527)) (node (lf 7315267597) (lf 118753631862820) (lf 7315267597) (lf 7315267597)) (node (lf 8191327264458147414166) (lf 115454895603724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 7969840217733447778360) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10738606216) (lf 8265006128515753967656) (lf 10738606216) (lf 10738606216)) (node (lf 4362543159) (lf 127550328922204) (lf 4362543159) (lf 4362543159)) (node (lf 843877) (lf 972858889547218964) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 1098993765584699474) (lf 3178765) (lf 3178765))) (node (node (lf 14698373275) (lf 131955220676686) (lf 14698373275) (lf 14698373275)) (node (lf 9445602264933595545760) (lf 891787497708060680) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181262891) (lf 972888576092618788) (lf 7181262891) (lf 7181262891)) (lf 3293509)) (node (node (lf 100616656707719) (lf 9298167932724164952142) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756624) (lf 972868784883023884) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16443662515) (lf 972875381952888880) (lf 16443662515) (lf 16443662515)) (lf 3375481))) (node (node (node (lf 92368641532036) (lf 119857237147676) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664260750) (lf 111057050353712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564376788) (lf 846758097832935444) (lf 14564376788) (lf 14564376788)) (node (lf 1056863) (lf 1044936275599687736) (lf 1056863) (lf 1056863))) (node (node (lf 14161436819) (lf 102266258800686) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 945830694041518088) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852597349) (lf 846770192460890148) (lf 7852597349) (lf 7852597349)) (lf 3424537)) (node (node (lf 87971467575444) (lf 8265006138411358617658) (lf 87971467575444) (lf 87971467575444)) (node (lf 127008023109831) (lf 846751502910849032) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484331) (lf 1044953867785797668) (lf 16980484331) (lf 16980484331)) (lf 3211601)) (node (node (lf 26940786663433) (lf 74773166325768) (lf 26940786663433) (lf 26940786663433)) (node (lf 1089990970819895442) (lf 103358119936012) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 134706416615636) (lf 882808885621522480) (lf 134706416615636) (lf 134706416615636)) (lf 6198808649475800924176)))) (node (node (node (node (lf 1089541) (lf 100065222246416) (lf 1089541) (lf 1089541)) (node (lf 101166412513416) (lf 118760074313740) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045589) (lf 1044936275599491084) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528069060857757752) (lf 1062958370958917680) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 5301723147) (lf 8855364982673246896156) (lf 5301723147) (lf 5301723147)) (node (lf 102816619585683) (lf 945863680263340100) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398294557) (lf 81370034864148) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056893) (lf 8560262131081817030716) (lf 1056893) (lf 1056893))) (node (node (lf 14429642899) (lf 138550143057966) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 846751500763168776) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 828760191729549348) (lf 16040927463) (lf 16040927463)) (lf 3326247)) (node (node (lf 1237135) (lf 117661569302606) (lf 1237135) (lf 1237135)) (node (lf 15906463941) (lf 828743699054886924) (lf 15906463941) (lf 15906463941)) (node (lf 8855513644349823500462) (lf 7969822193439333613606) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 117657408552976) (lf 1006706695) (lf 1006706695)) (node (lf 3288686605) (lf 1098959680724262932) (lf 3288686605) (lf 3288686605)) (node (lf 1098995421161226388) (lf 1062958370958917644) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315739) (lf 1062964968028782640) (lf 16846315739) (lf 16846315739))) (node (node (lf 44531361882121) (lf 105564391079976) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669491) (lf 1062960569982378058) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 882786896999645204) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 1098989367538188362) (lf 3187075) (lf 3187075))) (node (node (lf 3959660571) (lf 131954281152576) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 8707610875103090622472) (lf 1581121) (lf 1581121)) (node (lf 1080992019110461608) (lf 103359462211620) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506491)) (node (node (lf 12953329809) (lf 138553095848026) (lf 12953329809) (lf 12953329809)) (node (lf 999912930287337614) (lf 108856349065228) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140753663541484) (lf 828755796099006506) (lf 140753663541484) (lf 140753663541484)) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 92369446043676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365901) (lf 129749620613156) (lf 7315365901) (lf 7315365901)) (node (lf 1777753) (lf 1062968266563715084) (lf 1777753) (lf 1777753)) (node (lf 139105067245757) (lf 7969876246530466807864) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (node (lf 532537) (lf 1099005860212703327) (lf 532537) (lf 532537)) (node (lf 942183) (lf 765703198936973348) (lf 942183) (lf 942183)) (lf 3326221)) (node (node (lf 18143888187405) (lf 123159932829786) (lf 18143888187405) (lf 18143888187405)) (node (lf 178126521409540) (lf 972852292208689160) (lf 178126521409540) (lf 178126521409540)) (node (lf 15906726059) (lf 115454224498724) (lf 15906726059) (lf 15906726059)) (lf 3227975)) (node (node (lf 127005875364007) (lf 9298140914424935563348) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512451469814947858) (lf 828755793682972684) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16846315699) (lf 1098976173398310960) (lf 16846315699) (lf 16846315699)) (lf 3539321))) (node (node (node (lf 2885804043) (lf 102265050841116) (lf 2885804043) (lf 2885804043)) (node (lf 3288719377) (lf 118753631862832) (lf 3288719377) (lf 3288719377)) (node (lf 51133398278219) (lf 945837291111481364) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 945857082992246840) (lf 909407) (lf 909407))) (node (node (lf 5704425491) (lf 116559910174766) (lf 5704425491) (lf 5704425491)) (node (lf 138001394393259) (lf 1062924286097981448) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693637) (lf 972870983906312228) (lf 7315693637) (lf 7315693637)) (lf 3522845)) (node (node (lf 103364831715476) (lf 116560715481146) (lf 103364831715476) (lf 103364831715476)) (node (lf 126457663250566) (lf 7748542312855034740744) (lf 126457663250566) (lf 126457663250566)) (node (lf 16980484325) (lf 129749620588580) (lf 16980484325) (lf 16980484325)) (lf 3342673)) (node (node (lf 57727112241161) (lf 909801897895477256) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972369477) (lf 115454224236556) (lf 48933972369477) (lf 48933972369477)) (node (lf 974903) (lf 945859281344233520) (lf 974903) (lf 974903)) (lf 85771570872336))))) (node (node (node (node (node (lf 90119) (lf 92368640737296) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 1062924286098661384) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995624981) (lf 134148203610124) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 1098981670956531760) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 7600923335263932383260) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 129749620613168) (lf 3288670225) (lf 3288670225)) (node (lf 138003407855819) (lf 747678905225494548) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 9002983986652628320312) (lf 2105567) (lf 2105567))) (node (node (lf 85771907383428) (lf 7084369475098456277038) (lf 85771907383428) (lf 85771907383428)) (node (lf 1548349) (lf 6936642379230459625480) (lf 1548349) (lf 1548349)) (node (lf 15906709733) (lf 101158828245028) (lf 15906709733) (lf 15906709733)) (lf 3522847)) (node (node (lf 778263) (lf 117660629778496) (lf 778263) (lf 778263)) (node (lf 1486237360290619402) (lf 945830694713180168) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7449960527) (lf 828753594659766310) (lf 7449960527) (lf 7449960527)) (lf 3342675))) (node (node (node (lf 1409392645) (lf 116557896908816) (lf 1409392645) (lf 1409392645)) (node (lf 127555698237576) (lf 129749620613132) (lf 127555698237576) (lf 127555698237576)) (node (lf 134704470319301) (lf 909830483788398604) (lf 134704470319301) (lf 134704470319301)) (node (lf 8389615723) (lf 1044946171204288560) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745239183) (lf 8265123215508996046876) (lf 11745239183) (lf 11745239183)) (node (lf 133053390700723) (lf 1098986069003329604) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725718556701) (lf 7305739396888977145876) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056833) (lf 945863680062013508) (lf 1056833) (lf 1056833))) (node (node (lf 1543675913) (lf 123157516910646) (lf 1543675913) (lf 1543675913)) (node (lf 1135012671898730652) (lf 972852292208590856) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911015) (lf 909828284765110308) (lf 16040911015) (lf 16040911015)) (lf 3178801)) (node (node (lf 4362346525) (lf 117661971955796) (lf 4362346525) (lf 4362346525)) (node (lf 15839346884) (lf 945837291111350284) (lf 15839346884) (lf 15839346884)) (node (lf 62129722695729) (lf 828755793683021866) (lf 62129722695729) (lf 62129722695729)) (lf 3490145))) (node (node (node (lf 4764917767) (lf 7822347307946563190800) (lf 4764917767) (lf 4764917767)) (node (lf 4093992973) (lf 103358321360932) (lf 4093992973) (lf 4093992973)) (node (lf 119311441748167) (lf 1098989367538040844) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298289549712696230074) (lf 1098997064119550000) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907429036952849072140) (lf 123156577386536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7010591510958326464662) (lf 1062964968028889170) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106390194929471084095537184) (lf 81370035126292) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 1098997064119550032) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 1785946) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288176160) (lf 7748398197666958622728) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925227) (lf 1062952873400696868) (lf 1925227) (lf 1925227)) (lf 3506497)) (node (node (lf 56628540203047) (lf 8855392031758801862734) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750412305) (lf 6174310412) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 8707755008982864412714) (lf 7852679251) (lf 7852679251)) (lf 3457393))) (node (node (node (lf 92918464454791) (lf 8855220867485170778140) (lf 92918464454791) (lf 92918464454791)) (node (lf 91277957943849737030778894) (lf 972882534281707562) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510288981) (lf 1099005860212703244) (lf 6510288981) (lf 6510288981)) (node (lf 139104664527037) (lf 7748542339243313807416) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10403094675) (lf 138549740404776) (lf 10403094675) (lf 10403094675)) (node (lf 12416630952) (lf 74770012012552) (lf 12416630952) (lf 12416630952)) (node (lf 1990885) (lf 972868784883023908) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 85837127537679366701088780) (lf 105565330604086) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14295801989) (lf 801715505831755784) (lf 14295801989) (lf 14295801989)) (node (lf 15772246187) (lf 134148203872292) (lf 15772246187) (lf 15772246187)) (lf 3195211)) (node (node (lf 1035927981531652230) (lf 9298140915524447191126) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605361361107) (lf 972870983906312204) (lf 133605361361107) (lf 133605361361107)) (node (lf 8389566549) (lf 101160438923312) (lf 8389566549) (lf 8389566549)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 8264898028930557345808) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 93464864047116) (lf 57727649128457) (lf 57727649128457)) (node (lf 51133264076869) (lf 882806686598234124) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986913337) (lf 107758314094640) (lf 7986913337) (lf 7986913337))) (node (node (lf 909820593553129611) (lf 116558702215196) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 7583703057) (lf 1098976173398679602) (lf 7583703057) (lf 7583703057)) (node (lf 1126021967331868826) (lf 846758097833033748) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056383) (lf 7969876248729490063420) (lf 2056383) (lf 2056383))) (node (node (lf 954848892909928580) (lf 8043645202929371578414) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124061) (lf 7748299118475156291592) (lf 4094124061) (lf 4094124061)) (node (lf 15906676933) (lf 5369102372) (lf 15906676933) (lf 15906676933)) (lf 3260709)) (node (node (lf 1319063) (lf 138551351017536) (lf 1319063) (lf 1319063)) (node (lf 14698537163) (lf 1098953083654471688) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 972868784883105830) (lf 16175194319) (lf 16175194319)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 7084369458605781860368) (lf 4630683653) (lf 4630683653)) (node (lf 102266259726474) (lf 882786897200971796) (lf 102266259726474) (lf 102266259726474)) (node (lf 119311307415701) (lf 103360267517964) (lf 119311307415701) (lf 119311307415701)) (node (lf 8255266875) (lf 6174670896) (lf 8255266875) (lf 8255266875))) (node (node (lf 11745222791) (lf 95668786282536) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1044943972181205062) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441811996) (lf 828743701471100948) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249050865) (lf 1098986069003305028) (lf 17249050865) (lf 17249050865))) (node (node (lf 5972860937) (lf 1523770) (lf 5972860937) (lf 5972860937)) (node (lf 516155) (lf 1098953083654012936) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 101161244229668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326259)) (node (node (lf 794657) (lf 138552693194836) (lf 794657) (lf 794657)) (node (lf 44535523106831) (lf 1062930883167813644) (lf 44535523106831) (lf 44535523106831)) (node (lf 111225898279995991999184944) (lf 93463857463338) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3195235))) (node (node (node (lf 11208302727) (lf 8855391997673941401616) (lf 11208302727) (lf 11208302727)) (node (lf 7315267621) (lf 111057050353700) (lf 7315267621) (lf 7315267621)) (node (lf 135804250415255) (lf 129749620490252) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926889558109) (lf 1062977062656868400) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 9731948680) (lf 105564391079976) (lf 9731948680) (lf 9731948680)) (node (lf 9076653868811560468630) (lf 1062968272133914712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958062240) (lf 945837291782946836) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211529) (lf 972892974407680082) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 116562057658446) (lf 14698111123) (lf 14698111123)) (node (lf 141300197728417) (lf 828737101985349640) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449960523) (lf 1062958370958917668) (lf 7449960523) (lf 7449960523)) (lf 3195205)) (node (node (lf 100617059377319) (lf 9298122896727891165262) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513262256791076880) (lf 91262686642188) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577896691) (lf 8707908131370195288106) (lf 16577896691) (lf 16577896691)) (lf 3277173))) (node (node (node (lf 756683911430455428) (lf 1277980) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384938639) (lf 101161445556272) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159866687700) (lf 81367081975828) (lf 123159866687700) (lf 123159866687700)) (node (lf 1139548161054703804) (lf 945857082321141816) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14161207443) (lf 9298113868637915480104) (lf 14161207443) (lf 14161207443)) (node (lf 94902964506261946789871642) (lf 891787497707765768) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 133056612319460) (lf 1098969576328445988) (lf 133056612319460) (lf 133056612319460)) (lf 3293461)) (node (node (lf 85837127663781805736230924) (lf 131953610063926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468229558850871302) (lf 828737104401334280) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 13429788193594314408036) (lf 1062964968028782628) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342667)) (node (node (lf 22542605918217) (lf 12818571312) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092909203) (lf 1098971775351734284) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513980628) (lf 1044936275599491120) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 7084333429808762830864) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 108858027065356) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327403610133) (lf 945857082320945164) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852597305) (lf 108857020432432) (lf 7852597305) (lf 7852597305))) (node (node (lf 1140973579) (lf 138548935098396) (lf 1140973579) (lf 1140973579)) (node (lf 63225878437907) (lf 1062952873400983612) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725987057755) (lf 81369229557780) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 972880879511273532) (lf 1958079) (lf 1958079))) (node (node (lf 712727) (lf 116559910174766) (lf 712727) (lf 712727)) (node (lf 8389107741) (lf 74770012209160) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 127550328537124) (lf 7047274567) (lf 7047274567)) (lf 3211559)) (node (node (lf 1269903) (lf 8265096213702441074752) (lf 1269903) (lf 1269903)) (node (lf 14698504331) (lf 765693303332175884) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 1098969576328527910) (lf 16040911055) (lf 16040911055)) (lf 3244381))) (node (node (node (lf 13221666949) (lf 8855301925681393827856) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422538) (lf 81370236551188) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 972894631594852500) (lf 107758314094604) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980599019) (lf 972892974139195440) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187857) (lf 8264925063722461151272) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 972888576562495562) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 9002857866071852417044) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 8560235117180634153034) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330573028833030750228) (lf 116561118134336) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1564859) (lf 7969741112153366380552) (lf 1564859) (lf 1564859)) (node (lf 132506789404841) (lf 882808885621522468) (lf 132506789404841) (lf 132506789404841)) (lf 3359035)) (node (node (lf 10805813393) (lf 138552827412566) (lf 10805813393) (lf 10805813393)) (node (lf 113813078204559) (lf 101158828146700) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 1044928579018031146) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3178857))) (node (node (node (lf 11208417415) (lf 6420223628153316507676) (lf 11208417415) (lf 11208417415)) (node (lf 4093943821) (lf 122610042732580) (lf 4093943821) (lf 4093943821)) (node (lf 9076798002144061571222) (lf 1044950569250865164) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 846777891189915704) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1204243) (lf 8855301938875533361192) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 129749620613212) (lf 3825655849) (lf 3825655849)) (node (lf 876645) (lf 9002983966861419020308) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 9003056058540317540434) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 138552290541646) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151776) (lf 909801896485978120) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040960235) (lf 111056849027108) (lf 16040960235) (lf 16040960235)) (lf 3342661)) (node (node (lf 127005875314855) (lf 9298239990318203011150) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 1044926379994693644) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 97862709297200) (lf 16577880275) (lf 16577880275)) (lf 3424633))) (node (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 5369225264) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034163414) (lf 891794094777729044) (lf 15034163414) (lf 15034163414)) (node (lf 1007735) (lf 1062950674377605176) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 105564793733166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 972852292208394248) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258181) (lf 882798990016725028) (lf 7047258181) (lf 7047258181)) (lf 3490073)) (node (node (lf 846764701413228692) (lf 8855301948771138011194) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 118211393151111) (lf 8560136001704948105224) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091621) (lf 1062968266563715108) (lf 139104396091621) (lf 139104396091621)) (lf 3244369)) (node (node (lf 57727649128487) (lf 74773166424072) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089990970954113170) (lf 107756703318028) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1135041812513980628) (lf 891816085010481200) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 6420169578360718196752)))) (node (node (node (node (lf 872488965) (lf 102264245534736) (lf 872488965) (lf 872488965)) (node (lf 127555698237606) (lf 118753631862796) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135043605) (lf 1062950674377408524) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528069060857626680) (lf 1098987168514752560) (lf 13872528069060857626680) (lf 13872528069060857626680))) (node (node (lf 5301723143) (lf 8043735265026314502172) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 972885278027612228) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 1044916484390125588) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067553) (lf 9002983988851651575868) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 105565330604086) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472861) (lf 891787497707962376) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577798375) (lf 846774590507466788) (lf 16577798375) (lf 16577798375)) (lf 3424553)) (node (node (lf 1564815) (lf 119860592590926) (lf 1564815) (lf 1564815)) (node (lf 15839346884) (lf 846758097832804364) (lf 15839346884) (lf 15839346884)) (node (lf 1974385) (lf 8560118003799113007142) (lf 1974385) (lf 1974385)) (lf 3375457))) (node (node (node (lf 1543577607) (lf 119856431841296) (lf 1543577607) (lf 1543577607)) (node (lf 7315267627) (lf 105014769303588) (lf 7315267627) (lf 7315267627)) (node (lf 1098997070629994644) (lf 1098987168514752524) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16846315707) (lf 1098993765584617520) (lf 16846315707) (lf 16846315707))) (node (node (lf 44532435656717) (lf 1376296) (lf 44532435656717) (lf 44532435656717)) (node (lf 101717107859607) (lf 1098989367538212938) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 9002893894868871446548) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 9003056054142271029322) (lf 3219847) (lf 3219847))) (node (node (lf 6107144219) (lf 138551351017536) (lf 6107144219) (lf 6107144219)) (node (lf 35738222010417) (lf 765686706665242632) (lf 35738222010417) (lf 35738222010417)) (node (lf 1080992019110461608) (lf 945859281344233508) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3350935)) (node (node (lf 15100813457) (lf 131956428636256) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998050958) (lf 111055640756236) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 8707691958588081111082) (lf 140753663541480) (lf 140753663541480)) (lf 3260781))) (node (node (node (lf 1122313) (lf 8043537106642709839900) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 134148203995172) (lf 1433647) (lf 1433647)) (node (lf 5973401685) (lf 1098997064119549964) (lf 5973401685) (lf 5973401685)) (node (lf 139105067180221) (lf 7453376419664914595896) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 5570207763) (lf 117659019165736) (lf 5570207763) (lf 5570207763)) (node (lf 466985) (lf 1099008059235991647) (lf 466985) (lf 466985)) (node (lf 942187) (lf 91262686642212) (lf 942187) (lf 942187)) (lf 3375377)) (node (node (lf 33537050976269) (lf 131956025983066) (lf 33537050976269) (lf 33537050976269)) (node (lf 178127595151364) (lf 74772965097480) (lf 178127595151364) (lf 178127595151364)) (node (lf 16040943819) (lf 118753162035236) (lf 16040943819) (lf 16040943819)) (lf 3260743)) (node (node (lf 819750800968704134) (lf 8855446078252865290324) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12470512453668838203410) (lf 846770192460890124) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16309182643) (lf 846777889042399280) (lf 16309182643) (lf 16309182643)) (lf 3162491))) (node (node (node (lf 5033287691) (lf 7600896313666168111132) (lf 5033287691) (lf 5033287691)) (node (lf 7583703087) (lf 122610042732592) (lf 7583703087) (lf 7583703087)) (node (lf 51133398278171) (lf 972858889278357524) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457138689183988937637950) (lf 9002956965054864048184) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5704491029) (lf 117659421818926) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150620029098) (lf 1098953083653816328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693605) (lf 93464662720548) (lf 7315693605) (lf 7315693605)) (lf 3359007)) (node (node (lf 270363) (lf 123157785346106) (lf 270363) (lf 270363)) (node (lf 126458200121478) (lf 909801897694150664) (lf 126458200121478) (lf 126458200121478)) (node (lf 1135039063399416036) (lf 134148203970596) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3162451)) (node (node (lf 31339370061861) (lf 972852292678778888) (lf 31339370061861) (lf 31339370061861)) (node (lf 64327403610195) (lf 118753161773068) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986667575) (lf 972880879511109680) (lf 7986667575) (lf 7986667575)) (lf 7600761199080276983824))))) (node (node (node (node (node (lf 155655) (lf 7084306408210998558736) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 1098953083654496264) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 846774590507466764) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 107757508788272) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 8265006121918684200988) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 134148203995184) (lf 7583703081) (lf 7583703081)) (node (lf 138003407855771) (lf 765693303735009300) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 1044936275599786040) (lf 2105535) (lf 2105535))) (node (node (lf 954848892909928580) (lf 7084387489496965791790) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575931) (lf 7305577260705321746440) (lf 4362575931) (lf 4362575931)) (node (lf 16443580645) (lf 103358119936036) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 778255) (lf 119859653066816) (lf 778255) (lf 778255)) (node (lf 1486246156383641610) (lf 9002956938666584981512) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 110620845065368920025317422) (lf 846767993437683750) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 119856431841296) (lf 2483134469) (lf 2483134469)) (node (lf 3959808043) (lf 134148203995148) (lf 3959808043) (lf 3959808043)) (node (lf 117112149942421) (lf 103359462211596) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 1098989367538040880) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 9298140883638609985564) (lf 13892722831) (lf 13892722831)) (node (lf 133053122240658) (lf 909835982755938374) (lf 133053122240658) (lf 133053122240658)) (node (lf 12839492374438441861204) (lf 7453313349478921994260) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8657969249) (lf 9002956971651933814852) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214764553) (lf 131953610063926) (lf 2214764553) (lf 2214764553)) (node (lf 138551150198940) (lf 74772964999176) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781959) (lf 101160438923300) (lf 16577781959) (lf 16577781959)) (lf 3326257)) (node (node (lf 6509830173) (lf 119860995244116) (lf 6509830173) (lf 6509830173)) (node (lf 1933508) (lf 972858889278226444) (lf 1933508) (lf 1933508)) (node (lf 62129722499121) (lf 846770192460939306) (lf 62129722499121) (lf 62129722499121)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 7896134284241535614992) (lf 4765048839) (lf 4765048839)) (node (lf 7315218445) (lf 103360468844580) (lf 7315218445) (lf 7315218445)) (node (lf 135804250415315) (lf 118753162035212) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 127550328897584) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849072136) (lf 131952670539816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925158) (lf 1098993765584724050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095471648) (lf 1044916484390387732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 127550328897616) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 1835104) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268019740704) (lf 765686709618032648) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449976939) (lf 1062957271447273508) (lf 7449976939) (lf 7449976939)) (lf 3522881)) (node (node (lf 10847144907794660253702) (lf 8043744299713359953998) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62127843434513) (lf 127550328438796) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 8707836073776157229098) (lf 7852679219) (lf 7852679219)) (lf 3482023))) (node (node (node (lf 92918464454789) (lf 100066027552796) (lf 92918464454789) (lf 92918464454789)) (node (lf 96218744414351) (lf 1044928579018416170) (lf 96218744414351) (lf 96218744414351)) (node (lf 729173) (lf 1099008059235991564) (lf 729173) (lf 729173)) (node (lf 1153060609606975724) (lf 7969903268128231079992) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12013707411) (lf 8265069178910537269288) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897448) (lf 801715503818178568) (lf 105565532897448) (lf 105565532897448)) (node (lf 1925351) (lf 91265639432228) (lf 1925351) (lf 1925351)) (lf 3178773)) (node (node (lf 85837127663781805736280084) (lf 8043645207327418089526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125358554259588) (lf 6936804508817045258248) (lf 125358554259588) (lf 125358554259588)) (node (lf 1941613) (lf 972892974139195428) (lf 1941613) (lf 1941613)) (lf 3244363)) (node (node (lf 1384489) (lf 8855446081551400173658) (lf 1384489) (lf 1384489)) (node (lf 120410819158163) (lf 93464662720524) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936101522781798484) (lf 945857082320945200) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 8855193839290336739344) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 12818186252) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672078421) (lf 891813885987192844) (lf 64327672078421) (lf 64327672078421)) (node (lf 8658002025) (lf 1044942872669356080) (lf 8658002025) (lf 8658002025))) (node (node (lf 1140957195) (lf 119857237147676) (lf 1140957195) (lf 1140957195)) (node (lf 62126769446929) (lf 909828284765167672) (lf 62126769446929) (lf 62126769446929)) (node (lf 1126021967331803290) (lf 882786895388868628) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023663) (lf 9002893916859104002108) (lf 2023663) (lf 2023663))) (node (node (lf 116558702747780) (lf 8265006131814288850990) (lf 116558702747780) (lf 116558702747780)) (node (lf 4362575901) (lf 666607517815701512) (lf 4362575901) (lf 4362575901)) (node (lf 16443547845) (lf 115454224236580) (lf 16443547845) (lf 16443547845)) (lf 3309861)) (node (node (lf 1319055) (lf 7896134310629814681664) (lf 1319055) (lf 1319055)) (node (lf 15772278987) (lf 8707908112678497615880) (lf 15772278987) (lf 15772278987)) (node (lf 16175194287) (lf 91265639514150) (lf 16175194287) (lf 16175194287)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 100065222246416) (lf 4630814725) (lf 4630814725)) (node (lf 128655344124075) (lf 909808494965243924) (lf 128655344124075) (lf 128655344124075)) (node (lf 134704738771093) (lf 1044938474622779404) (lf 134704738771093) (lf 134704738771093)) (node (lf 8255135803) (lf 127550328799280) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706439) (lf 7084333443002902364200) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 1062958370959122502) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826911) (lf 7231970434992514236436) (lf 1826911) (lf 1826911)) (node (lf 17249050849) (lf 7969903275824812474438) (lf 17249050849) (lf 17249050849))) (node (node (lf 5973155861) (lf 123157785346106) (lf 5973155861) (lf 5973155861)) (node (lf 516151) (lf 747672308155727880) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 1044936275599491108) (lf 1908841) (lf 1908841)) (lf 3359031)) (node (node (lf 4362346513) (lf 119861129461846) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929465358) (lf 91262015537164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991998988336) (lf 945849385739485226) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3260771))) (node (node (node (lf 13355786375) (lf 8265105194513416765456) (lf 13355786375) (lf 13355786375)) (node (lf 4094042125) (lf 115455096930340) (lf 4094042125) (lf 4094042125)) (node (lf 135804116164807) (lf 134148203872268) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 1099005860212703280) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10738606222) (lf 7600923341861002149928) (lf 10738606222) (lf 10738606222)) (node (lf 1515577) (lf 1062968266563772504) (lf 1515577) (lf 1515577)) (node (lf 140752589668512) (lf 8560235087493820203028) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293449) (lf 9002984000946279481426) (lf 3293449) (lf 3293449))) (node (node (lf 12550627467) (lf 119860592590926) (lf 12550627467) (lf 12550627467)) (node (lf 869299194305118368) (lf 846751500763267080) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8255266891) (lf 1098987168514752548) (lf 8255266891) (lf 8255266891)) (lf 3227973)) (node (node (lf 96218610196615) (lf 8265123242996786741326) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513271052884099088) (lf 828753594659684364) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846332147) (lf 828760191729549360) (lf 16846332147) (lf 16846332147)) (lf 3309941))) (node (node (node (lf 92368171745412) (lf 113260167282716) (lf 92368171745412) (lf 92368171745412)) (node (lf 855780147877691534) (lf 107758515421232) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159866687700) (lf 801722100888141844) (lf 123159866687700) (lf 123159866687700)) (node (lf 1153060609204256956) (lf 972878680488017976) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 12013756563) (lf 8855446054063609479208) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 909801896485683208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 93461709930532) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 103914386186389) (lf 105565599039546) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468229559387742214) (lf 8560117987306438590472) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 139104396091627) (lf 1098993765584617508) (lf 139104396091627) (lf 139104396091627)) (lf 3457359)) (node (node (lf 57727112241189) (lf 74773166129160) (lf 57727112241189) (lf 57727112241189)) (node (lf 981902380739747986) (lf 97859890708492) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 138554908754148) (lf 1062950674377408560) (lf 138554908754148) (lf 138554908754148)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 95667175669776) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 111057050353676) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327672045637) (lf 972878680487821324) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852466233) (lf 972886377069330480) (lf 7852466233) (lf 7852466233))) (node (node (lf 3154255887) (lf 8043708243428550230044) (lf 3154255887) (lf 3154255887)) (node (lf 1378164161762451474) (lf 891820484734795844) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 53332555816989) (lf 945837291111579668) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 103360267681852) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838921751) (lf 123156980039726) (lf 5838921751) (lf 5838921751)) (node (lf 106115557187741) (lf 801715503818375176) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274535) (lf 129749620228132) (lf 7047274535) (lf 7047274535)) (lf 3260711)) (node (node (lf 1564827) (lf 8043744292016778559552) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 81367081844748) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 7453313359374526644262) (lf 16040911023) (lf 16040911023)) (lf 3277149))) (node (node (node (lf 107762072748165) (lf 113259361976336) (lf 107762072748165) (lf 107762072748165)) (node (lf 3288686629) (lf 1044916484390510612) (lf 3288686629) (lf 3288686629)) (node (lf 1098997070630109332) (lf 1062957271447273484) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980599003) (lf 115454895603760) (lf 16980599003) (lf 16980599003))) (node (node (lf 44531361898509) (lf 8855220874082240544808) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957927) (lf 111057050501194) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 7748515297854340235284) (lf 778319) (lf 778319)) (node (lf 17248821441) (lf 9002956974950468698186) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330573028833030750216) (lf 119859653066816) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1564855) (lf 747672311108517896) (lf 1564855) (lf 1564855)) (node (lf 132506789388457) (lf 891816085010481188) (lf 132506789388457) (lf 132506789388457)) (lf 3391803)) (node (node (lf 12953329821) (lf 123159932829786) (lf 12953329821) (lf 12953329821)) (node (lf 131405532684431) (lf 103358119837708) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731837160) (lf 1062942977795948586) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3211625))) (node (node (node (lf 13355901063) (lf 92369446043676) (lf 13355901063) (lf 13355901063)) (node (lf 7315365925) (lf 6376095780) (lf 7315365925) (lf 7315365925)) (node (lf 9076798002144061472918) (lf 1098993765584617484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792886373586534460) (lf 8560136028093227171896) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1543675923) (lf 9298023796645367906344) (lf 1543675923) (lf 1543675923)) (node (lf 466999) (lf 134148203995228) (lf 466999) (lf 466999)) (node (lf 942181) (lf 1044916484390486036) (lf 942181) (lf 942181)) (node (lf 3260685) (lf 1098997064119582808) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 131955623329876) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119008) (lf 74772159791112) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 1044946171204288548) (lf 16846266603) (lf 16846266603)) (lf 3162439)) (node (node (lf 127004935774343) (lf 8043744303011894837332) (lf 127004935774343) (lf 127004935774343)) (node (lf 12470512453668972429395) (lf 1062940778772611084) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577880243) (lf 1044932977064558640) (lf 16577880243) (lf 16577880243)) (lf 3449251))) (node (node (node (lf 2885787659) (lf 131951865233436) (lf 2885787659) (lf 2885787659)) (node (lf 3288719401) (lf 6375997488) (lf 3288719401) (lf 3288719401)) (node (lf 15034163412) (lf 909808493555646484) (lf 15034163412) (lf 15034163412)) (node (lf 1007711) (lf 1098979471933440056) (lf 1007711) (lf 1007711))) (node (node (lf 1220629) (lf 1425454) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 74772964802568) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258149) (lf 891806189405683748) (lf 7047258149) (lf 7047258149)) (lf 3391773)) (node (node (lf 103364831715482) (lf 9298023806540972556346) (lf 103364831715482) (lf 103364831715482)) (node (lf 126458200178887) (lf 891787499184635912) (lf 126458200178887) (lf 126458200178887)) (node (lf 16175177957) (lf 1098997064119549988) (lf 16175177957) (lf 16175177957)) (lf 3260753)) (node (node (lf 31338833174537) (lf 882780300131205128) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 111055640854540) (lf 1744981) (lf 1744981)) (node (lf 138554908639444) (lf 909830483788398640) (lf 138554908639444) (lf 138554908639444)) (lf 85771570872336)))) (node (node (node (node (lf 1409359877) (lf 105562780467216) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580040) (lf 122610042732556) (lf 127554691580040) (lf 127554691580040)) (node (lf 119311307530437) (lf 1098979471933243404) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872528069060052320312) (lf 111056043720752) (lf 13872528069060052320312) (lf 13872528069060052320312))) (node (node (lf 5301985295) (lf 8265096193911231774748) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 107758515617860) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057749) (lf 1062930883168043028) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067521) (lf 9003056046445689634876) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 1490998) (lf 14429642887) (lf 14429642887)) (node (lf 105565801365660) (lf 909801896485879816) (lf 105565801365660) (lf 105565801365660)) (node (lf 15638257863) (lf 972875381952888868) (lf 15638257863) (lf 15638257863)) (lf 3359023)) (node (node (lf 8191210140627507527822) (lf 123159127523406) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1654980) (lf 891794094777597964) (lf 1654980) (lf 1654980)) (node (lf 62129856946281) (lf 8560262118987189125158) (lf 62129856946281) (lf 62129856946281)) (lf 3408225))) (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (node (lf 4093992997) (lf 12818186276) (lf 4093992997) (lf 4093992997)) (node (lf 1761367) (lf 945866977925742604) (lf 1761367) (lf 1761367)) (node (lf 16846250203) (lf 118753430536240) (lf 16846250203) (lf 16846250203))) (node (node (lf 44533509398541) (lf 116559507521576) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669479) (lf 972892974609006674) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 8560181044298291658772) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 115454895603792) (lf 3227907) (lf 3227907))) (node (node (lf 3959644179) (lf 1687630) (lf 3959644179) (lf 3959644179)) (node (lf 96716463925156082222497824) (lf 6567806576947399835656) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108541542568) (lf 972880879511109668) (lf 128108541542568) (lf 128108541542568)) (lf 3375425)) (node (node (lf 15101075617) (lf 138553498501216) (lf 15101075617) (lf 15101075617)) (node (lf 1071978770998018190) (lf 5369004044) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663525096) (lf 846770193803214890) (lf 140753663525096) (lf 140753663525096)) (lf 3211631))) (node (node (node (lf 22541129293831) (lf 9297915703657241051164) (lf 22541129293831) (lf 22541129293831)) (node (lf 26941189349415) (lf 860288695038050342) (lf 26941189349415) (lf 26941189349415)) (node (lf 6510288983) (lf 127550328897548) (lf 6510288983) (lf 6510288983)) (node (lf 141304224719085) (lf 891813886658396216) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3422773267) (lf 119858042454056) (lf 3422773267) (lf 3422773267)) (node (lf 106115288719529) (lf 666607512983797768) (lf 106115288719529) (lf 106115288719529)) (node (lf 1594336947366314084) (lf 828753594659684388) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3408145)) (node (node (lf 51129237020685) (lf 138553095848026) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221260487139332) (lf 1044909887320358920) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040943787) (lf 6174670884) (lf 16040943787) (lf 16040943787)) (lf 3293511)) (node (node (lf 1035927981531660455) (lf 9298167936022699835476) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 120410953392339) (lf 882798990016725004) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 882806686598234160) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3187075))) (node (node (node (lf 5033385995) (lf 8264979100320919928860) (lf 5033385995) (lf 5033385995)) (node (lf 35737416622097) (lf 6376095792) (lf 35737416622097) (lf 35737416622097)) (node (lf 67626072694859) (lf 81370034765844) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105595) (lf 972878680756518968) (lf 2105595) (lf 2105595))) (node (node (lf 10182981046450943836164) (lf 123156980039726) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 666607514057605128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 1044928579017981988) (lf 7852564549) (lf 7852564549)) (lf 3440927)) (node (node (lf 778273) (lf 8043744288718243676218) (lf 778273) (lf 778273)) (node (lf 1035945575865442438) (lf 972852292208951304) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1957999) (lf 1062977062656868388) (lf 1957999) (lf 1957999)) (lf 3195219)) (node (node (lf 26940786647049) (lf 74772965220360) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972369429) (lf 6174408716) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 103360267518000) (lf 16577880279) (lf 16577880279)) (lf 8264843985735028801552))))))
set_option maxRecDepth 524288 in
private def p27161 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6cc6654fb5866a3ed2087c4bb021d0d5e0df83569f230cd47c84f598a563d627f0c1bb1ed53d762ee8f5c9e870cb47a14f4789763d1a78ac3391e293f7e2848f0884e30ce413843c1897e0f02244c4bb09110eee25f83ba877312fc1dc43bf897e0efa163c337058d0b2e19b82ca859b0cdc1664303866a0c0a17ec33505f9116625e845888af12f422b4455897a1152162c33705890b2619b82c89def0cd477b4451897a1142229c4bd08a50d46199835086a70ccc1a9434f86660d3a7eec58d1df1124625d8490891b12ec246448b8976122a247c4bb091d133625c84cc899712e426544cf8972133a18ec1b706393c9625e8f249e630cdc7984fdb8a0e17ba7ecc58f0b793d8606d82971ec203fa7ebc0d100a207827eac1351fa71e84379c7d70de53f46074810c9f9f00b41af4fcd81fe2e341af4fcb89d217ba38ec7d70e391cc63eb87309f93163c2db4fc78dda1f3a7e2c56f0aea13b2136c69704da067a7e1c0ad01520062665c4b10d56131265ccc9b1bfe05745ff48cb850a0a1c41a42d985b20ff420a8411196d0b6616c840b080e32e216ccccb083a3a8a16ac2d505b20b444654fc18c6e19a216ac96505aa23327dfc339014a3c527dec1a5061204ec0b34fbb88163a927dcc5050a7d3ede351846309423eac0d387a902ce1bee3a486fa9f3f06cc7cf4fb58c720bf2264c4b109913ece01983669f63148429f4faf8b1616242764fad8f421f563eb87d49f5712c40d384a109892c165828fab02c2058c56f4fab961e057457b4fa98a4214ea582cb0515d6057c5b94fa7806201a21ffccbd1d560ffc7534fa599b23ab42048ed29f471a0434486669f43177407983f09f3f12c435584c51e8a0d127cec56509d90bfe19a82fe9f3703a41f94f999f2a3e5e02681e29f2b14a4292869684b7094412d8bb29f2703a41f84f918c720bfa367c7b90f361b3a7c7c03100dd3e36165811d00dd3e2e28f837a8ec730f462283ab189d1c7e3b1871e9f1306d418d8f8486030cd41804f87866a18e41804f85828e05da7c1c565011608ca13ac33904e93e061388f7f8b2e164c2764f7d9efa04c40968b9a9efb305c0958ba686af1adc1ab4f7b89ea0d7a7bccf79169a02ec5f84f79817e0304574491d85ae0b6c48e4f77866a173c2e982fc89f717c42e8843486c313ec1b047538f361d4a376c79b0dd93dd60af8f739e563cd45c6c7550ddf1cf43774b87971a106c2028b86971b2e142058b8c9df714ac77d4f7188c613127b7c6b7099d3db6358866a85031adc0df8354812f160c1988281012e098a7b5c0a5019d0c7618e8f698d620d527b3c69f06853d960dd83549ec713ec1ae4f6181a61b9a394c1bd1e9d134635b84d081a71f7c39440cd81a6063c06644d1897206fc2684f5f814e032a7aec0f307e90ace19782b28d9b1b343a64f5b80460d727acc2b71df50a7e00c8f01053e0b227abc7ed0e3d3d563cf86f78fce1bda7a9c46915f53d4631a863309d93d3e05280d09e9b34346c581ed16ad3d2e19983569e93141c29d43bd897e02c41de4f478c760f942464f458e8a1e963d387a49e8718bc0a082ee9e830cd432085890d2d3cfe25d83350c861a5a79dc5dd01e60a9a79bc0a5037603220bdc5cd0be505e60bc818b02f53cd620e80db01fd3cce27b81c09e5f1464023836e9d0b018c38486cd8fc21b32741c58f0b751b163628e811a56141479a4e7f8d5a199a72dc6bb0e951b167978e8309de3cdc742850d1cb639fc3a986c50e1e34ac79d8f329e5f3cbc6954f3d816a01aa799cf3303813cee2868d2b005e396a79cc2f9033d3cde695850b1e6b3cbc7414f33840237a2361c6c30f9a179a798c60702420b22797c259182d3cb6009800f00d539fe1ac84171cfd3cae27f802d083a0d82794c5b30b621a5a793c40b01ba03fa792c60702421152791c1a70312131437e87ed0f393c8607f870d0dd71f043754f1f826e187c78ec6f50f4e1f6278dc42f02113c662c685ba9e2f063c0c682750d1e0b2a78ac58f04e92bee19781130bf60ad430f87d38e5e1fb43e9410f8c6e1232084c10f00220422039c073049a092c57d407395c2094c595407180e600340384f1389721342786c521042a16fe15e805503c516e62dc86830b7d1c4e07280e3033d19be7868712877b16641de4273867209ca336c66d0cfe19ba38dc4bf07791b26364871a8ebf1e6c3af47638fda1f0a3abc7df0ec51aee35d87569e230004787c517038d3c363ef87b48f071b0c3c147b78a2a0db235ec6bd0f6d1d6635e87589e171d9c3e887808f771d8c3ef87ba8e2b1f8438a426f867209ba3b5c6c50ed53c2621683669e0f1f7c3894f058f461b8e3e386e29e07046c08f80189e03047408c801886ab0ccc1aa4eff8c6e05242464efd8b7614142de4efb80b2078a77cc4bb071a0ef277bc317036e0d523f1c7350fda1f8a1a2c32b06893bd607382a69de7019403380188bef024406145f18bee13942f84db797d62f6412c8db697d70934125823717d53bc65d98d17048e33ba777cd751a22094c5e14eed9b0234641298bca9dd7039c774c5d3054d3b9e0c7819502ed3b9615b82e29dc713a414e81e49dc31a1c33f814705fd3b7e0288055033d1a16342867f02a6123276ecedd1dbe00740108b909dbf3b7457f802715bd3b7600f802500562b8276dc1b30685) (q (ReplayFast.packedGroup 6 0x2840518018a1bf1abc26750dd8c0a0b3281ac315044e40d286dc1150bf2110a5c7ce4d171e07fc6bf50d98406345286bc50306bd435686a90d71a5e07fc6f650d7841a081c68250d5969a2dbc1008b1893bf127424d89de9eab069c09e84971eaa1312861c2d721850ad616b81130bf60ad2869d0d304b2094c68a50d3980209345e350d1a1a22fc41268bb4a1a309641298d04a19f30741258d30a19b35fc726824b18c5432e23089b0974f05840b18ba69ddf3bbc8658259049a2ff2865ce430496316a864c12108b13f4e0d68fd2a18f06b409b50c58bf21872861c113217503b607880ed033d4306019806e9af7094c6bd50bf82ee3e140a28232a17b003c009806ea1771a8c0d684691fa542e619a8147033d42de0a38300a16b19fc31e86411dfa13b2811d02302860062832c2310b224192859c59901620efa858c241147d42be0a28fff81563ffa6d3cd0717e609046d35083822e420a856c391073d42ae0b887129feb089c183862f02823fd417887370e8142a62ad8230a14f08c404180cea0970c6c82550a583663fd2851c1471f2142862e985f2a13f06e47c247c3a0fe054c3f483008a871ebc3e145418a8213842a146858cfe1a12380c701018942761ef8454a12b42540a682a2a137142c2f750858b32421284acf3b212a0a9284cc5630465425e3138654a12b176c2465093806201aa848c26f04523c02847c29b1f85421e3b787a28287050c8434653893e06b4329508d8242115a329c465098a3dc4329403786ca00da845c3f5087542267e18274a10f04040b95085816209d2841c5fd056542061de8f831f1941fe1ca8151091d41f6018806b20f700540825079871a19fc3419077891e41d60ca871aa0e70b7c7a586810d0641ba37dc6fb02d11c8639b8720a0e306542475033839a09c4137868f206541be0e682752067066c165468582a640cc34242ef8a5601641be413f827e0bba7c6c0b11f1941b636d8754a0d71af43a65043866a410a834c0311ea60062746ce9d1966107474650679ee21312832c5650e35400631b9000a0c710c41b3506181ce042a82fc4e309d617ca3f4c231045a15943f4505d8c6a08ca82dc6b7037e133a82cc34502d2415e37c8744a0ab38c412b8d0ca0a71abc80450518b1a40a27b2c6b51ec9413e0a181451de541360a1814500313da60dd8f688e031b8c38047c38f8616ba825c1471f0d412634086890cd5411e35786390cd541162ff8696a08718f417f85d78bae1a5a820c1b7207f1ad41aa503d8e8a1e963d284c8a077013c03550398c820c0281bc3130d3e0d1281ac13b0c520bc2819cf3b05fd40c635984cea05f156c117502d8a1e0d9a5f1c24b17c540ae3599008a0531ad42de5027868a1954812c7bf0e813f967f285ae9fa713247e98136a047040c0b950218d5e3fa280fc26f04ea164c119501d8a06406e017835903821c443aa4f059e0a132280cc3431fce04da80bcf01059540560e6891ca0271acc7f45011977e2f8c11b8bf89ff30d147fc80c48fd3054c24746fb8df61fa27afc1bd1ebd403e5f282591b8d403602681e0a01714840f050098372133a803c149091d40161ef8488a00706540654483827a12743138482a0030e342474fff872202327fec1530c86123a7fdc6a906893fe637287449fef02941394ff58d560d127f9c15f19393d567aa81689fe302947f14fef8a0e14fa7f6c13b02d13fae31b848e8f971d1c3e54fe9837a133a7f2cfe509913f9e37a87449fcb1e943e44fe38b1e09ca7c6c59904e53e06284851f0a7d3dee3c187509eeb131432a8f718f7e1e7a7b7c1fb1a290d5e19983569ecf1ebc3ce4f538092012c0cf4f358a0a14ea791c1890f613c5e2c683be9db7004c03444df8f66137a57dc58d0b69232e68484ff1a311fc625184c48fdf163c13847ed81e61774154426d867209b214fc337053d1fae2588f228fcf0cdc7c647e586723e021ffc2d907fd1f863518f708fbf0b5c57d47dd85ae3d4a2fbc1a30bed1f5e14188ca8fa3008c7bd425b84ae096a3e6c4b91edd1f1e1958f668f8b00b47ba47a78d6a16ea3cdc1911e2d1e3e0168f34868f0cac1a342638662098a263c4b1098d0ad619782b485630cbc1584265866209923a4c32b1db50d0e195834286830cac1a0433f86560cfa241c4b309050ebe25b83ae8dff1d2437f47478e921d1a0c4c7a703111be63d386f88e7b1e9c3c746e58f4e1b9237ac7a70de9002e39e800a8e4f1cf439347118e7a1c4236dc73d0db51b4639e86d08e5b1cf439647998f361e623bcc79b0ef11b663cd86d88f831f1c3e2476f8f8e1dba3c3c7d70f0d1efe3f387e48f1b1f9c3c647378fce1cda3d7c7ed0f5d1b1e3f686c68e6b1fb439a472f8fda1cba3d9c7c10f991e5e3e087968f2b1f443ca47758fa21dd23b3c7d10ecd1b563e886d48b0f1f842c347738fc21dca318c7df0c611eae3ef87aa8d731f7c35c477d8fbe1df233ec7ef0cf91ec63f8867c8f5f1fac33e46318fba18c22c3c7bf0b0d137e3d784de8f5b1eb426f47ab8f56137a382c7b309bd1c0e3d884de83131c0c0c447018e02062237fc70503111bf637f81888d8f1bf40c4400b8d8e002a360c6c100151afe35f800a8d731ae400542ed865a0bb2177c32d05dd0bc619682f0890312cc2404443896a110a1d8c4b70761131625884c49997) (ReplayFast.packedGroup 6 0x2352366c0630d9a3d6a3d1c0a504dd16ae3d187c10b5548460fa8f10a41f09a42cd46c180f21b028a2d14501fd469e01f8f05234e018a906c04f06f53c4628b85330f6a1ee478387531e220d72905c5c701b60a62904c59923b54816014906ba0d60d726a2d1f1228e3c12128cd4504a2093c5e44d45976e094c6a248d789c61384902485991ae0c5442c5207836a03228d5c0db2369458e15b91ab22c5481613481e1002608c2901c08704614806134822ea3ff1a2c341866aa1e70a3440350b58d1642d2869c02906b9118e34d8462a19b434c86646538d3a194a3e1c6430f853e668798f98a3bf146c8ef51c7834e471a8fec02b0381452620291489f9f13d47e751fb80520d7a89fc4f1227d4496198912493bf125c4ef47dd8d461f728d1c5032345475e35a8f4aa20b04748eb50c98c0e432281bc42322093c5e0d290368f9b06ec3e647498d561d2277fc0a71e2d12ee25d8efea3f3062c0ca80ce9b7f092411b8dbea3ef02fc0608ae0a3eb0c848f9c329028e0c0a8f8c4f51eb54636205918ca3df43540fe820b1651423627f835ea10f00c408547e18c0e4232263c51b0a3a1a5a231c4630fc10ace2fd82b28763131c84383b09d6726dc41e83c513393ac60a4848c9d5f3acc758847b1d5d47b60dc84cca3d73d4c8f4c03300d5479e02b8378a3cb064c0c68172a3c70fac24643ed802a046c1f651e18aba0e628efc5550a0a13b28eec21900e1476e291837aa3b3014c0cf51d783a60b2a86cc209041e43628e9d1d323ab475405d80c117f9475657a80bf16b5474e7158b7f96fe02e462351d1821605ca051c1b50146067a8e7c0db113d47362eb82a8897f12fc053819ea39706ac09a51c98a563d42864d0c90242108422b51c7892e13128dbc45f236d47163ca8780a38721ac07e89348b23164427651c1871a46fe83c84cf0316063c24791bd8d161c6a8ddc6830d16199a8dcc1bd019d46de35190c4a31b00ac8c651b58b8e0a5a4ebc3f913ad452606e9148a04f11048804a1f8ba20fd225cd0270972287a53ec04d00d5287e50f8a7c94ab1f5430e4a1f94aa092c50f4f218ba617ba44fc02b1e42070244ec89d113d46ce17982c8a3631a8c7aa484d938a27741e2884ca2df11ec8b79140a35f0adc17251ad863619a277ac2b71de946ae00a82a6a35300b41af874b01a6036c15a8296a1f743ec0e05127840e449a8d3cf070d9521e60178878a34b0134860513b89ee080489d51a3805e0d72086c017021946862bc8328a33f0eac8c74f058a2e00fc0fd81c68fa3156c119476b880e1f42063c3c5013206c478280c68e0745043b587028d83465407086c0a33b00c41099178a33700d48ccc50d06cd465e2ad857c8dab1b54049519588f645428c9c5d32323039c154518f808e14641b6518d8b8a3f1c79346c18f061b02021c0430d71462e2728366a31312f425f88a0a30f1b0c3a8518589d20a9a8c1c41f1f6546060458565073102762e982a88137026c04e86b8a04b4094328517f85e60c7a8bec2cd05c545ee01a842d02153f1e7e385e6a2f3013403744b9897212f48bbc469219545d638881c0a04f12e425e84749143013c1bc46578d3a195a44ec8a1092a22727d6c69f0c4e409a3f0c4b1093e17943f08fad0c3941ae8358532a007062c8015173856e3b8c1535171808e071a8b7c4dd07b91b5e07f86eb0dad45b61798f82a2d7024c1c283c5095145a61d483cea2cf0bcc15451658a2a01041b65163856e078a8b0c2b7054d457e1ed915d887e11ca8adc607219145667bd835ea2af1c5438450d7805e435a8aac343229a18728a9c5d10be541660d29058a2a303842e583dca29f1a9430e8347229b1d1c3ed470585321cb4382514b89d617b28a4c47b07b9451e3648754a28b1ae4373514383da07028a0c07908f60e2289fc5150b4614ca89ec515227716a42994a5f94be290a7fac2791fe944e603c8386a243145429947b787561eda52fca5f224244e45318241141d44e652f9121049608dc50551378ba20fc289ac50708560d9a899c2d712c944c6011835f0d9a018a890c335066e0ce41179121045944be39886fc8edf1dbc3c44f1d9e3a04d2521c33706662474521512d89d617ba521c2e3148544ae0068015021544a63a98f5aa24f008479947a58aa60e1a399c7a50e65213e2308469109d449625b809f0311448e295805903c94486273801303c90da628a8368a23f111488ec04f06f9446e0408553071144662e885ec8fbf1a6c3ef511781e617741554fdf806a3f7a88ac335067240ba13fc93b04fe2402889c5d30549444600b810a8e171b543855063806a418a887c50906cd443633285f090f321e40e0510b8ba2442628385f290f31c3c3a9835c90d321ac434830b10f1441e28a804106dd44162228f92a207111428f837ca203172c07083daa1ff03a408550fd8a1e10ac7d950638a1e418a52fc33706660b8c48e8a5ea1f71ecc38650f9806a0d9a87bc50f1f6543d62848fb2a1e70cdc19c804d03b9436e23090da865b0cb431487aea1e324cc185892ca1df1cbc39f4ff98d5206bc1478ff88bb7176c877899f078e20fa877c3c9078620da2edc84113420f144de43ed89d20dec1f684588baf176c2eb50ed8c521952875c5e90bd63dfa874c68108ad439e0de86b31e2543960c7871aa1c7054c321848ca1c3))) (q (q (ReplayFast.packedGroup 6 0x48345eb8f0f18c51b3e2cc80b503ce13bc60e821f0386073c1348b3b23b637340108dc500821b3c8904b41a472424449d45ab8d0648e47b380d10b4a092c11b824d11ae16ac61b8b41043930de27085990d063d9c665920d04ba079c2778509042e2f5c61b91569997086c5a0c269039a499c6de45ab8d06332c91c40d1968248e446b80d10b5649a42d245ab8376086481e40d18b562d04145827d0b4a092c126824911ae48e4934821901a2307610a868f22fe30c22d5c5a524d22d042d2824d2472235c29782190b5606ec81e45ab835a15fc92d84690b552d0634192391ece0a2c13e85a5049608dc12688d7183a2d0410e927904d207348998dbc96831a0c7b3846916813076145827d0b4a092c11b824d2472235c93b8c1d043a49d493cc68319973d9c49d4c1d8d063d9c5a0c5091682085c665891d183949b62fd82d70c3d423e05391b89997019c3418f670d1e0b2c0c9908f1996243a5a0c6831ece02d40f384ef0436070c0688599039e09a459d91db1682371493681c081a3034448752778d063d9c126857f035a496c2d5852f043a24ec93ac26917d5496e14583c324b616644c045ab8d4e16ac2644ccb837a332a939c21322b6048416680f30fda08a4779527188ee0f7c23a526f887e11d2936c0411d0930de0178027186d48e691f92390b4a235c91f84e309c2166c1268beb049609a49365157987645c48ab81c0a4db49b462685db24de01cc10c8357248549be0608840a4db2f5c27184e10b3609740f384ef219a087c9068f0f98763c3c78387b5224149ae09082caa4d3092c1268c630b52313292fc02f038129f60198a7c969300540354b3b969209a459d524b86a23d2c0db8326a4231a2c341831b0cd52d06010802f168145c628c917091af235c9289091837648423c6c0ef21211bee3c6874082fb04f437d909682db1a0c7f4416b82d605f40b648d78b4a48b40f4824d17d6092c46b8bd6a46b0f7c87141678302059a916d24b118d4826126824b186146ce39882b290330dec056826e901f495402c92088b4b1a0c34782510b4a203c40c8f4b1ece063411e8d3123660b2c6a651b389c61384347804d04d248048d981e49a9b47dc1469234903348b440785a52486019492f82171032497c2838eed0a1234c411e81e709c6138466581bd24d649a412e859906f635340e3c519008e487c0e3526b887e11d430b8eeea4bf08f492f821c9997138c2708f6b199549a6118914781160e82847c4e50d1e1e6c165908f228e0b1a933c98b05a225b2916c80f0b4a1a0c9169250a4cb082c0f88ce8a4c71a9480c480f8b4a094427184e10d061a3c9318f4b031a203c10d823d04d2480411882f300260b240f251f785ae206a407d2630d063d9c1ab87d70b3201cc698820924ca47dc407526584120a34406880b0786358a931d251043608f492fc269127534c68688d30a46b0b5c4935221901e202c6a3c3c3101909fe13f828b051a09f440a4bc997922dbc0fa8b30979308340f98d9c922308240f88b10847b08f45e445a5922248841288d4724be1692908c4e309c23f84665cccb019d40660d590188b4b24449088213103243346a3806503ce13bc2d28517131624ec29982790b321ed48ed8f071a9a3c3e0238f0ea3d7133c23a4d479222484412885a5042613bc91a8349219a20d434a869304ba407c8f58d46a46b169491a5261828a053c19350f3809611626a6cbbb04a6353240ccceb04a62eba3ebc819051a09f414388028f831f043eb828b21e54846128921124a2497e27184e11fc2166c1a4925d814e033a908c0711221351e6a38253177248445d74d479a8e4844675493b9276496e145827d121122de45b828b04fa0a1c4575259a4ae238c13b8918a4af09f414388b0a4a3493c9285247850e2332488c0cd248d23560a98302916f244446a8279116d495602c81e0a4a72c440fa8b28a4a3238c141898aa49f0a1c14588cca49b2c940f98ce49a0311a44de4bc99a0208ec5e4524b851a2022924c5171e0a19bc2995247a48648fc6b19247106908f6129823d1761491e2cc9245a0b6176a6b1cd6304a62efa394c6a503561ca2921d23f246949061a1914d0c3d48fe1468820a47b00fc366523b8bf6118a80fc195203e09ba40cd23b101e09dc40c523b84f60a1445b52398b3220d641a8840a46f0b34172509185ea0aa2847d08f03364242847c6950d261a3c0cf908f059924ee49d8279120120d613d890084ff09fc41a8279103148d64208289131524461418277122148ce420828511c51f063e087d7101d469e00f91a6a4631b2c031522f90da251423491b0a45b3d9c038522b8fc20b92914d0bd0461489e2fd81131e454896786819ea447013402582cca3ef47dc5df80b91641451e08c82a89f9f451c7e752218432150290fc7190ebe3cba2d2d21f0b4e169290fcd7f0b52358a355c1b30d5548760e682e28b4b16946b050ef88c23cba394c2b521de0d0a068c1bd09c6138439480d0a43706f4789501f85f2021c80f521985f208ca90bcfd5099140f690b819b019103460688ccb814e166a3a4cccb1e8a1d22355c6ab207a1d22367c6cf00c53d9e0dd8f4a8c5f18bc7b3517f8f46029406482e3031a06d48bf82cca42f138c27086952006032425f80a50b3548562fd861e8d9b008c3665213809e3e2a3e0c289050a) (ReplayFast.packedGroup 6 0x71c0aa8305059e02d491f881501a20c9c17281e705221c94069891705d606843518469120623c42518faf0226131493d85c10f4203e414c91b2838f1a0c0dd83551ece0b3c93b88ff12060684234816511f61a8c2c5815501a21a3c25188ad098a071c7d787a10de61f5494a88fd0bf204547ea4117a47e205408b82cf05ae1a0c1a88f4b036e0634068883511e21a3c16481c7a5360c9a08bd23f102a1fd408b883511fe240c40984690d4612c42c686830afe218477b88f10bf623e447984c9065a1e7208bc7f501a220d448b8fed03ce204c48184690d4616340d0857f094623c447c84c51f5e0f1404c87a1022e1b3c0e383b08feb1a0c42a88650d061fd40db8f4b218b0b7c7f647f581a21a0c34787f51f5e0b7c7a58351031a4314193485582aa1a0c3478fed05be3d2c1a8818d064e0b241798b3a8feb1fd4142885490cb21943eb81b705be3d2a0b2c6a302c9493e2af822ea47f205413e88f6a467118c481446580ba03320b2c469035a128491980fd1f561194127879f03021bdc0b248158d0620547f4923e902b493c40a858f13793c7678e861ea49f0a2c94f88150d0648fc7f48988a177179449a4bad849a092c5d6498587ca438a4b2c3e5212a177a40ac8150b1e252240ac0d1253e493c145858f24f2205416782d71896259240ad29f24b60a2c143923f016a09744c2881512c92616068929f24b6493c145858f24f2164c2cb85990d1e49a493a805d217604544c2529f9fc248fe2c790cfa47e2522680d0d1219d20560d688150f421f5423486a71a0148ce23281811f6f03f47db522da45a0a1c9194b33966607fc67147d38fa64852264c1b1078a1322861c1ff16691f1e27484eb0b3504e630e84f302711cbe9418fae82cf03f40d58313094a1f1c3a187450de61be40b341398bf6044c198869b03421cbc36387af056a0acc09c90c2a53b15e42dc83a721ea033294dc29d1f5d4a6616482c7023a0782901c29d05fa480c17f414f829e08c294bc68b0d064a2a37ed1b30df94a5609083e1059a49548ad5293819a033c8fc814302e600c487052918336033a943c68b0d1e0a7494382cca48f0f5492352838af24a0a947c1491e8d4a360c58354a51715e43334f6d8d1615e47b6528986f6456a943c19306054a160da925ca5071a2c34185e90ccd4a061f2838d091149fe2aa857ca4fb1a2c3418668a4f7068426287a10f3e1bcc37b816782ce04d229dc51b0a7549e628d8538a4ef0b7c7b345918b2a1642862c29d05913ac61f28eb0822f1f5408b85e1218949d60e6926902424834166907322b549ce1f285dea4d3073410f52478bc2177a841c45508a2047c1bd4d0182261bd43678d01242941ce2ee84ec8f370b7c83985fd839a1e6a08bc5fd022e1a2c34787870e62420a91cc29d05fd3f5609b820d0c3d119623281ad01fa3f547d551ef83fe35ca8bfcf0308ad420e221908307aa0a4c2ef4913a3de082486a48d1a2fe244a40bc8d104f2205a468c90904f620ca459c8b304ee09e4468521782920fca8e8c5770b71205e40b82891211469e0418230a2ff179448548b392160a0c459490f8bca22fa469c90f04ee234a487c90f050622d28abc31105b61f1a068c0d10aee16e428483a691a709e446948b191620a0c13b8908916322c413c88cc97d711d45f58476a18f08040f48b38a1871894848c1c50e09419e06e889e9faf107c22c4beb87be456a33ad00d1fad194e10681f303fe33a211ecbeb0479118e0d684630bca19d4329503d9e3a1872457c2f3045d205623486a30991200e4578803050609dc40a4803915e200c13c8806915f0a14144827b115d406609082cca02b06fc86f4fed9fa60a1413b88129fa7201413d88ac9e1f068434d84a308d2195e83386569b9b0bcc1524dc590ee03f44ab4d01a34e485a678c05d043d312e0e6821c97b72f6c124824f177d2f6e69d824b184d034606889489773312c30a8c4e96772cec5da823717b52cee125823b19e126ce11d8bb89233013c1dd40d181a248fa3d1c27d051a205a068d09101a11bd608986a12186431c2d486f50fb24852068c0d124a105b60c5848c81a33714144816d0d0603446808fe9108103466e2828902da21043418fe90d1e034459d816d1b8a24642cc87a31e1e017435282db136604546e64f0f89c2483422b811100ba1a9416d8dcda03225b6124824f17851e8e2708599241a029402e868f08ea1e8c16d896d0226498c1878c3b112524666e2827902da24626e2c16d131536f625183130e9105b6145816d248d332e6bb824b18b930ee0da80ce82db490c0b69243051630ec92d898898770a2c4c48b3b18760342631c017028a474261dc93b187613842cc920d0d4e0a2c02e868f08d23f4c0898115130a25943d1c505039a1e8c10e4c3b92761414167901504391e8e93987a296832d041068201164130de0c982cc983b044c1594bd7834e0c347f64b83891e12240a683f0968335840ff8b8296772cec92846cf835a1b3a26fc4df0bcd2cee49d80d10a0a235e10f8733839a0b8c11246cf856a11a439945ab823e07922d2d01f033d03462d2824b049a48e405a88d703ce138406885ab168209742cc86cf06760a443928f071e6e084c9068bd722e230ea367d2391682166412e85ab01a216941258237049a092446b81e709de138436782190426)) (q (ReplayFast.packedGroup 6 0x166e3529240856b1a2c34783e90569137e4a58947092a2512262c5190e0508d62af823488cb3b9410f44638fc245da1d8c50724f10cc6291837685671384159405b802600340e98f0100b50cb6882829e8603068444342ed8a0a49e2159c4e30b35037e34a868b0d261a0c06f42998d2a1a4c134826b0b49099634a8693249e469c79c41c580a60dea0c0c55f046105ae470816584ee245a0a0c087033d037e7ca81e4813f027c40a80df127504d621a843d0ba217ba04fc165013d045e0909073059904466df8d3b047233e2064c1b523f205ca04fc117013e04d413c80c901be052c435409f822e027c09a8279131a032409a82790d060444804886a822303242c4813504f2045c40a816b022208e4127886b036a429c23b8be48223045c09a8279022206d42c48815214e24d409a827902d617940a0416b88d2119c4ca413387562602064c11720260322088c3290be2470c08490bb1969032609a82790192059c0998939026a09e40b3893d08d21a8c0d0827901a2044425184c50f3e1efc2f18faf126e26144954167862a24f2099c117019204d413c893904f224d423486a3034203f47d58fb70f4206043798465026504d61d88117026a027e809809e826b04d40b2c11701a21cbc94e4139831a4a4209ac1172026205409c8135123504e640a8916826b04d408b88150272218c0a5c1b5252504e640a88f505b60c4414c4135822e205409a901311fd03e616d80f8826b205448d84690d4606840aa80d1062a128c262879f0f521bdc3df87470bc6455c4868faf026a2614192924f120e370c5eb824721d904d60d086a308d2128c26287a90e8e455c3cf86f7062a23444858f0f01fa094c0b54111894640d4088873b04a61be45eb4117902a037c40b4111862a40d43f190ec81f3119c0b340dfa0b6027e06886830afe045c19882770192191c18e814b0b1a04447b38f69059e0c1418c80df10ea2544462892f034212dc04f9277044e04ec492813902264494363873b0de20bc409a867101fa03e209cc58b0b1a1a3c22d84672196420c4d483e11f5d037e06481111ed20c643418f67059e052c18e811704ee03440e2927710da15fc2c6892d044e11a435181ad0962191c198868b0d1e059409d8265123e17ec09c82b3129e3ebc84a80de856b17a42ef42b3822611a435181ad096203e2132c92104ca25320e2c8571f5e059494188be8223045c13d882902961634064831d0c8e045c13d88150afe12c40d686a308d2071408883190fee47dc0b282b282230c7413d87f70d060d4416781c508d21a8c0d684b10b1a191c13d857f02ca0444159c823103a206c113813b04cb044c07c41118d060d540c5858d0b120cc434583011f22208c40d823101163cec04f81130922044441341c58b1a0c7413d80d10d0615fc34781c5218a3d2c1a8818d060a0b2416588230fee207414981c3013e089c09d82650e420bb20e2c5890d160c649018fae8297032408b923f102a034441a89611ed20c643418f67059e0c74323827706621a2c2bf868f096206b4351846910ee231c498816524ee089c09d8957124e17ec08980f912a616442f4813912ca257209cc4b10c5e471a07cc5fb0662027c89287230fb21ec413292150c3a18ac31681c509e6137a06fc5e924e503264a380c9022e48fc40a868301f216242c6858b027206ec7b38f65059e0c1406f83271296118c9498940828317c423b8dc9046e35da06fc815247e03e42c4858d0b1604e47b283050d063d9c16780d10d1615fc77b8141112a0bac23486a3035a12c4198846310e221bc433809f0bf6044c27685c1029613143d0879d0e621f543d786c7056a307490a861d0c4a037c0e284f30e09052e24a887302a60f9424641418d0606ec2c5858924ee0cb209cc27b01a21a2c341857f0272492c1678fed05be20ac35181ad096209ec19887f7103a206c41186290bf6044c91d809f09da1ec441281891d620504413413984f61a0c77b87f681f31a0c43b8ef7249e034493f823c8193055423486a3022e09dc198923f102a0344341813903763d9c1aa82cf064e059407c85890b1a0acc1728faf019225644aa8929013e044c088898512bd044624b813d0fd50326351846902aa0c9c18281ad094613143d0879f0de61cc43df85e3019249840a58ef32005032623481ad0d160324311830281931a5434982310142067c064811100ba04da311c2931e76307487189228bc7128c35191b104a6425a159c58b059e11a435181ad0d161a3c16f88c9117e128c7d784c5053a1e8494a87870faa23048db924721b503e60aa868303760d5419382eb060a3d9c16784690d4606b425883310afe258c46384a324ee131493d89270f421e7407c85fb02261cc43ea87af0c3a0ad415986230c4a178c848413982aa09ec91f881501a21a0c41a8139059e47dc1a88fed064e1b3c7d741398b1a11a435181ad096209ec068857f10563fb441184a31f5e027c26285c10f421e743ea8735206a2074367881b0bf604e490a46cf8d061a3c16f829d1e9619d60c682c8838f0b5c4784117876220540e381168763205491f8900838f3db418c924f0af208f208bc81511fe205408b81c70d0606ec1aa83051ece0b3c919891503764a4c430432d89da429c33a92868533118c47d41c78d06045c0dd83551ece0cec91f88151202) (ReplayFast.packedGroup 6 0x4362e08ad722962a9401a84b3096a279c0868ad1099647b426686811fa20634563845513ad04364f3914b154a17048a88add006a12dc2598fdf15b6168c4f189d12056043474049e3a2a22b748a58aa51fbe2b6c2d189e7096612d47cd91b313c53e6e8a88add22962a947ef8adb0b46289c01a91d5140e3e6c1ba908f00d53e6e25991ca93cf17048a88add15ae452c55284b3096227647cd8fdf15b6168c2dc89e69f3700d456883f9158e462c7cd45c1a2a22b748e3914b154a109c2e090e3085a12cc25889b71372480635984caa3ab12cc25880bb136e26e4809883ca397431c4dc45c1a2962a942138ac707ee454456e84b70962289c2e091c7236e0f428e3c5a7150d46de05f8a868b831dc43be85c0a3671acc57d51b180820daa8a8d14b07362a922e0c4b3096a0f641eb915101aa17041548a8ca31b12dc258918ca32712dc25a8039009e0dac558518da346455e3a783cca2972a1c52e84b70962468c7fc874d0ee60a341e64ff9896e12c47fc512581822a1a879c5cb052d43b635883508dfb007403140d781b2035c06d86fc868b0a241a250bb80b242ea872d0e50999431e359858d099e063c1df4edf9dbe0792862c061104142ee295837aa14f180c22b50a387c63f0a84cc2fb2131425e2c78f151ff73fec138509189ce138c29f50738bae0a9281ac94b0bca2502807d2251e2917662ec85d50d2d400e2ff86970bb211627fdc0a904653fe68d1874f07953fd67c5851f038a016478a4ff38a42078a7f3c3d30e9f1dd43a74fe58b9e173434b4fd7842601c27eac2151f613ede31d92809f5718e41814345835e0c441a24f6f8202040c7e14f6d8a0a14e279cc5f908c2187a354c28f0d513c3e2c687878d6616f2379c1150bf21a941a387430de61e1c3ea91cb21b6102c30e4959836a05ca4a9ce451c96103470941f992a6256410281f919b93bc62ac83989d8b149c34b4ec3898e14e2758cd630a813a16290821a9d03393c1cc84e30ab20d9c1d34e4f874646641cf4dc985de09d42cc83309b8f00647e1804d04e936760f481fd1b3937064a48821078e24fa50fc43d143e10d26dfc4e90be536de283853909d244226dac50b229615f26c8c1a3077136267038e2d083232526b1c21b19d3148429c4ccda0a617c265dc9330622252a60ec4e90389249e4938e0d1c96107464d4bd789c2139c2be4b7f80da012402783be96df0f1c7fc49539bda254c6824b6b86ee068e1be80530e3505f60d18315012205f25afc5570af92ce6345867f0b752cd629a85371ea12cbe8eb818f1e2923b60af8163191923ae7f98c0090bb2174476849511d52176250885c932b30041208db4930b14048c6497389ea434a0d9c1b31fe9241e11e89069247157c491472583521c924b7c2d7183925962af920087db17fc1f649638c0e49aa4b0c52b24a9257e18d90a292bb013c87949599b2207ac68a480f8a4a203a4abc9bd1372125c449495588b211d24a9c1ef1b09253e29184ec927b204c30b86191c9d24e6008801500dd241e77889071b6e0904601453d8a36142429e4117822e3c9249bc04f23b524d61ff82d908260fec66849319f060e7a19fc24117f904de09b8fe7067d24be02688fc90f3140c43c492b9ed623f2494c15f01fe00240494815902a3802493c9271942105c64749278836106470948159a0e07bc6c34247848e2052478cde91d0208345b546538ca623c2492c2db1199248e292920e92432d346f681fb1b09243627b804110cd242e5c48b3503de2c92483cef1048636da439cb8f10ab2d841038d16848f21cc67d8247178520566e38c5b048235d23fac7f510a91f2e7fd87cb10291e9604087a4920730ac69f82411b812176249885c8ca7194c86392529203080c59748ff8a02394247dc8ff11f62ca458881f9163123ee47d820503d62ce247dc8fb16dd23fe47f820f03ee080c67448ff91fe337c0fd8d2e91ff081c0f68d9c91fb14940f048fb83de2cc2465c8cb0a02140c70948f98b8e179a47ac2cb05a923c647a8b5f11e22c5247ac8f51ede337247ac20703da3642479cb5f040a2c52478c20703de2cba46ec5c50bcd23465ad8d8d03da3442460ce31048636b245fd15b08e9221e5ad8d11040e3902440cb6b1a5607b46cd487f91c2117c46e487b88d22382439c243201d21c6134818090d731f40958d2a90cf008474281c090cb010401f8d888df3177437c485590aa221a430cd63049a31341258d6290af343412c8bf8905b20b4441830d12dd11be222846e835b06ac0d64855861a25ca416c30f060e21ea415c47706033f5c23a41ad835a0c02414c30f060e2202413cccd080e32ea411cbfd1a2209046d846a98d520d1a40ec45722ed0ac62fd82b0902b1aa42d748139bd2390430a8e448ff31a9c7f247f5861e0c1c43f47f1871a0eea0a7cfb5029e3e423f5c47707c611d2397c45b0e5d1f8e1e289808fb33cb410f47a9982602e45b447a18fda456a3cfc04703911e7634d84690fe11cbe8bf91768e4b06ac0d087f88e4739cc3098e768e4339bc76286151d851c161bd84588df303cc1f9459b8bf60b4c2cd46f185b60b5c41646cf8316133a363c5b105d91a56234846713511a4e07484328ce31fb48c984348c5f2f4c12f8be48c5b47545bf4625859e3d9c48e46238592084c16645e38d4a0d0a2d2c0a70775)))) (q (q (ReplayFast.packedGroup 6 0x1e5450b8385010201d450690a90fa20ef47fe89cf08d6271a3cac7950ece12cc258808f156e264c517471d8dee039425984b1159e1c745128ad50f7610b420f8a39158a057c4e28a608f77289438e86f7159e000407284b7096a12c47d98a0501760f343b886bb0efa441c5308aaf158a1e3e22289a487072a141c18a5a8e3b00041fb80e506ce2b5401a841b14711bde30980e48dcb1aec3be836914c22aa2370c61315911b7e207841b14651b762ac84ec8cf71dd43ad45f781760f322dac7730795020625b84b30102154c1c545ad8d5e132a277c5490a661eec2b644db8b4612dc25883cb0ef61c4489344a7896e12c429983cb0ee61d92000c001094e142428684ef0b72168c26d44ef8a1a142454285b90b52136e25b84b3096226844de91c11371129e000850914b2288c286825915b10dae1258a6e84c708140e0416d81ce459a000c00102da2a842828aa314920934537416d800203940b68613153905b654f84b7096612d4258816d1536171420183d70efe1dcc1e585a914dd05b654f8263094e0dac1b4816d152d0dae50984b309621d743cb84a902be0dac51644a794922a645378383896e12cc25885a907961dc43bc87570f720e0c26c913a84c7139454f8a49083628b481b8a970a2a098a1b5c4e5206e2a5c28a8a4904c70da435d87b5227629ba0c3c4b70962168c4f183cb15361dc43bb86bb0f2e0da40618a970836103c51690371539000607281870001084625b84b10b69061e27784b70962060c3a687730796061c2988878839712cc25a89ae830f12dc25884ef03061d343b983cb0b5229020c1d1a306b2105c52b416d896612d4222810d071a26ba086c4b7096a266a047c4b709662742000c0e50002023c282810d09de3d6c50289f3005e3d8a086c7510f2e04345028a01082e030a086c74b0d76139427784b7096a008c527810d0822105c20e8ac9158228d481b91b1155504363a8879709de04340618a3b018229fa086ca27231a0304542408f89de280c569841714760304540400180020392034c4b3134d000603484ef096e12d40008039009e023c1ac874b0ea21aec3cb836b01862aaa047c001009e00e403484b7096a105c047874b0d760dac0868a4a811f468c52b400180d20004047874b1ec6006c035408f8002424c0474169882e2b22047c069096e12c40478a291e561d343b983cb0b4e2902061c4b3096205b2047c069231a3fe42d3802f23461d5412b87510f2e1ecc3778f0700ba13bc33d84b3030605fc0c384b104b2030c37086dd0dbe1c743988f570dee090c131856b10f228ac20e84a70bce05a426d85c701fe25bc00382dd03960842034c00100ba13bc33d84b7096605fc0c38673144e00bc527918d23463fe43a587550eae1bbc35d80690a0a2b145298a5d14720a342d687c90dca030c2fb808f048209543c7838514d22a54545916d1575297625b84b3006203a400c8075070a2aec0458a25048229a2529c4b7096a00e4027836b155d01a651391a30e961aec3aa86ef0eae017425b84b514a628dc0348039009e0dac5564069806201a40f3887894a719ec25b84b302fe061c339828d0b5a1f2437280c30bee090404782550f1e299c1c28a9315120bcc7c18ab8949f101c5434a2794ba2962000c0b509ca12dc25a84b1151a104420e8407144e46341e687710ee61aec3a68f6300020dac5258a29149e40dc5294a27816a13bc25b84b1144e455c1ae4a8d816a13bc51d4a8786be3dec530c4b3096a17141eb4a27805e289c52ec50514b528ee25b84b1079a1d3c1ac4a278052288a503c0bf14dd278e25984b50b8a100c4f191c507ad278e25984b10c9e100c25345c1837a01aa086c02f096612c408683610ea21e5c555816d8c9e129a086c417155503960b68a9101ca2b6c086820b150d03968a58aa513c6281c019816d1522039451d85090b8204bc568410da2962a944f18a070066039451d84b70962043456e85a309e20f2c3bd871123fa29724f1c16d152203940958a3a82db452c55284b7096605b43b88757144e278c4e88abc93c70e6c56e825914b914ce25b84b30a920e0a0b6c53302da2b6a299c0e5147614cc503801f096e12c44f181e7042a2a1c53080c1007e0f344f3c0630da21dea4f1c533140e12dc25889e30eb61dd489283cc93c7452c5528509096a3f5429f8a610a3e3cbc5584533a2962a9401989e30ee21aec8c9853315b60864037453393c61dc435d91930ef21ee4069914b154a00cc0728a3b06d22ac40868add0b4613c44f3853303ce01ba4f3c4db0a2e29841098efb1eb20ab454680db052d0da625b84b506d1278e25b84b1079a02d40b691dd15b5275e10291fc93a301e41c245c1896612c41b383f7083e289c56b8ac702be17044e2d1c50951264e0af84a88b8312cc25a80dd07b1043625b84b3096214341b38a2707360fdc56b8abd02be01e425483850eae1e42072c0e5157a04343b884b709620f348db8a268b6b168c1e5416d896e12c41e585a9150d043625b84b30eae0e1403c8a2681cb17048a884b7096204341c680e5133d041e25b84b1133d039656e8ad722962a9401a816d1fbe2b6c2d1816d08b6416c07b8679096e05fc0c2867301ca40ac4c982db207903967e8810701ca1234087867f0d1616d444d89c5094a27520b6c4cb23da133433f8fd102d9) (q (ReplayFast.packedGroup 6 0x5a62598944821b141c2f640818b2a0dcc1df405380a6132c1b540698a161b72029cef900a60e3403440538002014c2e8859080d30004287850700d2039454c8081154103960728533157229342d18ff881cb1d5c3a587650ee608448d18a5880d30004283850b15760e0c56c40538d1e0d0c22a83b307690006034839709960004034810d072e1794340846f0b82039425b816913310006034810d072e1794340846f0b82014c00080e5096e0d9c0068035099a063422b8f8b09222662237c46f2139179625b84b5133617061cb91c1021912465658415146d05a60b484110e390e5e25b84b1133e04340348001092216d41f585910b820dcc2b684ed072e41da2e0c59107720efc1cb819b214e13b22dac4b5096226c2248c10d071a13bc08643b58326066c8de849086d306541da84908687114c228819b0d1e0efa086c4b106d212d425989af068601a408684a788aa11be0c684cc868701a434084ca830f415c1a1410d86d601a4000846f030e132c26686810d06063425b84b3096a26bc4ce83e108ae1c6c1b9810c830f0dac03480e50966132c357818688df01a40c784cc821b0e3c2764069821a12cc2588069136d0f2e1dc83bb0d1e066c22c4069894e01a42da810d0b820f2c1fb846e8b83129c03484ee8b6b0ee41dd868b20e113be244848b0d1641d226dc51f08b1129e25b84b1021a25421e5c10d096612c44ad810d096e12c44a880690796129c38d83b9032a111424544a780d20f2c3459005021a12c44d443cb896a12c408689b086b31abc2da410d86b2072c03491bf021a0d6607283590002014c034846b094e13bc1e584db0e360ee40c78373099e1acc29c44ef81ca0004029806908d60d641e592790d8e167404f8a73150a13e4277864f14fd129e25790df0796063c25385c101da1c6a2e0c4b7096626722dac6cf1fd515b631d863f09d90d66029845b08d6416c1ac43ef8b1a1c6a1acc679096e05fc339899913060b6c30f83590fb601743a3834701823d7c41c4069896a12dc034838d133601a41c680530002039425b856d15a60fbc1e5899887df014c1fb83df07de2b0a2b6c069096212dc1c6895100d20e3425b846b133212bc00084a701ca136e25b85e51345129e86f86af0c6e06449458ec280d3116c0e5836b08d601a482d805301ca12cc0c3898720a60b6c44780fd0cf205fc0c286731e3901a6235806887df014c07289e314c22b643c1839b0ea22a8451184ff23f50f4605383be87972b4c20b841b154243e451b437fa4f214e428f83be86d712cc25889b686d312cc4db43598cf205fc0c286731e3d061e4d385e5137503b62c69278818712dc25984b1139e11ac4e0408f8a3a17fc27640818b46129a029c08f0102014c2d180e5096e12c406180ed07ee107c5608a610b6a1dfa076c0810186014c00080ec8187014c2d180e5000212dc258818709b60f2c3bb879701860fdc20d8367006a28a20c3c00101ca061c1fb841b1f661e520c3c0e509e6014c2d1864f01861e5c3cc87bd0f9e15b426e85e6830700cc81d408181ca014c0408a9f01ca014c04089e31536060c04785a3096e12c40c383cb09d21dec88f871113ee449c524418381ca014c04085a3096e12c41ac8183152d0d6602985a3000212dc25883591f660f2c3b886bb06d227e426d8a4a86b3023c02985a301ca12dc25883f7083e1b943b883ca83070da40c1875a811f0394029808f0dc2278c3098abe83071dd41e5408f81ca184c04740ed9f66280426d8a56811f287407680e500a6020454e85a3000212dc258818313fa3ecc1fb8ac901861e4c3b9808f07a1060e07280530bee1ddc3cb8ac90dbe030a076c0e500a6020454e8001019700d42138366810313cc10887730e9a060a029c081073e1bdc04080e509e612dc258805301da0d643a5874d0d761dcc1b483cb0b5229c425b84b101ca13cc1ac874d0ee60f2c2d48a11096e12c427983590e9a1dcc1e585a9147602ec4fa84f306b21d2c3be8a6114f227b406540ed8102284c1b58a488197013c25984af096a12c4222911f114213a41c683b513c20fd407680110b81014e3c78a9f08062a6c20d8a2d01d2284c1fb84b7096a12c450383cd0ee21aec1b48a97088a40dc1f784e9071a447c42389c9037a032c029837e8f1f13cc25b84b1082e10745108a3500520d743a5874d0d761dcc1b4878f079a2aac018804f1e791bde04080e50dee184c0b4c16915391c762078a9e8def020407284f30dee2a7450e8a3b011f02fc53d40818002039425984b10dee1c741cd8081143a2b2455a808f0ed21d943c187970ee617dc4fe8fb307ee12a4530815f157e109c51940818002039404083f70f921dc43ab8993011e288420d87ba93270fdc55b841b21f228ba3e4c00101020fdc7d980e50f1e106c3dd85f70f291eee87c8a088f1f28842fb8a008103000407280811f661e3c530877f0f021dcc3b387bb0bee023c4fd47bb896e12c43e489ee8f1f3ecc25b84b509621eec50c89ef0f1e28541b4875b0eea1f261e680c114211eee7d984b50f76023c55989fb0bee1dc435d91070f1e2a9a3ddcfb30ed21d943cb87730bee28047d984b3096212a40af8795a1f227c22fbc4b7096217da040c4b3096210b420f80810f02298450c8ac1156628c4047815f0ed21e5c2544081896e12cc25a84b10ece) (ReplayFast.packedGroup 6 0x204038485d8bb20fca2fbc5bb0b7a16d628f8fb882cb26a41654081935e25842da89930b72234c85e90a912c216d44c988b5013e0594027806f006600c449c89af014e110c92e8559027216f40da808110ba17dc4de485d85aa0b9c59d40818d5a130443d84e109d2020423a8fdd07ea287c0e5885d11660b6476b48d3a17a42a44b085b511420ba44b182d5167516d604f89af066606ec4e085b50a4e234a4e0c8b5013e26bc08388ee916b42f44d78961116a211a4ded1d109d926a62938607223916d60dd9189135216d427088d2935306ec27388d3a4ba48322dac5b5205215f22dac6b10b6a3da245ac24b0476094c4d488a282cb013c85e89af12c2462404f88b511a60dec27084e709d2149c1188165137a264c19986b705021a5c11e865d17ad234e053908f019e06ec46948b5813e26bc4e0908f1169270604f89af138222d645a902911a52706027837b0a4e13a427088a1013e24e44d78961231226f44c983330d6e0a041ab869705ca1c7417b82a8937b1acc02948efa4ae238a45ac8ef04fa22d24dcc3c311b126be7c0851f1f720e9a3ddc08907311e563ca92650f7526a68548cdb03ea33fa4d2c04f2181211e4d281e9108d26965ea8201175d26762c68936932f15542ab86969327264c45b47f39b7a1fca3f8c7f106a9264e3e08991813e1d1a08bc607022d263e2bb84ec930f142c88c497f9efe13b42ad8272886b10f4034843492df15542ad8ff692cf34fc1258c2a92b7138c8964951a1320d2c34b48e991d20f14477492781e63c92487c413203924062e883f291db3a344768caf082232d2476c413082a3a3a451c8a303ea080467548a39afe07a46d0489784ea3c54068927e8ef7156c3bd484783ea2f1a3f8c18f04e91f3e016835c8f9713d478847c980521ef627a851720d51eee3ca8cdf03ea34ba3d0c6ad0b791e561008d9c80d3174403447938d021e3e34785bc8ef71f44117808304e91dde0fe88788ee300b420c8fcc8edf1fb4798475b8d6a3f623a3c0a504e9110e05383ee875f15e43568fc8822b17e42308115078e160404c83af0ede110a12dc30504b60924128425b84b6345c12a8c028e3b181c80c46f789d2139429c46e5839a09d2370c113225e25ba36fc58d06ea0efa36ec7a11e6113ee27d85ee8d9f1b743678acc8dbb294488a8a650482286a367ca1b04b2294234fc4b91fc912f625e90448cf313a4272853e8cef029461d467387ee0424493428f851e0f1c3e546578242181c79882cd039a0ba20a6c14d07ce122a31dc7130215187e10b86c704e9187619781130dfd04f634f813d093a416230dc09916dd17de30085e585d20b2a2e0c6b506a112de35a8f66845b08b41178017096d16d632e86968b47138427485f4828308b404181408a6707ac0f68b4c89df24046c244b789ce13ac1549298896b243c46444b381c243ca258c02906ba41b404944af873e3bc41d344a789ce138c29c4491802e003c082446f8e26421a233c8ed172e05845f943b588823cba1cbc3ab0882266a1c1c21723490dae28090fb11b9061634e865682ff037420581758b8a0f72083c6b50b6d03e60a480e5837205d2061c3390b2e1a5a029cfaf0b79000625a8673030a05fc25984b70cf200042f08053020e03e407289c701860e0c44b836b05b6416c4c84383896e039402984b301f2041c25a89c708d6333400040e5896e014c083905b13020e0c1cb80e48707041c1da8397000219e40bf86730d5e18dc86f818b23c617cc285866b05b60e0a1dac39708e603e21cbc0f9020e014c25b84b508d6266a1c7c51f06ed08462e884250bd903e602984b70966267408384d100a612dc2d68397076a062c1c7821107be26644d180f913010ed62668106872f014c25b810723da222a108c1070b5a134402980010bc219dc25b817f0ce612d44c789cd0626132c35982db0422272a1c7c48d0cfe132a1b5c0fd08ce40f2083c053020d072e35685ec80a7072c83c80528423084481285e28397014c25981cb06d61adc16d898686d306ec1a741cb896612c40e589b6868f141c29c41cb896612d44d780530d6612cc4dc80530d6e1abc0e580010bc219e4259867306d2116c235861d0bda1f6c28585070e8e261c0bf867304220d1c2d48ad886d300041c78368842300042f0867902fe19cc2d185a704210e3e285850f074d0da602981cb0d064394266838f031e02042764343837a1332185c2db05ae259a0e5c053072e1abc00081cb0bc2174c1b486b708b60c2c23585f0861719e4259817f0ce612d44f2899706160d0c8aa41cb86d20ed40e5430b896612d418283130616228c770897e876b014c1cb80010ba21a04253439786d60da600085d100a61a0c33f838d07720da438d4053872e0dac1da839700a612c41c684ef07be26a21dbc38d20ed0ed62da8397872e132c2358053096647044d34397a382072a1a1c4b3096a0b6c4cb405380a60d0c1fb847309950e0e2f083050bc6132c3a1845b14a90d0e1fb80010be2014c00084b3096212d44f0863707ee0e345c185d109dd05a628f911c80a7014c0b44211868e453430d40e58be20002029c211071a014c0ca90012382067425780011fca0fdc34a85ed08ee143c2858507153a039456742118d1e014c0cd83b708b2115c8e0927080a705a477c816900a61fc422283b309dd))) (q (q (ReplayFast.packedGroup 6 0x2ad61a1807083e307c40fe8ce2941340445048ab39a1a09046d64ab1a1c646024becc4518ba0e5c61e49798bae0a9a243c561073106662438198906320c44bc83c512f92abe40483c511b125a641783c512d11f8e3f18832937f210c4d183c5137d2ab62b6848e8dcf03740af8025149e1b9c07f43e7819e0e8c05090e107ce0e62555c3330d6a131a554cbb51a5a057c6384395872a122a553c4c30f292a964a4893f0786251a29dc4a3092a223a1e8c5090a7600cc1e8453b8b1a14ea551d0a715392a8626684cb031a43a217ed1f305f90f461e88b7e9373238c40488e107a226e254fc08f22fd2a76284853e95370bcc3f6405580aa01440cf4a9981e617748b047df883a00ac84687510f661d2c06980db0b8e23e43ef8296952f081c80e4a95804a057c7934a93898630b41258d40904f209c5498cd1082e32da549c401080632f2413c82719b12a4631c83190cd12a362c6871b077a469a545c521136e16cc85a84ed0c021a5a544c58f0d6a0ccc0dd84b7014a2a2453d85bc95133fc47b286b505f2021c3e8823321223f2251cc333057e0af44a88987810e067a214c429130d21ae4358a39026204b46384a39963204bc57f486b90d62c9225cc4b91471015e25c80568a4712e42914a1f8972287a543c4b920e5265e25c8996890b12e4242485d897221724a8c4b912a122d625c88b48c7712e431d414189720502061c4b9018511be25c846e950b12e48014a818972473253fc4b91d8529ee25c900e8bb312e42ec4a7989723b7a051c4b90145131e25c84c68baf12e42eb4a77897242aa539c4b9217129c625c906894df12e48214a6989723d4a136c4b904d9299e25c8f9494cb12e47cc491389723ca2479c4b91e811c4e25c87128d2f12e434b419f8972067a184c2cf21b2244c4794187834a0c240c38fbc94c3347c1578ce493cf0eac02089e7079d297625c805706f5055e25c86590cbe15cc7ca84ec81b303640ab80fe8bab13a42ea82cd0c46403252dc55b045e15947fe4a5989b20e1a52bc04d042e402a473c3c911cd29562b885ba94a73f3c3cf4a498a162922528c00d20f5293e3ab877d22dd12ce15784b2949b00c40824a4b82be1dc24f0c02d13c203fa524c55b0cca15f24eec4c3128d0026004817491f3140447c49c393ba270a520c3f30ba218cc334490d83561c7c2cd8113038614bc678890c931f15c44c74a3b801e3b6a4eec3c5078e277251cc3330d6a176251bc2cf096e0b5251ac461133528ce10e8070946313fc20b864f230e0d82517c5071e4128b638e82e2945719944834a29821e0e62513c197032205ca512c14912b1288e282857c80af015c8ec417d893a05f2510c1530c86438c7d082fe943f41a40b94a1da09a05ca2b2c08b0aca08c250dc0af00310cee19d88b1051202944044a1992c20ef485d4a17878e351a50ac42922150f7606e83dc942700d407484270215284690f879e941b174421283f08a47148c7624a09941208dc5f14a0999f208ec5df4a0394063bb2503d1f90119280e125824d18cd1cae501872a940b0e7c244841f1c9d280e3bc83ce826f06ac09b4a0185ce0b5426449d1891a12ba37ac68b0b7906660cb81988a670b5c37a43fd881e0ff2189c40113a104f6189813c853307a4299426389ee098a132c29904c927de1f089f68dbf02bc36f46e58b1e1b924fec6b51d05275e27b89d693f7000453b49f9865e489a494c02512511bd623486f4927b0b3c49e42658abe0992196c601065927de2749288921b0b6c931429f8c020a7a3cec20712191ca60d0879c8e3f0b4439441f789de337468281f716291a9e6fd84011be516be053871a8b072f6411f8bb2812f160c35380970e3e16ba147cfab063d06be0d7828e93eb2edc11d8cf293e708dc1258bdc93e306e40b949ef828e0c840bc49b78a42085c7cb4935888a0bba0fdc1fb040e33923cac9bf112212744db43ff8a0613d468a42d985b20ffc49a879493d300cc03643fd88220ff475243f9881e10341fc8ea68943126c25284a113d1119e2338cb893db309c74b815f19611956251865489df14cc27749e58d1219a2354c1ab0d5116be1e4828d0b5d132659d84c893c7369468282431bdd13266d28d0504822fc21a2c69d068a3d142644581898211d2147c581051d27865c6835a867f0cfc5f2824b1b610cfe11b833e8333066434b49d1805e140c8ac919480fb140c92f404380fa010a4e7d24d03d2430a3cfc5190f3d1e5666a84091d9d07e63ca81f8939b2fdc23d8bfa926b116c49a49cb857e078a3fcc5810ff127266d18bef0482340a4e3c6b106324a347c849c59d9a3aa42038ed6935316341dc409d813a1fb4077810e92db25b469f48b58d6a40fc4a88f4a810322d47c08081074d22d645a85b90103020445a89a90a5627124d4c8b523122674040920d210a3bec4d48f8d0ab6270485e823302420ce44e382f305f60b2434b834b05d1271e040920d1f1a421477d89c1116a42f44e4920d1f1a156c85e89c7046527262ad82331e620a744c749c7a41a42147ac8fd723f242d417f49c59f7e01c24e0c2ef210a228245ac081009e22d403890bb01020bbc77d8121067247e425f81bb24a126f684291db04e9121634b848510b926be23489469327142c4bf48d38e9e0f3a45ad08523b609d405280709167350c0fa8ce08103) (ReplayFast.packedGroup 6 0xac23d844101ba0f643c2800b00f2304a157cd31055e34045f842af849607268688dee8253484c87a8033025237846f88de31bd644d42128de90ebe379a094c001000643d41fb9213006607247358e5d1b2e2a3c7349135084a399c7328441055e03741da8a11075a1d743c183d9204e11f409486e0839343d49098033039244d421284531a4612ce1258c0e88a70eac229824b1a5a0abc6954453982e30543af8c18839334cc1258c1e801334cc7458259183d000e00480030a7a08640e484319a4e097e1258c1283930024001853d043243d40e4825f194e31c41cd8bac84bf109c12f8d010736092c608425f88a634920e4c0090a7a086490990f50392348c638842d084e34ac696875f1a51072600480030a7a08641258c190012000c29e82170432484c87a81c904be12cc2138e61086239e2157c4c3055d12ce6558ca50863130c1d582af933e0d0c2c4425f9fbe107c65441c98a7a000c1258009043207247ef8b9a839314f4001824b001208649098c0f0ebe305a004c00921ea0abc2188003140600240e490f5055e10b4001824b049a185c62d400984be072487a82af084e10c421680030a7a085c0f39213001212cc1258617188d12ce1258c4e80130e04004824b18ba318462b87630e2e25f2004c3f70496185c61c8c5918a20eac23d84b30eda1e1400444b397a61b243969171096609743178c0904921c544b3425f8392097c87a82af084e10b400184530c2e092c620445387360e5e4838ab11f05097e0e490f5055e10c40018a030736092c62241c9a1ea0abc2138431085a000c29e82172426072412f8d4f1afa35bc5e58ced1aee35641cd8d651b02130c05f85a7076a19ec1e9425fa1ea0abc21681c90c2e354c1cd8eee839343d41578427085a14f410b83f7242623740e48bc3178a2ebc5e08bbb088211ec2e2877e83930abc46e90f5084e10b4001853d042e484c0e48d7b04be0e5c1298d6c872f171430b8d7519ca152427c84c483930abc46e90f5084e10b4001853d042e079c1fb92130392357c6b88d4b1ad20eac05f8397106e04e422941c98392097e30b8d4883931c0c0e48ce30ebe33920e4c0470a32151426a84d7228211043b686c9039245c4530825d04be33ec38a896c8e07356c6b383ab017e130c41b8343133d151628c804700f211ec2e287030a8a154c4ee8d5d19f60eac1c2876d0d9207248b88a6104ba22bc4b649dd8b8a11043bfc3d70efe1d641da48dda1ea109c218842d2426353c6be8d6f1aee35943afc3ab0ebd002600483848ad32eb42b444d788f6135426b91411e160f5a3d6c3ab106d1d7e1cb871789862a844cf458986ae1334265818f0d061acc13a827e855f000c1578c7904962e8a157c003055e2eb400185699906094c5c842af8a7a000c10b81e724260e6c2b48c75172231a463b85890e321e7c8b882af04ba31bc127823b18e631ac38ac55b115d15a61258249046e2e7c5c98ba1172a2e742b487190b131d7c8cf45698ab61e7c8b882af04ba22bc5cc40038a7a085c10c921321ea00cc51a81e7157a2b1c001842d0ad236346c286171b2915a6213842d03ce14241a185690e2a139c29c85890d0211448bb8e171bd20b5c3cf471586861c5c38a879f1c2e185c70e471586860abc38a8dd301ce052c08247158e2a45da38bcde91bd6130c8658715811e11422b4c7190ebe1c542b48de91bc20ed46f347159c8a38741da8e3c8ad33c1c38386171a2214040e0802717f9000e0f38abd158e0fdc2848c851922322c6368ca10a32140400183432026408420f8539192e171416b879f0e2e1c543d988dd17ae1eb42b48c9e8007326c001841f13ba3262001cc6d1942146402381e707ee10dc64b926f0b8a14041b787610eba1c443c18002958f44d42188425193232146488c8b192e110416b8a10946b43d429e8219146a2af2562cc0504b2394255ecde5192a10b42188e2b0c2e38ca001c3db0006070255dcabb18d92a7e10b927900d600548444a35946a14f426085db043243d49098509006601ac7968abd157e2a7c2b885890d021ab439789bf1932390c2188e3f0c9e391254fc4c1153e45dc6f48ac385b61f8a55fd0f50a12107c23a895d0d0216240474abd9e5a00cc035853d0982176c10c921321ea14248eb85c1069a06dc2c48abd083e11d4047895c957b14242608a9f22ee294464c4a358a7a086490990f50a1200cc55e8a350bb614d455f91d70b820d34796818b0b122a7c27691771932109c7a38e3f1c6a3acc1cc847b1c412afe87a92130a7a086451a8abf15830b6c4c44abf806637a46458de1084e379c22089b108a6047c0354a358a7a086490990f50a1200cc26884cd09962a840358f2d03161a0433f86b3220a14e42738a35084e12341cc89811bd237846f383971bc5260637882db13020f1c4c54a359932322c3788a35078e0b6c4c54abd8a7a0864909850900663f7c6458c6d157a416c0358f2d157e14e428e910512392afe82d8c8b0a6a1acc2c484ed065b0cb448e4abd9fbe32444cf83ab19260e6c55dcb9704b2327a29ec53d00e129562a0901308e916262c48a54957337a469581e91b3514f68608049237243d40a5921300962a8c026853d00262944848847522ee08c419f8c7c954743d42848aa30a7e107c28e8458956f349c6f281e91b3114f678a853d04e9)) (q (ReplayFast.packedGroup 6 0x42a4041853d019e06d43da87d7061e09e443147d7910615e40b347c389ea41aa3bfc4d50d1a156c11790a9010614f406791b9036a1ed426a85791a821f0c3bf87948f6b135434690a9010614f449d468d93ea08e41278bb081a31a3426a877901be1ed411c824f177e2b842d4820d018221047e980d1043d1ed626a8779102e34ec5db80bf0b5221043aec09f20511a3626a868d09aa2edc11d875d19e51de66a1824f178d1a3611c824f0eba2ec2068cbb12152156c0098017010e08bc06885bd0cfe45cc17f462f89ea481226ac249049a092c61887790d1a14143178f651ed21352317c7790d1a09244f990a90ec6003c009862f0eda24ea3bcc24b049a0924618868d01be205c282824b049227cc3b18bd103d215143b68fd28a8b156c11790a9002e1f5c2a291968edb16c4854855b0ef6021c33d468d8496093412489f31862309c2b290a901061db4140853d013e40a4346476d8492092c1268c31185e08044f990a9001e004c041876d0aca309461380df102e02d406680cf042606d45e885171276110c89d87790f6a1ab435d85bd233e267461147798a2e09244f9824d049630c42ad822f0aca30942d4913b0f6a1ee435d87530ef2467c611920d114213848d183d318423ecc91a8c2d0eff14ec48d827913191db661386e10a7a01b4396caeb01822022370c8030c5f01bc066454585be027c19986b112f2271a29ec1bb019d0da615b912281bf1db437080df0a8a0da412890a90ab6003c0098087045e14f4037877f127514f63f3821d0dc2159431780df1a7215141b4853d1a7624ec22190bb0e5a34da3f3c6e101be094485e90a881bf037c3b6c0cd0a89037e125824d0dc218bc61890a90ab6003c0098087045e1db403780df0eff16c433d40df81be15123b6c6e1049a18bc1258c312152004c0078565184a15141b4853d00de087449d84432176308c613872d826609e438145458dc218bc2a2872d044a086c3b1825124121d8e29090a90ab614140098087045e13b4771863d05fd1cb639686e11e5a42a4128472d8dc218bc126824b0e591d7e20c901a8ebb3cb4854472d9e5a42a46184717984a308c1d58c268dc318bc37089f48e070b6c48446e18c5e27ca364ca6703c918be1278239049218bc5d8468d8e36176a317c5650c5e1a34221836904b6156c11790a9010e09241278bbd0a7a0cf404f88b10cf6087485d8bbb02662efa346c62f01bf0da449d40d18d1603447d7923901bd18be2a2862f04b6156c11790a9010e027c33d8f2d044919ee29a85050b6629bc276462f84b6156c12782490a7a09fc876857d0b4f14142858589978e18545e54545900617043eb453d8a7a09241278bb48a7b34841258c0a8a3345dc1234487809224621c1c82501fa1fda185c1b5028e05ca06bc56d090d000e1858f5504bd000606b80030a120f9c35a800102533ebc2dd400181ae000416783e723ae062c1c1800302523cb487a84eb1e8e0e641d14441958a34621f3c3830002000c06b8129059e14240198f2d08822472094c2cf096e04e448e83d90595035e00082cf0706142406b812907cd12e623a84b3a2ee3bba1f3c0d70a120004167838300660eb448e434f9a16344c68786e717650d3643088571c61035e28485390a3a000c00082cf242643d41ab80d706d20d3a06bc4b30666142429c80d7098e0d3400190f500660e8c06780a123f2139c1cc83e7091912ce00082cf06ae142429c851d000643d4909834f80663cb439783711ddd035e00082cf000619fc7b38f2d2132241a001c001059e000c2bc8f6d01ae0ccc35890ed0cba131a06bc0330a120e0c00082cf01ae000c2bc83ad0ae612cc54f8f2d130208c4504432d9a1a2fe412a8df88007142426a800301ee000425980d7069e00cc26282cf1e5a0cb21a7d0f50a1200cc199905b09aa16cc2d884c5097201ac34f8abf086d035e00082cf01ae12dc7b381bb069e3db43318bd681af04e400082cf0706142448e82cb01ae1474300898e833b06440ce80ce89af023400c44d597ae14e2262c535131d12ce00082cf00e213141c180330965131625b854089672a7428e87e705a911f65618ac088a715b424444419e020b2c1d683d98d021a3c2dd43b58a721e9c48e43ad81ae012c03543718066107c23a845912ba04e4035425f85b6220a094c139123a035e165851d0a710006000821900e2000410c90c10092033c0dd82e880131a342474001a42600040f390c100962a8c0048a5500e1002600081e721822ad4909804b15460e0c8bb8ab8800343d445e8001000600241cd85090252097c07b83f708f20e4c9478a250292035c4f884ed0a6a176a12fd181099104a6680886d1bd6057c5f840d79a4e39c46098e75016e057c327870f0f3212aa000c0011a4e097c6f2400180120e0c00190f507ee484c09480011a4a39a46f180b70e1e1bb436c8c11017e24a205bc50123f900061d580f70002337c5da8aa91a0a011c28c802500f202fc04986d30d761d5c35c8371070a037406d843f08f234a47ae8d1a800300041fb850100560704383870f1e0e1bb436c83ad049637ac6c28a6b1252057c3cf80b7017a035c44f43ad8d76467c5e741299a4612cc6f04009870643d4094839b001210941cb4129800643d41fb9213006604a473b9135084a366472f8d271cc639c47378e6d008e) (ReplayFast.packedGroup 6 0x224c187898a82230934068858f0b7a19fc34080051f7e0ebc001824f1a761de405280cf036a47e4066853d237202d4128868d0ab6044469a850d1f660e6c5468d41091e42ec3ca84c306e225b2088c5a909ea434c3a686bd0ee60f3c1d490bb1a6e04440f3913c849b000c3bc824f1a7616a400280d1014a033c0da91f9019a14f48dc80b504a21a342ad824d1a6a14342be839b1fd6255c6a04287809e42ec4de424d8b52093c00184f50052434c928874d03ce1af43b987c3227a0f3c2888d37075248320acc859061e0c4442f41119a6e145427a862f21a6082c3a68d210ee60b9c1e782b70efe0bfc7c1406380021c5c8424005800600141278bbf00c62b84060882080c7000c002824f177e018c128868d0ab6034419c81110b1e16cc372827506761dea088c7d7210a044201ec3390079018e0018005049e2f1c5df85a901a2018c57080c11082163c1d7902910860c44419415391a647c2031c003000a093c5df80d100c642cc088858f02a5018e0018005049e2efc068804f00c642148ed811102a70ebc8148cba80c70344001868d000a093c4e0808104d207341098bb5067a018c814913280c700141278003176a14ac34680d104d209442ad83392486169c3da403d8a16264c2a2857c800b00f40688005210a000c128868d0ab634ec088858f1e2a16cc19d9096807b000c00280d104a21a345db908519c222cc6a185171a7616a405f81110c5e20242c783af0b7a40a478a86b31a6a087c10e8843106606540c78083015a20fc2868fb3059e408c3fd8a931b790016001815316360944346855b000a141429084ed01a209a419c803d21760bbc840808f0c7a244c3da9242807b000c69d8bb7003a02e4128868d0ab6141429084ed01a234dc859804102b2018c36586d10d761d5c3aa803d09b2134c8698d35073634e43bf9138807b34dc1b7836d087e00f43bf4159800634dc0208bb7003a02e4128868d0ab6141429084ed01a209a419c81e7050e08246908f0d02b2175c2ec8a851a3a34f401e80e11a721dfc03c83cf0eea1afa0d2c4c3081a0f343a7835a82b314142d98fa882a7001410b80810006094434680d104d20ce469d90b30dca044201ec08b1de23e0c0a98f471441001600180d1176e09441268b1b000a34d400e80b91a86083469d85a907360ef469c89e70e55001658d8d43148a291c12e8d3b09ea007405c820d0b52434c36687550e9a001401e803b0db61c9c3b9809305220f4c0d282db08d2178c3a4874502b20622126c003176e0944068824d1a6a34ec05f839b077a20dc85d877e849b000c6a1868d176e094469d84f50b5202fc869874d0d7a1dcc1e783a9049a4484395d0bb1a6d09361d481e704160204690877f14763bc47c181530c86123454c82fe84931064494400384920934125800318611c5e10b800101020f4233dc123033d0cee3f881950cf60a0c19d88cc85070a0c142883289ab107480e406d93060a2441c400381a21d8c2c784d50ab6092c12480031f7e425c78a908517a208a40ca818f03d240fc03685050b6619ec53784ed0a3a147c79f8ef10e2e202c14488ce80db09241258c2f09ee0924125800317a207a406887630b3a09743e58c2117a23c540568fbf0b3a097492491e915d5000e068876309aa01b400146e58a0a156c10b8a8b217a08ca036c249049616cc2c783390a0a156c29084ed0d3e30cc28085d91852175c603806d10f230841cd8c2d077a30942018001232a2bac3c2802122e901b612582490b6614142ad852109da176461485d7180e038434f8c33184e16740f3828503fe2bac4db8a8b01020ab47c187170e5646d2001c76301a201b48098249049613541338fd9075e033c06686990cfe06d439686e50426302c8fc8c271eca1ddc610839b185a123c55380030f291cb6124824b185e13dc613820100da03340408c23227a1ee43a991a322f200cc610447d919a0a24404406d8492092c617820109aa034413381c30ec6163c2ce85bd184e40a4359806d0dca11f457580c10e3f20cc38f882e88fb0344124824b0ec61674100806d0426302c613847d0eee308223ec39b077a11f2036cc270e5a0134040806d13d2308c00d823918411d8e0688763014a20942828ce90fcd20960688763014a1f9c124824b185e03443b180a5104a0734617853d184e03342d4821324ce302a412c24b04921d8c06880a50402135413480b52372309c066808113711f9e04f82748ec7092412580d10ec642140888c268ec7092c1248763185e1f5e2828ce88ec7092c12480d10ec630841cd8c27077a16a485d871713411ed62be91c909da1ac425e4763840221e22a2c65f0d3d135612489f2847314543e141118bb60a0492140df813e3fda068c4d504a2037c2a2903f031e3d943da859d01a213542d881110aca42a43b1871b00261db47c58239049e2efc5708baf018207cc4044239976e2c6c69d8d3919c234dc05f801d03e6279a088c0df0a8a3d943da90410502135408885790fae08e458980c10ff60c5442147d79636350406087fb107e1b8625188428a8b135412880df01a2135434690a90ec61db400780130dc1037e06884d501be1f5c282893b0d1a15147b491968faf135412847b581a2037c10c84d504a21a3451d90a881a3135406882508eff34e41d58d3681a3034426a868d0efe))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc3e6816a84ef000c18286a304ee218c32a891a8d47216c47286558e521a8c7b886548d9707fc0f98ce68d7f150400d46418c82027c3d34641916200f600d803d013e190479b82170e8d190601e80030036190419984b9094e08f48d3853c8c8300f400d84b70432033231ec5070cb629fa21cc3030c7a1902127c69f0bb210e201ec03d049e006c11bc003046e12e62828f6d17ae198c32e8a7e849f093c01e801b013e129c0668217047a1d1c8d391b90971093e066809f007a006c10b821912c61d1c1278d008d1b11dc9389235021e0c9219ac9271e610b1628f90a684fb0cd434b88f3101509e64c78253904a12f201ec03d019903d63f580f4807b006c01e809f042e1d1c11e85650886059600083a0807b404c00d8139033a027c10b8747043214dc12984c9007a059413c42538036000c17d855b205e0bcc48982c5011e09e48bb84750d7d00f6264827912c6118c23a833e803720d413e8071003609f441a803d217a08f411884e7201a094c477801b0b7107d685485a9222a02840cf401b84fa00f441a8081217a42a492c88b10376495c365868d0a2a1d74006801b00662104814892b03ea1f0a3aec27d007a20d445881bb12724384067427d914609f401e875d102d228e13e809f0f4209f42dc827d000622cc46988a2916709f445990e7106a019c01e81b511461a0409c80cf014242a446a845521c20f8c34a833e91ab00f40da80cf014242a413e88b321ce45dc19f48b3813e09f43d088b2846f445411b48b3813e09f400188b30b7a234e35a8328916709f445186b3029611da451c27d013e16f244bc47706020e7a11bc897046e290a44bca3d0496282a444c47503760ccc8fc81390a7a12fc870920d0fd6116217dc56305f521fe18c82e28c87190c46a46cb8d9608dc1258be090c311d4090819e90bf142c4ad857c908f15ec2b9874484771a7c84d41f58d1a211c10081f50476336a091c013024520d641a875d04f92106420823704962f7a17dc2fb045d215e2ec83f08d1b1a3411b824b17d1213e1c8871a906b00f406688168deb19fc37a476f8ede3c923d1c7a31069212e512864484fb00f413e475b80ae0df213ec8f704fa252228cc4750a311b768c2837a85ef1a2417b82cc8513299c53c428590fe0a1442740df8d5a14cc32e8a64807b00f414480df0b1e3fc4814816681bf0a24916803d01bd14ce2c783390ade1ab42ba865d04e31d1434b41bf86420a7417e4107867209c41398051108900f6144885701021d6c01e80030a66027c08380a504ea06fc42584631dde11d479882f30db90446009811084a7211c12988a28a671d6c42b828900e22a2402e82e50a65216684280b11095215e3ad8f37007a0a24083c09f020e48b2425c349147106fe0df8a3906ad1f2e17382d51a011d6e3ad803d0b711d6e1449250823300d4784403d800600f432e86630ab60a242bd811906321f4400980a9013e0ce434b82750e8a14a40f14119851200f42bc9250807b00f43ad884a807b00f4144922c807b212c052889704d240a4052889704d2000c2d48339109606ec0cf855b05123cdc5eb9197007a3e5c2df850d023204841ab8475217a1f2c538843c90970a2400183290cee059a231c45b08c5211653381e28ebf140c3af4841936633d2365cbbb047633da144c6cb0b1e40a43658003051221047e486ad0641210614486cb000615e419047e78832209a399c827083a3e9216cc0bf01822b8411b8ae285131b2c14487ef03a23f8c0ca858f06720b643568fab1f92175c7e242d98d960a243f787331fc60144054818f032a3fc419c80030fce0ca2036c2d900d91cce14486cb0e661fba412c557101718f427642898d960ebc1444111801a04423e5d0350d2a332a144c6cb0b1e40a4144477f897a180c27642f98d3605f2144c00306420be411483290f961dfc365833905123c540c780ad0fcf01ac0088a1e85131f2c0e181cd00060c1438f828912651f2e05280030f7330ec19447b588ee1a5477747858d02188c171477f8d96163c81488d68ef320cc486882e8eef176421d46418c8213b23bac8450786212a3b1cf7d15be04bc57a474f9efa2ba23a4c52306f51d16302860109d91cb63cd8d4c8e57176c430428d851a04242b44143831e050a2b0c5610d2d14ce1ab85328e4f24746804719880e406a38bc77b04e11c0e30286010d9b156c27646cba19e3f8414545339292247c29989468d7f34ac1258c168c5f14543174123802e048a346ccff04762f1a19fc33f178608ec67d45e394ee05c40b7867a8b530be42d3c0870fa10a2e4a4828b12650a361c1828d1b89144632e86630d2d1366444830d12e90cee19d84d91d3e185c74d44d98c2a186474e42798e0609e4899437186e2309a269cfc701fd11f605381c4879f1fac4aa43cd8de20a2489943719d2e3a4465886e71d250cf65dc8c128677396472b86131ca50a4661380bf01722dc2141c529139509460e18a5f0bae0b044cb84ec849f499c145827d05ae2412126d1290e31059e141847c822300546e340d181a2059c44140d186220c3c44a40059f06438c1cc4003800a000c346825101a20ce40668111049a163c3728fbe849b2f6c00182510222001406880a523721f5c8428aa48223001406880a5019e06d429e80030ef204445db8bbf0b5209341d78cba849b) (q (ReplayFast.packedGroup 6 0x3efc3b6425b80360a1412d42538006094c1458255048a33ba145c0030b050a167b282e284ef0d3c63642679a0e2fcc7028c8d004a02dc385809284b7006c7b2891d046d05a688a816884a7000c6d342378006052e6ee8bf104aa3412098c56f0aea3d44138411f8006096c6838bf304b2380a00dc0cd2026006c09886f502d2019c032811f03761ad4814925d0e921a3c2c5853d01421cbc4448164823f006c0e3811f0af2052a0e3c69508ee05920e2c6ad0aea014a0a5c14b065105ae85381e482d3000c53190b1141d04c608f801b033a04e4098901302d504c610c84b70a6a06742d885b30a6e3bfc221925d02d215640da813109d905ae2d885b30a6e484c2b8816b08ea2a14262416b82ca45dc047845682cb000c411413389ea13c4708411f8036241a01ec00313c5006e066801b007a156c10c82131f7e469c45781390a7a0b8c3c2878f059900f6066803d096e047c05283af0f71047e032803d0036087406fc55b234e46e42b28443115e12dc09c806d00c60792036c2c902ce1a043478efc80c742ec0018529112e115c8bb8e171c4238ac6f482db026500f625b801b0ab644540f380030a6e14d42d985b109da033434f85d9042e1d1c17d8565234e12f422191b922ee11d41f38d111c8a38d446587191c15006e066801b1f7e085c2dc403789fa23fa00dc5b90aca110c0b280cc8007000c00d8237006d000e06f803d00e201b400d80df00c6086410b835716762cbc001847512c6071a08dc1930336046c08f836509ad037e0368a0905b200f4410400380da006c0b582150fde00dc0018063069216cc78980de82db420c0cd871a82d7006c01b85050006018c19983570caa16cc0b585710b6211d429a84ed097a1974047827d064d05ae036801b006e16cc0318f4b031e3f8c1ab80df84ee0cfa036c037003616c4031803d0a0a156c001833301be01b42d4834914f6020c4a8808f0fa2021c133822b20b60b9410c847522ee18b441041678e8a0b2206fc06300da475c00d8037031e3c54290818d0a0a156c2768fb900363c5429081c300c6416c19980370b6216cc01e852f0f36187c0b58a8508ea45dc316882f0fba20fa036c0370ab6000c2d480630666006c28290a9234e0bec009801712262aac3a2808f03ca01b41a4867a80db00f47f68f2d0435018e01e816701be006c01e81c5003600dc00180df0b621414142801b007a00dc06f80630b6201b4088909280db037c10d81c3039a000c01e8305079a10c47bc871e80c700f40b380df007a006c036806304a61fbc10a81cd02da2822129c01b0a6a037c19c80370b6216cc282855b09da05ac129828b042a021c78a8a85031e47aa145c25308b6000c00d803d01be01b403183050436073448e84311ef21de2129c003003600dc06f85050b62094c142c215010e0fb438b42538036037c036806310d6092c3b1874e80db00f40368166849f16cc11ec4c71f7101b606f801b007a01b40e2c7ef1412085410b81cd02db0b643788b3a80db006c29a80df067200dc2d885b30a0a156c276816b00da1afc23b8473099e0634542406d803600f401b80df0a6a14142ad84ed0b660ce42d885d90d3e093c036416b867216c42d985051fea02c484082531b9104c60b584bc81eb40ac8d0408783363c3413a4073810e486201bc037003615040e2823d013e04c407a8339006e006c001905b0f6a11d403982e510b204843038ff512a20c048a3407381ea04c482d801b038a11d401b8679007a01c4039823d000634040b6812b0ad105b68eb818f1e2a06dc5288ff302da3cc20e2c03700361504777823d013e04c407a80370036000c82d81c5050a0b9442c8ff50fc10a1601e8037026201c40398eef20b63404104887a838b00f41424131806e00f40b340f5806e00f47f64037838a04c435b801b01ea0ce4001823d013e0d5c10a82750152426426389510f360a2c01b803d094e29fc11984e5062e1824235828c87db08ac171428b838a00dc268828a838b03d401b803d00360fb410a81c4845708ac179874505990fb60988037007a340439680f4838b42143954131806e0a2a07ac03d0f4600de32080f50c82006c01b82171e2a02a40c78003203e027c0888131003600dc3208217210a14d410c8b2f1a023c540e2803d1dde118c1e641318262408c23b41318c82006c01b8063042e086459790850fde000c80f84750d1a46041d240378c8200dc07ac6b31d0500de32089fd0c82006c29a800302621c9c10a823d1e2a42140e2901f210a11d423b80371ede11a201bc47708ea066c01b8fc3214603d41f6915b1b991c9e0988641013e11d4393860720dd04c6320801b0a6a04c410a8eef1e2a42148bb81c50fc20b8a098ceef026201ca35fc69f0eed1a8e30382e28cab06dc8eb4641813e00f43d3881688d30c7c17182f30e3909de234803d04ed09ee3039176826304c468041c7807a47dc13d81c68c4300347c54277907e09ec48b416b8a6e14d43448b3504fa0c9206fc817007b037c01e86be81bf00f400d800302d60ce40528fbf0b1e09dc282896f1fc203340678a8b01be06d41924277803605ac8098ff1007a000c5449091019a1f2c04090bd08c608cc77782f30cae11d20b5c03d02d606d406680cf014247e40ce8939143d05ae00d8641007a06742d985671f72131c2bc86211162) (ReplayFast.packedGroup 6 0x1a7a2aec55d0ac11e56053853c8103020485988b68edb1e540168029172d002e005807112722074124c033073d082e10581fd1ac1002e001800a814724e4051807080170f34396800b073e269403885a5006624e487091b904922a946f240a39f1e028c5264761914244742ca85ae8e9f23e46e7400b80e20d0c001800a8d6f06ec037ca6900dd07e635b8d26801701c41cf89a5072a00cc2d2876d03f238ac6888bfd1c2e38846c6802700f2011c8cf874f0ec2207406a800a8edb46941cf474f85d21db20fcc9a5072a1d3c43d82e503f109c619b8270907f3a5c624815d198920d662c815d19a51e160178784822301c43968939010204e41d3803300de43848dc882b0d1e044445b482f992a106c719482387c213b240ed0e10a79205e347868b0bbe164240ace5b231d204e2b289069017100476748018a1a3eca3f3cddf191610246f3441192a6104470584171c7d1046208840f1c191f760b4851104a51f2e272857c8f6b24f44098ded0c2637c23d3c89b10020f1445447a3a44223a49108a1711cd1e7e2c883be8f373dfc13a479597ea0094647478f9802345412a8e008f0b00a45d943cd85ba2492124c939217a0b9c4d28033079a43848dc82488eff341c43c8df28ef346940fc877790f61a723b6cde91c8234447158e211c2e08141d582db119d1d8e6f38bf11bc637ac2c18c8a8ebb1d1480b474f934a118a399c0031a222ff412a8dfc8e5b006c038414b9bd634145f88ddf1bda322c27b814b05e6373c06d8a4a8e5700848a14441940611020abc57b02ad11760d5845c8bab00b47b940d9804a03621e8c5dd0ba90e561e8800082a305441ca47298d622a420cbc1c3032d1bce19988b488bb1174379472798da321c1208b968e3f08c40b241c5800607146fe42a185420bfa38cc00315751c2e7068c35017e3a82378d1ef17111b9e00c90e1140d1b9635c874b06bd1b2e20287e71d4d07fe5b481ff1a4d1ade1008e728d3b305c6f4824b1a551a36015836a8cf711d44fb847688ab176422a467788b62072077c0ef033d19be5e489208c830f844ae44538bb2114a316d123043d187e78184548a7714ec5ae8d8f03da344a304cfa50e663eec413460383fe35e22bac5750d5a3f147a884bc8b531dfc34b44ef83e2341458c81f319bd0a6619b85b30ae2263c3a285d7059907c6277829903fe07f459841eb956e07c40f541e180aa078229dc6cb166e07a4593448f939e2342221c20d04022c921a0c3291bb90cb634f910883f7242c0fd8d9f03da35ca18bc317065a350c1018b74865b08141078b1a862f395c690820716cd0c2e3528340851f0a3c194424988ea181c41541ef8386077c0cbca5f14cd018e185832080370334221801b00c63d9465d401b865a15e4196806304a605a400d81970b621b9418b419780c6094c196855b0a7647e4001859d016a380437a81971bea07bc6f9839b202637fc247849683df14540018d0717e6009c8d181ef0f861d546c382050dde1b6c11b919d191a09246ff41978006018c129832d0ab614ec00d859d016a26743c38e011bf2341c2d48df3073628646ff8815032d16a68d181ef0e9a361c3b99169217514ee33b91a71875125e3ca853b112a125c4dd419791ca2384251885a8013065c0044245978a091467e423f84aa08fc5f34583880a1b9a2b4cdc3185a09046a045039206140c5f2823f1785140e122825519f5135e5b68e87040e34b225bc69d1ee904de089813680c7018c066430986124352189cfe908e908f6301852c83eb377c6f18deb1b9e379c1898d04838f11dc23a83e108b1037e6028d19048236e2031c13923f208f43c9832d0af2474400d90bd03ea018c2c7892f1f5e06042f292870a7a06ec19380492056408c0e34063865a08f42bc902900c64a141944063847a006c0fa902905d208f43c3801b02721e4c81485e52176118c02690bd23f21bd419684b703b6018c06f8ef102ca49c424644b7865a15e400d900d0cee0ca20fac01b217a28dc0fa858f03020b9426441f5803604e41968579047a40a450081f5065111a65fc8e071c6632546e887c51c5907ae6868d8b03d6379217bc8671a1108f619685b10b66006c0668139033a110c2348fe11ece295c17b8ef7047a1a242ab92371502175c073884a85ef08f419680cd08d23f8452b85b31ece110c09c801b064e0bdc1724469888604e4066801b08d23fc452b823d0d121794500423d865a006c2d9819d0479124e0018bf51a1209046d44469827211a40fac32d036a19dc0fa4469865a14142ad801b019a06742d8832515160c5e7df8316888715e4196c32d0b7110c624988a687db3f9c86941ef805e145c0f787c287cf10ac2f843cd9e020b9a1d7c50303da48f21a7c00311810cfe19f80008693158c117426784ce21a219fcf8107a10cb608f890700360c5c7f08e83014a1ab43dc4317819a424491443159bba341412b8dee8603000c5078a8304b228fa16cd17708c642ec38e42859a0e38041038b4e84cf0c3c18a830d12ed096e337879e838b390c12b8d1080370334033801b1eca02d40f38003023e47e4129855b04b60a1437a82d904263efc854902f234e01d400b82ff1876041414e81c521360344233826685b3006c08f8253050a096c2ad813900da08740e681d5205e0a3614e898e8517000c1964285842e))) (q (q (ReplayFast.packedGroup 6 0x302a48bc0c1017e2bda071c0e308b1053e2ad814f205d24467da855b029d1c8e3578fc084d709ac8d3423f847e15a2139cf7f04e51a4634086908e431c84488872292270c247d481f09223185c30c8eca81d703ac151449b87720eec34187c288a730b405d8b72830f126c0c342559aba0954623408d828a0232004c4e90012114a486c71b077616541be490b8bba03cc47f488191022522484c9851c51239e473841b0806330a482cbf3191a37dc6ff85831bf520be4178e2c8fcb0ef44b087e49207160c71448ff9112164438d48f789ee057c83348f3990e36ac5ec8daf0b0636ca478cb3d17b202ec6d648c1918227b2477c8e71d7e102c66248ed96ba02ec5ff48e99c6e326c2058e4a91cf332476084051d911b0647086c091c742ec1de88a88d832d5c6868e151c5a374470f8bf91c52008402086c091c338cc71684031c51237610c800a917f108c45f48d982e205bc53448d580222d22469c889077d213e00c8889109d206610a8fa887eb10cc34983f484df3e3413740ad9b9202b4058837884df09bc85d84e110312346235908a8f87063c2674291858a3db20f9c2910f8507a60f981e91641233e6fb8dff08f637ea466c5050c1214e2460c16102c62e8a45bc6590cbe29fa349c693087922d63a2829d186e3e4243bc8750fee0f2443b48b3841a0804593462d85be18b2405c80b128122c647689409157382470984031c190dbe21f836e8ac315842f948a985de3c9489147e587760ee405788fc84df3e3485d87e5183a09ba453c195031e05ca3bbc653043e1dda452cb411a1a38bc1038b56914740d472248a19f8609ca44dcd131c8e081c5ae48999012238c1e488e0911302ac50d405180a20efa11ec59104791ff634089e487870f0c3fe423d86e608f2440c8210792251a43dc00f222120367a8866887fb3c0416643f987f20ff2405c94b094a21b21fcc3f91016105c406480b87f2202c755486991b6018441c48118d0220421fec9c507fa3ab41fd8ed28917052424548599156126445248118d121a3c2d447ff82f23e148c843c78f4e1ffc1e388988d231a2434786910b5120362018ea2841f080c1078d78900f004c3e846b78d6e3fba148c291017e030457547c397e637e405d8b4e872b020c4c3403f872a088c01f87c3072b086c1ca803f90b200fa1cac3a7007e1acc7dc84c1003616748158579072a000c3d48806872b14c43d483570b4610bc267818f072a2fc46458deb02be1fea403cddf1bca37c45f884ff07d91f2604f85ba8dfb2cd473f4485888e1212368cb15167a090457245f785b624ca16ecb571a1a38bc54b8e06807f086c16e87c3074e1ea42d985b110d2000c6f48ddf169a36145f8847708ea008c01f83f7087e0d6c3a587550d761b4479786fd1bc2079c2fb47c38cde16743e180030f911fce403880d0fe620423e4cddf1b0a1f246f647c38f86306a3f1c7e313111f0e5748c0d00462f3c28b8c1b0f863032435c639063d21a622d821b0a61219e2f485eb09d921661ab83cc88ab0b14276808f08a908262848fb083fb07f41048b20871f142487c41a383460e3a425cf9d14de3e0a424c2d5055d1dde40488cd11b206bc47145319092000c42c877706ae1304298884b10c70f342644531819a0f346f68b4d17e2377c6f280bb09ea202429883ec909321643bb88490a8121663bb835710a70f341574851a3da0ca2425c5ad0a1a48048cb41e1832e0782165d0bb059521262d984ca90832abc47044ef8a3e1d6a0fbcd0d16ae080c6f241f183ee13bc0f889108f533de43d48de48a4f131c27642cb92c60ddc8f38527059520a680e8b14904f14147d8481d8e8a0b1a401c5091f511fe65b08b1504b22b923e6c01b10411dde16e8777135e1b144788fb111010b7616e88bc8f9702948d347c781d60aa218ac003062910de1e6823681cf039c21b449f8b220ee2218c4a1093e10c2275c4eb0f951e56878894a8ef3163c2b8898f0e8a076c29640ef81de1de442883c713a51de61e183c910911cb61e187f885eb0ae417a819e8d97197c32c82708d6f196c26346ab8036264445b460989c23f2a077c85313d60f144ea40eb81d603ba26cc82909b112fe4c7858b0a590e563e08f1510050dee304882708361b2a0e4c8bb0d562312088c50b132e19642be40a3908e196404f8696810322f4298894880df241c179811e8017000c040806f00162fe40388fe10aca2aca040c003079a01bc1748de480df0204019806f00e206748fc81c880df02040198071033a47e4037807123f2067404080330d6e002c04080a30736044404089a5072a0dec3bc406f837a01ba051c0a300e247e40ce80810066072635b83cc814702041bd800b07360722040c72d0a82028c25f8080834b19948764081874e020405180710a7a02841bd8f670cfe002c8fc83571de249c44e8414b8ba617d2051c003079a01c409c91f9033a0dec00584c90146052c7c140818102069425fc79500e106963e380818e5a12fc0408071097e0ea405a837b079a37a46ef8deb0f0a069225fc0710e5a0d0c552437b85d20dec420905b08ed0dee03882e91272207401991f9066606ec5348139097e42f400588410f9a0b9423a867b06f62fac257437b86f642ec27390dd073248d4154484180e20ba4199813923f206ec25f87c78e5a134455245618f8e) (ReplayFast.packedGroup 6 0xb641fb8227203a377a16cc2eb1bba37c45358a6d0212322c05b91c30e0e1c3418580d30f661cfc90587af1b9e170c17985e71b4a102c2a88de70c6211e437c42279be20fdc20f842d1bce1a3464541df8d663f620d3c0ad216506161dc826b077505b6110853082631ac40dd83528247069c251845f0309021e091839480db1a24340819703bd00162d885b302d20fe429a8505010e1b3434f85d70bb2001410a877b00da08640f3816d0736480487181a3135245dc8e9813100061b020b6d20107f216c42d981690a6a141404386cd0d3e01b40f382d8810f01b40b2920122ed01b61fc8005043214d40b485b30b62141400d84c50ae2176434f84bd0bfe11542478825010e05b41cd8f83044d0016900800507f205a42d985b10a0a13142b885d900da20440b6845085b3000c8bb8410853345dc0b241318036167475980031d5e34445ad8e210fd6279a036c00507f214d42d881a3135201b400d839f000245dc34e91d323ed00161fc853502d216cc2d885050ab213b42ec81311f06159404590b50b5202b48598004826314141fc81690b6216cc29a855909da176434f839b0866045e34a816480db0fe429a81690b6616c42828117098a15c42ec85d70c023c94036881d04fa41bc0c6819b05de40bc78983bf05b2059208bc5b107f214d409881690b660b7c10a8505098a15c414c8601022e064c0c6808704fa13bc789902f0642118c281448f902211421fcc01b00e219e44c78521003616d429883f9240248ac8bb43f9a3a6123a113c43307f225ec41c8915044e000c478448f891e20220b6c51f034605b422a4803842a200a497c0031b5524ae2118f92924315047d8803e922f00d4216906084071404010820303812446332885e840f007c103836a81e703cc2ee8445083e0fc208ad12122ca045488343af81760eba076c00101da40ec01888d511a5242e0018dda91df084c005467b8cf6110a473c17b0d2d23967bf823488e30ba423848ab80363ec4038803e88e30f348bb84710d8910060398172879322ac20083c891bf087400547eb804e008457247c5a13209ac34b472b83ce002c184472780061ed2367d04f0015025e11380968677034419d4693864e1954190456f89ca13848b14563844a14c2293c6ad0a0e19642b785b10a8a149a269cf3b21c642520f4c1e91e9911866f58c8b17e2377c6e787c51be10b6e2e380db09a506ae0d584610bf20b6c8a744db801614c2253c01b15490e4600580cc858b108c87f42918ac61a5a0cec00b00ca019c00d86f70d9e0b1400b819d109e0e448ef83a0833b0b14367872b094e067439383a0833b067409c801b052245dc34944a7a426067409c801b0d9e129c3958475074e141426d808f24e2225c8c0801b0972094a162c72b0016019c03280190d9e0b1423a8f030fd60e9a367c01b00021424053837e858b0b1477786cf00361a4e25c8732858b006c005806700ca006439591770d2a3c0c16285390a0e142434947eb80363db426d87eb0589136e25385051eda023c26d472ba11e000400d84a72042288c1d34561894e288a159c2b30ac11046208872a91b701c4298447f8d2e0aec543438b8a9e11fc1ee8f0b07150146891805103c9224e6eb8b4b040e340a0d7c8930ff6222c0d7888283bf0afc0ef48cb9356260c4cc81af10711fd65d98ae5040e3002396c6af0af6203224cc8e511b6126446f44d99a26392412c8bfe860f13643fa872d060d21968548164906b0344488882c85ef000c46582f68ac7158c11847758eea2e9c41a4775996630ac0af8e988e4f022c48342f78e4e21943ba82f69053198c32e8828910b2f5c2869197087121f647388ee8f3b38bc6868b570f3a3852186c46b0df10c1e186887d060e2212186c30d061e25c2481c2ff0d1245f20f4c1e91665169e08f85a704a523b681a8e04916703447da882c913b22ec7cf88c490d7199c26bc86b0cd9083e10784d6910f13846df44598d22116243ac0031bb91bc60a791968c7f13fc8c341118d1219fc08846039166180a221c88708861bc201bc0371a2e13c468a4489a1c63e0c119863f091112b60af84ac90df384480e8d1690b315e42f841ff9c0e07fc71543ff87fe342427b8e0e8c3f265468a43e3802e0f8c30f48518b5a1344428422b8cba15cc2bd827109da08ac943484d839a4212414c5730b511e9e04f827f06721a5a3bac86522611cae705901d1a2118f631e8e0c8e4f20a45a8463da03a344a209ce271c9611ec71e4401882e100471e420b90de21d41e287f6840b181406141ff882632520fecbf91c3e32544818e2c83ef07dc0fe81fe83f3081410581f8840b38bc68682051bc9180e3018b8a8217245c47640e3821643fc07143c99c6e101c725425584aa3a52107c20f1716081459340ef81de0f222b4c0dd080a227a2afc0030e4d04c619b8130894b1abc334445d8a021caa180c2db08b905a60b4830084d7157c13541318d5a04c2168c6610c7904de1688136886322742188858879321344908774848b40bc3949196847f08fc1228568878f242c1e543c3a4fa49fa077c3c3094a03ba1e1c7a7078e0f241e141639232058c0b08b9a87871e9c1e183c6924f2ea4630840b18a5249612f800308cd24861e489c2923741340bb4145828a05da460c1030202006241fc8c1107d24666518e5502be)) (q (ReplayFast.packedGroup 6 0xc1432380c304d208ac171891d11f6089c6824229a0b615ec829802f0ab61a2434586390cba3d441178f830fa224c40be83bd002611ac216841f06f214b40e881db0f820b9c49287628363249c0d880f5080a315a0d8c40308362e920d6c403161905f67c187d1001e393a06bc2ed222a1abc06b87d71eda131c31c871682a315ec53f40d7a22a40bc31c84c71ed901962d684cd03721344017855b1446465c28684cb126219fc032907f0fd2097426580d106521a140d881cd049a30bc5e88c2115d62edc06b8f0480cb132c34c84cd037200bc2b3882110da252c0be8944805f0194017834280cb03340178255033a01943934073923a1a72032c073232e0334017825500ca3da4005821307861d1c1be40658016156c0d68065115e04e417187450c4501ce2bd855b02a201cc11487cb0f7108a62ad87cb222a06ec09c819e82a305442ad87cb0a79054601780cd02a247e40058139042614341718931073e240c045829b1de506c6174853080cb002c1098065014a0f243a389bd013e38ac23182e2835b156c7b483191fc208ba0a8c5f7135e1b12017c02f036202948dc402f800600ba075c449015900be0d880eb08b6159c7f081ad005e08a484084a7060e0c7c6fc402f836200bc2bd8391019a3bcc3e8813923f202942ad827902a20a1c1e741518c720ce42cc81510a220a844bf402f8362156c51191970a1a0e847168e471c1a344c8d1802f0eaa1c441318deb019a0f2625388ef21090e868cb850d126203ac24b927121c50db66868277a03a381a0d8c27703610a9e6b1822484ef156c88a8231205e004c31c80cd033a408423a836d054e198c4578f3104ed0a9e1b680cd0af6156c11890bd033a40bc00b8013029e237c77184ed03aa0a9a1b6c0cd0af6408423a855b046242f412a902f0e52084c1b6837d8ab608c485e8213002e003c2b2902f05c622d447f84a705150db64578a2c83eb1434230416382c6246460c815d195903ae1be80eb1f1240ba075c0eb014a0df488a9053036a156c1b6807310c103ae1be831d014a44540da855b07420db432e8663063603ac17082d51f061f44200800f002621ec21682c5108a1aac0fa43a1863a029488a81b50ab63d3c85f86cf033a01940cf89590bc6113428882e304d2237a1bec55b03620db48cb80730a1a029490380a50672256453b81b514d229c47c7808b03ce46e41be83f70846122c00184df0c790df619c8a77210d0db60da855b217d06c68cb850d03610cce19991990363296c85490ad03610cce00790a884ab142c8cb855b04aa219c524902105ef11dc34a873284ab142c274865f0cb2065c17b80cd033a29242ad91150a46408437882310aca005c46f8ee9108e1b2c15c8463112e16442538254864b292428582e305d249a423286f085ef02943cd42998a3e00247dc427d8b2216ba13bc6c911bd094640983a083cb42ec10e41778b2a0ee41b983bd03ca05dc23a8298849b2084048886c83cb165438d818f0772147c86f878709ce13842be83a2832328cc11141778b2a139c2b291a70e350546842852b2165007603c801d01760db4918410b83ce002a07ac0031941035e27b824c811f059430f861301bd022680e8d0c8013001428285b10b66006c06b808f001e004c00b8579098a213c7c580891fbe46641cd841f0216002400181fd092e03d471187ad1c31042e009800f143a47940c88a8508e90226002808f0026005c00785b1109e3e2c26280d70b6605a423b86bf073e022423a8a85031a042c0bb8490821716cc2d8808f0026003c00b884f098a05a42ec8151021606c68c0839e821716c426285b303ce035c04781690bb21a7c00183c9060a054400280130036005c007884f1f1615e422d85350ace22840858a091d663cb417b8947078a06c413b89a2821714147ea81e504a211d2047c5710216035c29a85050b6216cc0028475011e09f4119832504a509de3138495096d042e29a84c5021616cc2d8800501ae4a3c228833307360df41fb85710a0a11d404783e104fa08cc06b801b08aa2824759800304ee23cc12089cc88ab000c13b88f304822ffa228cfdf118212bc36f847486fb16c44d4871b03460dd40ca818f20450cce51386be864b0c7c19383330a2109e634884748217035c23b800481af14d428285b10b66133c0c5827901ae212c12940d78b6216cc267818f0e3614140c58535155a06340c8800501ae11cc2ba810b0a0a155c4128645150a188472742798b66133c0c880d70a6a416c81585b10b66001423985750a0a09e4192410b8ae216a207ac39f0002042a06bc5b3099e064406b868901ea0df482d902b0a0a03442b8874505c6247443a437d85d6129207ad05b01e9035e2d984cf0322416c81585350a0a16c44cb827d0d2e13b459a80d70d7e0c942d984cf032216c42ec8b3520b640ac133839b0006241206bc5050a6a16cc26781910b621a5c002846b20563f7c528849106fa431c06b839e84a33cc41288962882310bc23b8ccd02110db63ab86bb00820eac52c836c82d7448c0b543f9885a11da1cac00309b10a56216810881c70a542168fb309c211dc0da80311fd21a0434384730c7611f4071429591aa45ea09fc62b052a04fa1a9c1610ee10bae2858527116d0b661d885070ba23eba113c09f0afe377418f8df11bda13dc307860b0f6a) (ReplayFast.packedGroup 6 0x3c0b480b920be28a20bdc5ad026e0f24007800d0856068c239850321424054357888702f602e41718f510862456c38e84b7076621c412986650745068e0d181ad145604da0d6c137035a43f42d641ad826e068c32d85030d5e06b421584f9034606b40d88137202a19941d8822110a506c609b81b110e2003c1e441b18d5e04dc32d842b0a0613e20d6c1370cb6140c357853108c208920d1c1370a06408480a86af04a6068c824866b23fe18d431c8f51069208cc0078013079201ac29881d10a4e247418a41a3826e1abc03290fd0995061e4748511192e100c07a4137834604dc1fb85030d5e061c1b3801121ea414c80a886b073615e403284cf06b2062c52086f9051d068e09b83f70a061abc0c38367002243d48298109202a40840d681b110d615e4032887d01760e0c230868b0c72197423288b304b1061e0d19053026e0fdc0848503204240543578fb3030e18e433486670736019426584cf06b2062c1478191036206b443e80bb0706157a0c3d053026e0fdc29e9015030d14f68299015063e1c8a1d0c1d107410b866928d2908f634b2111ca7d0439081e3e1879e83474a5c3d041378446408409b884720a61abc26584cf031e06340c5839b0af2405406a8941034611ac28a83bb121a0ef40c1801321520b8209bc6af0446132c2bc9053202a40843239243052a0b8c06a891d08b61c944a0886d1266247c126841f155204dc2cd8b9b183e081c60a4515849a145226bc6af0cce405426b452d83ce150228ac8211266252430d893e84471abc3339015044619b2170c253098e0b8440785e483471abc267818f099615e41cd85030972068c28a806504a5149e3ae82c7002e1192291cb4d1a0a37c4010850106d607046f3870d1e761ecc3a745158002431c1bf41ad970e03d40d68b0e830f17dc4a0886d128a24b449986a501fa061a289c2db112514464748405083638f2281d0150af6143c33686af0cce088e31c9053063d05a60b4822282a305a40a8430782d20c1a043c169010d0bae0b482ea89fb05a446c44f982d2239a127c169049d123e0b4848e89df05a4414447f82d211fa17ac16905e90ace0b482b2850305a4140426382d2098a0f0c16903c1139e0b4885689bf05a43e3411182d2044226cc1690ab9131e0b48510898b05a42d442d182d20b4225ec1690eb508ee0b4823a897305a425c44b782d21d22144c1690511128e0b4884480ab05a402a44a182d2297202bc16900ad122e0b48522890b05a44cb447d82d221720a0c169028111be0b4846e88cb05a4540446182d229fa22fc169098d11560b48a7688a305a4538444982d21c4a218c1690d2d067e0b4819e86d30da441c441d82d21ab431b84c6853f0a7c276440b8cf204321f1c2591bfe37cc3af8d06879f10c44ef84a113b6128c4ec43c9885640b21d6d24f120d0e867fd879a82af05a40ab432d8d6a035a054c1690d6a163c78a87f101521f1211ac1690a120d9c196800f0b1e08d21b4c09111190cde0f3800b0ca50616859856503090aae0ce80cc834711ac36381a284b3000c64641fd875620dc048888a81ab24cc187886c80c316340d189a880bf2fe464a8e2d02be1404030875523f6381c12c8e310a1a0e6c70f81fd00f2017c06a80db1ba217741458a090d9a0bcc38a82ab0b2e076c38b405f8056227c07f91450dd2017c36a40618dde1b6c388892900c202da199c5c5081603748af432f9c5e145470a42f189fa13dc72642e1844a087c1438369051d0a460b4826b052106de0db82e084c3109c1c741a184320cfa071c0e30529062622291368277177477a411391120eea060cc03017638c205cc42522a5026e05c80c1189901ee02086e4807713e42e3801f06663cac32586490e961d342ea81a101a6482c09d91ab0b8e036c20e802d025a026c178854b0f5600ec19b851313f100ee01d807b0d71026e2fd832f0226036c01687390e761cdc39887d5031219f48d4926d0136144c2cf854704c2161a1bec00316c50ce62e38f60866f18743ed926c82bb05840ae8c60866718fc84643258fca176a00ec04100390c368c184e1223d0c1e2768f51132e19aa051c33701450be600883e284e71acc78c402f803600ba0eec1e309d2138413981dc85db06741d642a183ce244a143c62d04490a06242885684c7198435b42558aee1de2051c65f014508ae3ee89068347147c0d142298a161b2a113c0030f1d088e57d858d0659035e2de80090b75030e4a3893f154a0f143e640819296208443682f91289019611380c3222a156c2bd86910d5e196434b8a4900ca11ac06b82810be6027c52485d3064a053c32b8269123a088c04042278af6019411382291efe030c2f484728453089c135809f0d16035c357857b00ca00bc2ad856704621594009890d124608a41228669060a1dda114d053005e292478d87d908ce194c42d42278186035c2bd91150ab6292436585450502247417181570cde088c45e4191861a3d720bec6731195030e06b905b0af6156c061874505c6247401782250f820202061c6af00ca035c114866920b6445401786970f4e030c239817d05e60ccc134865705c624740c88081810237b2061c02f20b61abc03280d704521e9c88a86970cd2437c0c7818d20a6156c235831f018608c42b28013121a248c3ec86531179030e33491150d2e)))) (q (q (q (ReplayFast.packedGroup 6 0x43ac43d408d8ab6142c34785cd07421b3201bc019006e0234043811e811b023418e9053032e067c303891d055d067e82991770119065e13d82e280770d2401d417186923c8a0b7c3490a8505a61a48700827f0d2437f411d86921ec204bc3490f5d023601b831d0bee006418e90531dde047c15784750d46021e330865b0861016e64f84191c9101560019054806f0e9c90880550d06006402d8037046a241a01bc507006e04e202dd0eb0759015e46f816c80ab006402a90eb027101569088019120e3e0c4b283a521ee087a01bc6f71efd006601b85790032033c02d803700aa40bc829813e80ab0c6c0bc4019803200de02d81388033016c00c803700ae021c81780970cc605bc0b8865d011a0874112828900aa065c0188847090a15ec857829e811b025c04684b8812f016c043902f04a5021e02b805b003200dc067904b063642a42b2927d1dce0f0479680970449015e067808d20a6021c18d8056810f016c817808d1412033c82985da80b7006401b805b0d1e1a0c8dd858f0b2649f40b48087206617f40e687d108020b1c0079191043a086c27282ec810f016c00c809f0b32163c067831d20a624742ed8de480b700dc08e805b010e04742bc805a82d318e48d6411d803200dc83781cd1f461ff418d871680b70064067831d20a6247400188811bc900660b4805b023a006401b831d2376067c0c7921d04e9067e0b9921d203d05a602d813990260e8a02dc08d023a0c6c00c80cf20a6055409c865d0cc61a3c23f800300b62204234405b8c8e143425c888100b61c0c5044139823a131c363808d023a033c263831b006e414c4408a09249e09a43ec87d0823b00640bc408d8af200dc043c6fd0b71016e41781b51c5e38cc6868c951e7613cc01582db1ba1006600c866d063604e48298019063a0b8c02d8a131e4a12ca02dd05307f20e9c00cc03700320854109808d0ffa49f418e8ee511ae053c1154019811a1ff493e80870ae615e400c80cf02d200dc18e905304ea0b8c08e821f012e1bdc02d88bf0fc223041fa863720fd04767968231045502362bc80cf02d200dc18e817102de067c046811d05c50236849808c810f15e40b48037063a021c0b8816f08de067c046c08d0972087a046c2bd05c5021e82982f68033466c0b4839b0af2033c829801924fa1c6c02bc5db051500662138169085a15e41cd80190ae6143401b831b02e205bc331865d0fa240bc0cf8013210212dc2478087039a0ae442385df0f35006601a80cf20a60234504825302e205bc22a80190bb6015c08941698af2033c8298ee7063606dc09fc8811411025e2bc851f1ed900de0838037063a025c09f8169063605c40b784c70392002c0cf8531089a218c3e8877b0586021a0e4c1690636041c04b831d10c606de04187d08367051c2d34169812e052618e8436827f49f40838097006e033c18e9053060a0c6c0b8816f027e11240a4800b0a6245ec431800b0aaa1a3c001822d12ca097484b8541079a37b46c28b4d1a8a377a0a4c5550d161a0c0b482d509921f448178013212e42147d385db0a6207c422d81c8827f00dc0b781710d161a0c3478097063a066c135813f11ea132209fc26d03c100de01b8107812e0c744294037806e05e4331865d08be3cd401b81790cba093a04bc31d05d100de0bc80370cc60c7422090cd0c2a0ba41574037812e000c0bc831b019e0c74829864702aa00dc09f91e5020e40bc29981490d1e25942cc82cd0f461fb40da41498fa2005c009855b0cba131c3bd827108ca0a0c1e681f4820f002c76e8037012e0ab42208719020e433209fc037012e000c30f800b0abe037c1568edd020f000c0bc831b060a0c74829864702aa22ec46288b9214a1cfc39a8107027e184c19c841b113900de04b82ad000605e418d8155066e00dc4b280df0abe002c76e889b08360ce418482b7112500de04b8337006e0afc395403782f20c6c04b83370292000c067864702aa131c218822b006e0e5422087190c6a08cc20d8a3b1dba144a0a4c2c108ca10c4115801720b904fe4858c891a063754280841b016e227c386813f0d85041e18d88b9060a0a4c3f68f430976230a04bc179012e1a2c001831b063a191c0aa81070292299425189651dba005406f861f0abe0a8c279841b05b627220a4c00302f20c6c18e90530c8e0cdc0db81730292407c0d941b7836e002c16a85231be2106c6454107a3ca000c6898bff048236cc13281b7079a37aa04bc1790636033c82985bd012e041c31a81e2836722ec46288b9118606cc45641e382f20c744838401036e2122083d053019e05e418d85bd0cce025e2b3865d098e041c19b8717118a201446388b9012e22b2083c1ef0a52078c403810687fb15e42ed41b59a1a32544848e328283074c1fe4139874a3e0c48340cf836a033c05281390a8a3b9c18d81411411151682985268a7b033c05384a68a4f4a1425340df8006037a288c67f0d5a47d2281c09f205200143e4431186221f8a0c4c421031113e617588cc8917142c32f8573091613b21d8cf250bde0b8c30485cf0d6a420c2c6843086b300241274349800627ea18ac79109510ac603b8079125d0746327840f11f106c6158869b0fa506b62c680d68347027c06b417b805e0aba0b4c055094504de357817b099e062c09b84cb085615e428183c90746) (ReplayFast.packedGroup 6 0x85c3b58e06842f1df471480f703ee038c4528b571a1a008471989171ba238b4470919506d6387c327839b1c6107de0718b571a1a03dc7198e291fbe381c20381f71ba2085c6c5845d0e0e1df48ae9100842f148410b424f8a0a3f5210bc25d069907de71480f71c663f7c703840701c6085c1b681e7235e07da10bce331fbe381c20380e303d23f7c1b640f781ee38a42088c95080a38b207bc0e301ee07a412788a481ef03dc2088c9483f306dc2d1813708ed03de71480f71c5e221c0db40f79a1a13dc07b906681c7042c68681f904ee038c6c481f981c643f441781f90216038c64a8d0d21fa38cc05b87070d76237471788ef1b16145c10b841f061a3854023836f08e5085e08580e321fa085a0fcc0e303f243f4136833f21ea079c1fb841f042f085c716426d83f243f47198de50c2a38ba0fcc0e3192a381c13681f881c700c42088e3301c6381c1418407058a38a2141cd0d0016038c70381e720390a06703800b03ce02220fcc1f910f2343207bc0f7020e38b213dc26d00f6141c703827b1c5109d601e8a2e80f7381c714840901ba09b45ab845b0a5e00b471984ff04ea343414084e30a0a0a0c70a901d00aa01ec1a781ed0fbe37e403a823305e63742141ce331a1a381c1368b5708b614bc14181e703da07a47ac87df1ba10a0e703840906d90a06714826d1c0e09ee6868409203a079c7d881e884eb2d5c0958de484e7147c0e1426d84da002c7038e290812079c1b6426d84da015c2108db684db042c6868e0709aa38ca135ce2f0ea6381c8f88b5684d3199400c865f0cb215ec2b983a9030a42cc134827f04d613b40ab879f093e117c0ca839b1f0e20b46f98df517e638046c3881512e509ae859826904fe061433280190bd217447bb826b09360f2c23b9177105a37f2135c5d30ba217a413f866500320e6c41a8dff17e61a9c1b442698cca006432f857b06aa063c1df879f013e17a4084846710d9099619b83251149097628281c281fb03f44a0425b81a20d02128c48723d108a61148f6c849f14840db42479a0a377c3f3901c820f041c5fc42359f42258c88b422d88be070a031c06302f108a674285408437005c0c1804f0066086c1cd802f0dcd086e0c180a10016084c02789bd0271086660c8c15183e029c5da42179c5238cc68680a719290856078921683eb39c476386151d9107be00a83f083c7193c3cb8581095907862828224839b00cc46a8509067e0004004888906fd07260018c8a838714e4004853e836f0d1c0048fee815302a43f741b5859e19542fb41b1801216e204bc5a1012d03f607e886c833f0ca41294199a0b60ba20cbc009043d064e0048224829345dc23185ab0ced043e02483c0813b0efc0cd84568013002404e9201135d002604e80091ddd03060c9818d03360fbc250409d80120e9c04e8009072902fe5778b79017e2d5204dc09b0181033e0018b58814f00ac053409d819e00241d1809d00120e5a067c537001214d420f83670022043c37e80cf032e05242c78138832f14dc00485350d660e8c23683cf07260fac27641498502139c23e8aad088e0662087c537083e0d9c0088535141a0b6488c85d1088e1ab40438306819f40ac23b40a7816e1c3c37687070efa0dac0bf849d1e4d02760048273013a107c23b409d8012029c04e8906814f002478c86ad07cd02760048f190d5a163459c83d9013a14dc29a801b014e421442683bd03863f547ce85df0526116c297894b076a1ea40d8881a814f00242b283a2813b00241ec82190036027488291e9074d0296018909309fa041204ec01b1e5a00241ec821704320abc483809d031e09ac379891c813b241c78a906500020942046c0030ff101be35980d680af015c00490fd074d015e87e88dd0a0e22aa01ec03d029201bc04382bb058202342838056811b01bc04382c105760524332808d013a006c1688056811b1994053406f8cca029404e80cf0ba61e340cb85eb1f42043c03782a9002e02341d241978cca029404e80a78292174c2f9806f0ce1029606781490cc2486c8bb85d30cca065c05285eb014e0c64174809f079a37a2053c2a9002e239428c40a5814a0524330921b0036174c2f982b308e2029c0cf40a58292198490d85d3014a3dfc8758471033f06ec18c84de832f065c06781490cc2486c8bb801b05a20ab433281e7033e0adc04f8e171c8636347208e2b04b644fa0cfc661019e052490d917700360b443328c4b048e0bcc9274197819e174c33283310b220ecc287839c819f052479287ed0cca033a0a4c5d30292053e287842b0be5052633283a50cc205247f4803d0ba60c4c23b8607219217ac04384d9129d05263328148807b444c18c82f30cca00f20a4c09d074d00f6171891d007902762e980cf055200441e485d3019e0a9404e80870cc2196c23f814f0582015a04ec5d3019e0aa400b809d0291053e0a7850f0cc2196c230414f8ba6033c28786610cb63ebc04382a50c0a0b047d7847f055216dc29f88d504350526287859123c20e8a083c15f1929033e1798906811b174c1d391e10a1e164201bc00f18c5006600c8037020d006601b831d05d200643328149006f006401b850b0cca196432f80cf02f2094c2ad808d0ba63bac36682290a36149410287d90301023601b855b0032199432c865f12be053c119808d0862)) (q (ReplayFast.packedGroup 6 0x6ce10583ef10ed06a637d8482810f06dc304851d0a36021a0c4c855041a0804595412f84fe008206fc1930a6101de24980df00ee00240974077a06a0fdc27f8003025e1e141af88dd049e1d343b9807715ca2ecc5e681ed117901de03b8cef1b060ebc59e40778036167403b8241162a02ec68983d30dc212c20b7c1090706096440f830f0fed02e616880b8814f100c05341698b1a213a0a6c6b50a05020e0418290828b10ac0fc413f91a210f209ec145092104be001861e825317241c5404b8af613ba018c4e104790056005801520fa0064849804d043a00242b04015806223bc8498013002a012c02782c514a213f4094812f0ae215dc09dc45908e904be001810b210a42a41294129837206cc2284127885a2002092c5db071a04541b1839e822b0e340a68fb70b2223fc1db83650ada2f5c1ce410fa18a22f2071c6d701c504361908019063d042e2ed8020820f2264828884081f70344194805481db26d44d8899b068a20ea074c9ad1306223409e89a681c702d41588092818b18240db40b98dee3f6a044c003004206ec82d853c80af088c0384055823e143405c805500f62a9409b80e880ab02e4000805500ae10b420f839b0066022400d86f500f61e1c5028eb30006233a044c01b02f2027c49b808900f502e602b90fd0a1a02e42c683c281730e6c2d781830771015e1cd850d0172038c24380ed00ae418c1e180c481db0d0c8f440e381c602e428685ad01d3465c12940e381722a9414540c5890e16bc849405780ae01ec0bc800308ce37fc2618890817300143c980572402006c03f40899bea2fcc0fe8df680ff00cc0c18f2d0e5d01ee001802080af000c6fe40558066466408f404180ae1502011c04f021d0086010800b00a900860108c95004638ac020808900f638cc87b807e812b174c01e85f4811334340f380891c5e13dc0108c9500f638cc03f84251c5238b41fb810720cd02260108c95004638ac044812f1bc902260118e2b0042325403f81a1008101fe0118055004207fc140407b804232540118e2b0082042c03d8021192a008c715841506d901ee0118e2b00aa01ec0d086131c5d01ee01180951c5501560108c95004638ac020c12d16ad00860118e2b004238bc0208613011101060208e071a1a008480e81e700162292020c0231c560104703840d1c5901060118e2b20c638cc2078e2c8043008c71580551c5200841fb83fb00810086716807b1a1a008470380551c52435c145874b0efa141c0118e2b04ea3744813807e812b185c6f2407b8046015401084331281008602a8e291a1a008c7158509069a00148318e3300f62d5c01086171bca200c0f480948133142413940959c6614041b581c10c8e1c1c1cd87571c3e465c23d911b1b5902268318e3280ff09cc70a407b8a1200d40ce80ec80ab343402a8a151c6609847168e31004638ac2078e0721ae1d443d9825703a2090c6fc8dd1153636b202ace2d1a1a008c7158505000a015450a8e33081e237406588191c0e07a480e405584c21414011800500aa38ac7168e07081a022202ac1e71f5207aa020c38f1c0d00ee11280090a0e3ac2011c0410076079c0118e071b120222011c0551c66008c02fc50f017101567168041192a106c68680e300be2d5a020c0550076008c0718225043e104409d89351c6637442e3807a8077008c01d83f7008201fc04a80991fbe20ba04cc02300760fdc020807f012a03147194095836e102c480841d0a8101fe011803b07ee010400880e9221e3622020c03b0132010441780e316ae38bc6868023224e1c3c0c48011079209aa020c099007632547178d0d09ee038c4528b571c2a010400f802307aa29d4893879d0e0e1c240d480fb024a1aec35e86b9022a025403f807902d1026601d84111c66026401a80c59c0e105c716407b81c62d5c7178d0d224e1c2435e87070d7613dc452802307aa29d470a832f0f3a459489087ab022a182c30785850a92153c0b7403b8076325403d81f7006a0266162802280f700ec64a80558046108c50a8e330212006481a403b81c62d5c0958de500f6008c68680991c0e40740f480c51c66093c0718d0d203a07a40118b571c62015401d8a991ba1031629084210ba204347a4850703963f140944099883e0334434407b81c62d5c093812500460f5453a8e2f1a1a01ec0f186eb1c2a449c3ce87070d76441c8b290db01321e243c586e3027e036406241f781c60b720f1c023088a038c16e807d883e11ca03dc7510e1a008c0718b571a1a01ec71984210ba201f428791271c5e44d42a085ed002206dc20e890080fb435c703407b9a1a1d4438680e316ae007c05b88a503d208248468e068047038c03d80231c6610ac1fb82dd00f6008c719842f085609ec64a402380f6038c0118d0d00fa10b464a80b703ce229410481e880fb008c71485c500f6038c1fb82dd00fa38b207bc56f1f5101f60718b571a1a080c6f28e07004201f451881e9049e38c2011ce290b8a01ec1fb87070e1a1df4011842d192a38b406e914907b6387c21f839b17f2078c71840238e1e1d4c03d83f701c62d5c7038023211901ee71480f71c6607dc64a807b0e0e1df4199407b83ee325468680f71c66038c05b81e7114a07a4104807a83ef038c5ab8d0d03ee38bc89381f71c5e03dc7198e2901c62d5c383870f0ea6) (ReplayFast.packedGroup 6 0x30a033c26700a9019620f844503d100de03280370115019603d91f9005e00dc06684a71ffe149c00e808904a604341478ef305360b8a01bc03720420194044802f033d019600e8fe923da19fc06480cd00ce049c162908f237247e405089d0806f019409b8573202a00dc33290530d5e044400e850b03ce16b486f8411031601a485084731f22131404f882d07c501a63328111003a079c1fb85e905c6055c24582ad014607bc06a8d8704b237d45298df280cb217c01b404ba3da402480391e5114e11cc34083f30e361c1201bc037026e14348cb804b00ca094c82d81370651019682d8137037247b4216814c809700dc09b919b20b613ac286927f0736159c921804b01a2019446591c100e1019601b850d06ce004482d9243026e466c275806523820fcc0c34065806e416c09b85670736143493f84eb2336012c0688fb3035e0ca40b7883f1016114a025d05b248606e40bc8173114e0c1410a871b030e232a01bd05b05c601a401b804b00ca490c476404b806e012c04080770242007403485670d5e414c2bd880d0e4619a408481d521ba02ec0c8837b119500de02580770c0e01a42b38305006e1abc829865d0f4e05f201bc01d0972012c03b812100d20c8419481b914e600dc453912b212649a4059406581a2427c3ca404b803a01dc047803100d2079c025872d19760212025d243009640d468c88791c25012e090860720a615ec2b990df0cba012c18f84ed0316166414e85df06060f44032408f8a0a15840f186f70d5e081a042d24300ee007403480310e5a23b2018c4e903aa00c2040c0690b5a47b442880d1021222c203bc069248625044998301128501a682d806917ae13ac03b808110a20b8c1908329073e11ac495814703724024080810321c612f433f868311a627448c0808505ea0bf2040d05b00d201dc19481b9029901de03484eb0102023c82d924317ae0974068907d00ed023e82d801d03724024081891b027a0b8c34087ff0281020603484eb20b600740f38567010203e406892430efd020621d813f01e20394040406980d2023c1829053015201944778f2d2152421428a40a9811e197403486af05c615ec2b9827120a60c7c18290df03160a3c14e85910a29023e25287fd24fa15ec39686330c72155c00e83a1045e08aa034d0150af201a2045c0031102008203bc2850efd0076174905b003901d644188951f5a223a038c36901d1007600e807a80db180c44d401d803a02a403886b51fb20e4408d8841003a0cdc0d08565015201c435a811b073615dc2b88579003a000c85d806d05ca01d41cc801311fa16f203acbeb011d01c61c8811b108206841cd801d000601c42b2825305ca01dc03a4071834202a4038808501163f8a038c391023621040ee8071034202a42b8801d073207840e883e5131e11d4173917703b607ea0e8c01d0152068408d8391108215c40e8839883c315c41cc83df03a3122413781d083bb11dc03f82e883b325a44b541d1866e0e4403882e508c609540ec867a834300741c8811b10820cdc50c80a90f2615dc17486b500fe0b9402982bd038d046e00e80a90b1a40a417440a98722220200ec54100060a64002882706b2020c0e8847508ee0ba405482fb003a0e6c08d882a82ab16342de40bb905a18e40684077866e0adc321810c80eb007424983370ab20ffc3dd8ef100ea004c0428a3b03ba1b443fa82b7017612c40aa828e803b15042d98505045a0084297801d0106197403b416587de21020a8c32903e505364f7817282931a54451407f82a21ad400280230aee3f643c9814d0af2134403f81490aca023e0028165011e45dc27d8429076105261cf807f82a2053401180890d6a00142de84d10aee014c2748fd90f2615c40a48f2d00fe1c7a0a4c149020e0cdc221880f0b7e19da0a4c21f050e05240d041b38dee06960f1849e8343474c410415189a201a6001802101122202011c0230af2069487686b10cba0544393402383c201a426d80230b1a0cb2011c4db0342078403481b324fe15f42ac80230b5e092403541e197ae001435a858b000608ec3da406989b613440d0825d000601a40108aa5094e1ad43c98fd91e5a01fc4324069873e000c12e81a103660e6c2ac857d0036475c37a8f2d03161ed403489d08367142c282872683532a9403d41a183c2068435a82a683430d4406f84b90ac5042e001810a83330eac1c2412f910204ba0b0c00909f1041e083802081ff06a478b408382c2047c2d981d101fe094c04185650012000c01081a100360e7c7ef8467033206ca0d0c00920820ba20b0c005023d03fe07f858f00121ad44fe88270fe103fe00482e881c3196c116401d834207bc00e84110af207e200ec0e11c0207dc6eb801d1c1e391c64e841901b605844f040e183ee375c00e8e0f1c8e199484d910d0ba20fdc71c80e103f2104464e802d03fa1d5437788eb01fd07f61ad8e0e83f3426c2e685d103de142c7209201076245da0fbc50b03de15e479041ef89f2244411341b781ba11ec5278314803b00740d081b70cca089a0dbc39b1c4a418c64e8c010a1608442c18e38834306dc1758608803b391c0f18e19004206845ae850b1faa0e6c29d8e23003a2ffa01dd0fd0075029646a80a483d7060c41541e986ee0de427481ee83c7147c12e41d18a3a09720e5c4750d39))) (q (q (ReplayFast.packedGroup 6 0x18546678cc719ae171423d83d7070a10fc1d58055197d00e60218007004a049c28691831f660fdc022839b0002011c03c8033001e02dc38786ed0db200e40328929016a015a032ced10c2a39ea01cc0b70e0e009c00780a701ba1ae401c806b005e09046dd86151b950096093850d23063ecc1fb80450736000402380f5004a3b242c18ec0804b049c28691831f660fdc022839b0002011c00380250496104a012c12701ea009c03c839b0a1a3ecc00083f72306003c0128ed31cfa3b540af89d70e0e1c3c3ab86d90f3245aa012c12701ea01e41cd850d1f6600041fb800f004a3b6474489d70e0e1d5c3be838909ba0f72012c1270b0603d2003c045024e14348c18fb307ee0e6c0008047000e35f407a85831add001e03c839b0a1a3ecc00083f72306049c0128c7f18f231ec64085c508f601943b487650f061d640ba83d7000e10fc02a87b718e901960938c7f0a1a460c63d847b18f20e1488d83ab18d631d40178182804b0e6c000800f004a35e430a8d2c80ab1d840c14025804a01e42868fb307ee460c1cd800f02be01546938d2905c206dc06e817f149e1e04369876701260f141c240558736143400091830b0618546b54047801e011c2c48bb4808f003c0238c6101ea307c62b8c6508f6037427b89d7113e1c1c0ae87570efa015488d919517da242c017855b05e63cb41194047801e011c5d586150391011e0078219008e185462f4047814e185462a40018002067412840458a1a460c093839b008a31146218bbd187e029c5d040458a1a3ecc1fb9183024e0e6c0078045008e09440004047808e019403481c90c2a3302034c0691cd2185475c4069814e023c30a8e6480cb03d475d8ebd11ee3ada023cd251ab218546ab4045805e0114120892e808b31dc6aa8d51004a057c06e80e280870e6c03780a3008e010c1be804500ca09045a140659dba14040e087070eae01941208b4702be106c2c191cf168a03cc59f4065961e2c043d28553075245040328b0c808b028c023806f00860df41cd804500ca02ac0018b5d1606160c5ac40458ab600bc1cd850d151a0ef42be8245026e04ba021c04700de028402380a300de010c054841b04962d72021c0a31dba011c28081c10e0e1d5c037839b00d202ac03c8043161e2c345858b0708f60662021c0790a02070438786ed0e0e1d5c00780d901662db44ff8b7717022e141d580dd1e4e04a41c386b90086056c30686110a9a01140b840b38b06033a055cb7d1612029c5bd406981463b74023850103821c3c36c86ed00de0e6c22d841f00d22df458480bf125101a6007806904962d4a034c07907aa3b7428081c10e1e1bb4383875700d22db44ff8b0f170203641d58387070a15342a784810e7a1834308811c80d301a4054c24b160501a603c8edd0a02070438787990db21bb4383875702be24a48e7800300d21be423c8385095612a432680c680d32d9403483ab030a2532023c0a31dba003c037839b163e2bfc5968b2700f2057c2c1841b1646107c0548b29221e00348818b1d008e148412e40479622011c8a280db162e1be47fe82348153003c30a8b188147143408c40a184962d8a037c50d02322bdc037841f23322bf40078ae915ee01bc20f8adf08360e6c5778af1001a185457c910315da0eac36383b91299027e0078224811f3af466080a71d69021e0928496810b1dd412f40818082141c0e186090b5a146c040851f0a3a02748bb8085001e0712040c081011e021c085408f91ba0332043c0850a0e070c30488871faa003c02086af09a2411c78982e3031a437409b8670810b02e4283800905d20d2c07080c4808301040b08087023d020e0cd813a8083051404280410a0e1504490840b04c6020a042c0410a0e10ac2a089210103021c041407182324802037cadf15e62bf40538ae080d32b9c59f8241162d00de05788a701562302007c00f00dd00762b2839e80270e6c7c6855b1519003e01b858d003a0024814800f109a0b8a007c0370036004c0079093002e163400e800920521bd4787806900320b8c038847502f200c40df898e80e300dc00d800f0026005c84991e9003a00242bb8f0f00d2006409a811680a3000c0a440178ab615948d383ee801f00dc00e80090b1a16f48148017001e42a41718051032d005e01b801d032e00242c685bd2052004c0b4801721520b8c028c2b70a22094a009c037003a004c0cb81d7039e074c037858d00a101be01b8069205601260018076802700dc00e8213009e01a400485710aee40ac009806f04f212fc23b864108e9004e0098049006e00741098f150ae208c42bb804f00120b7c3a29223097e0a74086825280df01fc1714069806e15e400e80370012006c2ce81e700d201bc19480d1000637cc7008bf3005220843de807080df00dc00e806f0d6a0cb40d1858d00ef030c010406f806e0074037809f00d200242ce80210982079c82d80d1065237cc7008bf3005213d43de83ed00e3361c10981f280d300dc00e80090f261bd400d850d00d21acc03781df00a6121482d84cb033e0604117800f00263cb41b383c9032e107c77185de80d300dc00e80090f2601a42868037003600cc07d807f08ea01ac8c1895c80d3000c01b85710736007400486f5032e01a429590bb131e16341de8a8d205201440df825280d300dc010839b1352) (ReplayFast.packedGroup 6 0x15e400b838d0185005e00080030036167424b801700f100960688003017a024403a40178e162ffc723862f1c31004e0048792802301ec0008579073626a401780090036003c112805706122102004c5770036003c0048041001600447d881f1021e010a008c0090aee003c490400d862226fa000c0010012009a000c0310016004c00b8579001e42ec165803f2332466c00680110dba0002009c1e30026002c00b85790036003c01a842d21760b2c00088fb00ae134c420802503e900c600b8013001e00c40058859085600d685d803e8063004c0208027802e003c0f240178026006c007858d002e013c005909303ce009c295893505de00bc196898f0062174c798891d0006091a018c013002e002c004801b004e3c3c23b802f126a013c849843a805f002c0f3805d00d5009e00b800b0012009a00bc0170012027a00bc1e30b1a15e4009845b0036003c787801712c200fc19b850d02320e6c3c9902907de066c45385e5123a1ea43f940178026003c07580ad210a112c1b98efb05920a3484040138036003c46d801305de00d2009c00f00260b2c002884d002e00bc0188f251e620cd42ee804909da15641f7819520720aa2024c00f0b1a035c3568005109a005c37a85c10a160cec85b876e802700bc00785c1000a006c2ce80350a56016485d912307523c3c058801307de0124001891d00422d343d48ddf02a637b2024c00f009500be01b8049009e001400d800f133a0cb401a852b05de42ec0178f0f1e4a238c1cd804ba12610d434a80728093001404f40378016003c2984035801e001410e402f8a5642ec2c6844f098e00bc359898f07c21744028402f835a42ea011cde11bda08e46ef40078a1a001c09b83fd073606cc00381370736143400780231f66089413288988047001c09b83fd073615cc011802f0306001c09b83fd0736027c00788990fca23ea017c41f0a1a020c1dd4023800e04dc1b2839b07fa1434011849f04d20ee408982b507d2039a011c1830a1a001c09b857307fa0e6c1de8023001e05b2011c52b1152208c1774007806a001c011839b0a1a416c19480fb009200ba01ac5db0736094400385db0a1a0454011800f00d20a9c0364007806a176c8cd800100460e6c286927f16be465c83b8007092e025411f40358a1a466c000814b0a1a3ecc8cd802f20b614347d980230736003c1918ffd054e003c15083cd096a126474440238736143493f8023006a176c92291ed037204640a64035806e1c6a011cbd709d614345af927f0736466c1b388a7001a004438d804b0bb5001e1cd850d24fe13ac011800706ca176c47f81430e35001e1cd850d004649fc2ed871b114e00d483080068047008c2ed84eb0a1a0e6c0d240238a1a0e6c0038bd724fe003c01183650bb6021c6c883c706ea47a4112806e804714345af927f0736008c1e7907701dd008e8cc800f0066083c1128898800f008c003850d001e466c08c80cb0736012444080c3000a26a412888e302d9012608c803500e247b426684cb1b822944082818f0d020be44864023800e1434007807b0232032c1cd834300362a942d285af11c61a3c34182c7135e189434e40078736000c01080010046003c0038579011240844d7850d154a16942d785f7102e019c222869c804700042bc8023001e001c02481371102093419e404980320002011c001026e15e4155808a8003008c00780010d660d5c0248057201203ec0c94057801e0d5c359900901a20ca407d8317117901260078357001240ac01dc0d106520f3443a4001801e008c28685710736000400180210186018454689a907de0dcc129819508721a4a000c023009200ec1cd85710036003c003850d13520ef41f7819b02ce448c0c1800f044223ec087800080770e6c2b8801b001e001c28680050e42030c2c689a9077a0fbc0bb80c116d602bc0b3816b0306088446d402fa0b6003c0bc886d01a2058c582812b04b1008e1cd850d09d6465c011827d0352416c0318252804b232446284951185008e286919716be008c012905b110214348cb8a08804b47d417e879502f21452011c50d232e49fc1cd871b032a229c442832704a5001e00780070036008c1ab807f21fa010401d83090006041a011c0070036003c011800500ae001400785628047008c3328007001e43f4020803b06120e6c00180210652006c81588a702c9008e00381790af2003c2e0801b004643f4020803b061220140ac81f28047003c2e080fb01bd001e00780850856008c0518179001e00bc042842b01420e6c21283f70152009426684cb0126062c33f8006815305e444080d106e1028e52480a1010a10ac088807f23e9024e1cd8085084a003c04982d500061d8a050c085085600bc2d6808a8127003c0b08224810b00bc6da8137011500be286802f1f660332017c42b0686003c0178665003204c44d780850d3900be01782530856003c0118062811f06d403340798ff620cc42180ff107901b644c849700d901be0fa820f113101ae87e800080d3003c1144067a2ee072a032c00f0e55018e031832880ab06245c740478d7643ba022c5091fa9001e17f80068073003c1d34027801e0872012c4cb099a1a0433a40078646019a000c39b0a1a003c02181271f66460c1fb80450002011c03c8007004e009428080390392070438387570efa)) (q (ReplayFast.packedGroup 5 0x4c02a82f10ad238ec20f80250836017c72840258012015468b82f100162d8464f91cf005e376454c821e802700140058c9f00122d840408e51025a390c2a081e7016e1c1c38786bb0dda002c04c8045010239440198c9e801737bc64f800902562d82004cc9f0016004c72180251c9a002430c8dee8013327c68b802b11de364c00580131c86009472680270012386c0f38f33008e1c1a013c00b03ce00b2012c1e70062345c4878e108027004c01880248027002c0f38c9f1c9a345c01580130eaa1c447994013993e345c00581e70026002401390fd1ca202dc383870f0d761bb402680339c36364c797843f00fa300c7248a951c7500b6437805b1c2100960058d1703ce21e470840139c22327c0168f2b1ca20104726813306b9001600280128047008c0198f030069005e2d68010800301ec0078025002200ec01c800d000217c41fb80168077004401d80010072003400bc5f712921a8400d894b128224cc35491c108d60cac3a1873f128a250c3ea801680770fdc001800f206a17dc6f84039800200e403d402586ae0042010c00100d1003600885ad0022134400791ed00060032003c007004100460008003004a0082003c011000d00e60088dc0806f004405240158022005201ac01103d500c600881cc805f0044434402980220932013c01123d10096008888080470044796401b8022208200bc6270bf2025c79c40098012060a009c00b0002006c087808c80230334004c009001e00447b581388023002400789070012002c1098003004206f42539085031e0044832821b0309004601c8008801b17dc12d4009801206ec001802106ae14f2004c5f702f61322003c001000d00160d88001801e0024002807b0f260034000858d1e1e027404789a90b7a1ab41c090290036159c1c68003092e01e40128bfe801b00249008009001e001403d80010036159c1fe89bf00fe000c3da87e3001a178400887e122ee019c0da8ac101da048c10540118022079c00d807b00060024002800f0f6a17841fe807f001a1f8c4df869b000216742b381d905a60c2c3a087bf0ca2189c3148eb310623ff41cd8016802300dc004c00900f6006c00780130022009c1ab86b502aa008a013c00f0af200ea011c0651081004600880090002000c2ce800f036a019400b401380120044009800f03ce0004001859d036a005e5f88ddf0052008a009c0090aee004c35990310316005c37a8053091a3d1c1f58472802f004c008839f070200048638579001e0d5c0688003003612bc03c8f2d02a1004e00985770002003c0138faf002e475c0c681c6804f0cb400bc01100f60e7c1c081e70012) (ReplayFast.packedGroup 4 0xc00380008007000c0048007129615ac0024007800e002c22d85ac801726bc003c0070032002c006800f08d6000c80a84d7126617840d58942801b003400c810901fa000c5cb400b801a000c5fe84770032003c00585e91e3601040a784210bd217ac1fb800d0006001c0048bff172e1db46008bf517f60d8427880dd0e960d4c069877d17e6198401e865b17de172c14b919505ae2fdc00f8bf08017003c1fb800d000e006432380031f462ffc6028011052a107c5d9871917f611d400580a700461fd2008c00d0006001c336830500320e9403b838d245e251a007c00d00062ff2006c0190051001e0038017001a1994008800f06ae0064001846704be08da006c0150042006a003c0110d5e000c267818f0032001c339800d007225042bd801d0026005400d401d8006003401c80070022003c1ab801921be11ac0c5843b034e470400e8191051e094a00fc90710263e747c1820510fd006e0078309044a22f2002c0051291004e002837e80170014015852d06d500260058b61001200dc08f400b8136006a004c0050016007c7268d17002602047288e1100122d8464f84d503ce07b46c9812d0fbe03dc6ec401f801214bc4398d17002604cc0048e11193e1f3c3aa871116c2007c7994013993e00245b0812d1c863924601815f1a2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27161 : (runProg 6 (evenMask 217) (s27161,get4 s27161 0) p27161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h70 h76 h82 h88 h90 h100 h102 h104 h110 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u60 := (R (R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100) u124 124)
  have good : Claims4 f s27161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4765,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z983,(R Z6015 u110 110),Z983,Z983⟩,⟨Z2141,(R (R Z6956 u70 70) u88 88),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z7519 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z213 1),Z5135,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,(R Z6391 u88 88),Z1192,Z1192⟩,⟨Z2318,(R Z7050 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3249 127),Z7679,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z492,(R (R Z5428 u26 26) u90 90),Z492,Z492⟩,⟨Z1497,Z6733,Z1497,Z1497⟩,⟨(R u49 Z2550 49),(R Z7200 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3464⟩,⟨⟨(R u15 Z731 15),(R (R Z5709 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R (R Z6865 u104 104) u110 110),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z7292 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1020 u82 82),(R (R Z6087 u70 70) u110 110),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2165,(R Z6982 u70 70),Z2165,Z2165⟩,⟨Z3124,(R Z7541 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z328 79),Z5177,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,Z6559,Z1280,Z1280⟩,⟨Z2361,(R Z7094 u88 88),Z2361,Z2361⟩,⟨(R u63 (R u60 Z3269 60) 63),(R (R Z7750 u104 104) u110 110),(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5514 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z6757 u82 82) u104 104),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2624 113),(R Z7227 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3538⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5765 u36 36) u100 100),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z6893 u70 70),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨Z2865,Z7395,Z2865,Z2865⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4865 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1082 22),(R (R Z6179 u82 82) u88 88),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2191,(R Z7011 u70 70),Z2191,Z2191⟩,⟨(R u127 Z3165 127),(R Z7558 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z372,(R (R Z5229 u26 26) u90 90),Z372,Z372⟩,⟨Z1382,(R Z6659 u110 110),Z1382,Z1382⟩,⟨Z2454,Z7149,Z2454,Z2454⟩,⟨Z3323,(R Z7822 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1628,Z6783,Z1628,Z1628⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7244 u82 82) u110 110),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3615⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z5818,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2029,(R (R Z6911 u70 70) u82 82),Z2029,Z2029⟩,⟨Z2912,Z7439,Z2912,Z2912⟩,Z3823⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5088 u26 26) u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1148,Z6291,Z1148,Z1148⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z7033 u70 70) u110 110),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3216,Z7654,Z3216,Z3216⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5273 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z6714 u70 70) u82 82),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),(R Z7177 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3394⟩,⟨⟨Z690,(R (R Z5581 u26 26) u90 90),Z690,Z690⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6804 u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z7275 u82 82) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3651⟩,⟨⟨(R Z966 u81 81),Z5853,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2112,(R Z6937 u70 70),Z2112,Z2112⟩,⟨Z2965,(R Z7503 u88 88),Z2965,Z2965⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4774 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z987,(R Z6031 u70 70),Z987,Z987⟩,⟨Z2145,(R Z6966 u70 70),Z2145,Z2145⟩,⟨(R Z3068 u124 124),(R Z7525 u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z5145,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1196 22),Z6439,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R Z2342 u110 110),(R Z7082 u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3253 127),(R Z7684 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5454 u36 36) u100 100),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1503,Z6740,Z1503,Z1503⟩,⟨(R u113 Z2570 113),(R (R Z7205 u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3489⟩,⟨⟨(R u15 Z741 15),(R (R Z5713 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6875,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u127 Z2834 127),(R Z7311 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4822 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R Z6103 u82 82),Z1063,Z1063⟩,⟨Z2172,(R Z6986 u70 70),Z2172,Z2172⟩,⟨(R u63 Z3128 63),(R (R Z7546 u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),Z5187,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6579,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2370 u38 38),Z7112,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3273 63),(R Z7759 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u12 Z578 12),(R (R Z5520 u26 26) u90 90),(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6761 u82 82),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2635 113),(R Z7232 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5770 u36 36) u100 100),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1977,(R (R Z6897 u70 70) u110 110),Z1977,Z1977⟩,⟨Z2878,(R Z7401 u88 88),Z2878,Z2878⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4882,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1087 22),(R Z6195 u82 82),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2223,(R (R (R Z7018 u70 70) u104 104) u110 110),Z2223,Z2223⟩,⟨Z3182,(R (R Z7562 u88 88) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z5234 u26 26) u90 90),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1390,(R Z6675 u110 110),Z1390,Z1390⟩,⟨Z2479,(R Z7157 u104 104),Z2479,Z2479⟩,⟨Z3328,(R (R Z7829 u104 104) u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1644,Z6791,Z1644,Z1644⟩,⟨(R u49 Z2706 49),(R Z7260 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3620⟩,⟨⟨(R Z941 u17 17),Z5824,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2050,(R (R Z6915 u70 70) u82 82),Z2050,Z2050⟩,⟨(R u49 Z2929 49),Z7482,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3831⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5103 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1168,Z6343,Z1168,Z1168⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z7037 u82 82),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z3226 u110 110),(R Z7663 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u65 Z441 65),Z5289,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z6719 u70 70),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2531 113),(R Z7185 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3415⟩,⟨⟨Z695,(R (R Z5609 u36 36) u100 100),Z695,Z695⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6822 u104 104),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u22 Z2762 22),(R (R Z7279 u82 82) u110 110),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3666⟩,⟨⟨Z971,Z5865,Z971,Z971⟩,⟨Z2119,(R Z6943 u70 70),Z2119,Z2119⟩,⟨Z2997,(R Z7507 u88 88),Z2997,Z2997⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R (R Z6047 u70 70) u88 88),Z995,Z995⟩,⟨Z2150,(R Z6974 u70 70),Z2150,Z2150⟩,⟨(R u60 Z3084 60),(R Z7529 u88 88),(R u60 Z3084 60),(R u60 Z3084 60)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z5153 u36 36) u100 100),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1207,Z6491,Z1207,Z1207⟩,⟨Z2347,(R Z7086 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z7705 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,Z5461,Z512,Z512⟩,⟨(R u22 Z1515 22),(R Z6748 u82 82),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2594,(R (R Z7210 u82 82) u88 88),Z2594,Z2594⟩,Z3496⟩,⟨⟨(R u79 Z745 79),Z5727,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1901 102),(R (R Z6884 u70 70) u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2846 127),(R Z7317 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4839 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6147,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2182,(R Z6990 u70 70),Z2182,Z2182⟩,⟨Z3149,(R (R Z7550 u88 88) u104 104),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5212 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1363,Z6599,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7121 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),Z7782,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5529 u26 26) u90 90),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6767,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u60 Z2665 60),(R Z7236 u82 82),(R u60 Z2665 60),(R u60 Z2665 60)⟩,Z3575⟩,⟨⟨(R u15 Z767 15),(R (R Z5775 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2002,(R (R Z6902 u70 70) u82 82),Z2002,Z2002⟩,⟨Z2886,(R Z7406 u88 88),Z2886,Z2886⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4900,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1091 22),(R Z6214 u82 82),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2236,(R Z7022 u70 70),Z2236,Z2236⟩,⟨Z3199,(R Z7566 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5261,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u12 Z1400 12),Z6687,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2505 u104 104),Z7162,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3359,(R Z7837 u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5562 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1654 u88 88),(R Z6796 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2718 49),(R Z7266 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3637⟩,⟨⟨Z950,Z5829,Z950,Z950⟩,⟨(R Z2054 u38 38),(R Z6921 u70 70),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z7494 u88 88) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5108 u26 26) u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R Z6367 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7041 u82 82),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u63 Z3232 63),(R (R Z7669 u104 104) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5418 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R (R Z6724 u70 70) u104 104),Z1471,Z1471⟩,⟨(R u49 Z2542 49),(R Z7190 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3432⟩,⟨⟨Z709,Z5655,Z709,Z709⟩,⟨(R Z1791 u33 33),(R Z6832 u104 104),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u102 Z2782 102),(R (R Z7283 u82 82) u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3689⟩,⟨⟨Z975,Z5959,Z975,Z975⟩,⟨(R Z2133 u97 97),(R (R Z6947 u70 70) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3014 u90 90) u124 124),(R Z7511 u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4810,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1016,(R Z6079 u70 70),Z1016,Z1016⟩,⟨Z2154,(R (R Z6978 u70 70) u110 110),Z2154,Z2154⟩,⟨(R u60 Z3091 60),(R (R Z7535 u88 88) u110 110),(R u60 Z3091 60),(R u60 Z3091 60)⟩⟩,⟨⟨(R u15 Z309 15),Z5168,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6539,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2354,(R Z7090 u88 88),Z2354,Z2354⟩,⟨Z3264,(R Z7723 u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5470 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1530,(R Z6752 u82 82),Z1530,Z1530⟩,⟨(R u49 Z2610 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3505⟩,⟨⟨(R u79 Z750 79),(R (R Z5761 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1923 u97 97),(R Z6888 u70 70),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u127 Z2852 127),(R Z7336 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3747⟩⟩,⟨⟨⟨Z88,(R (R Z4861 u36 36) u100 100),Z88,Z88⟩,⟨(R u22 Z1078 22),Z6163,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2186,(R Z7004 u70 70),Z2186,Z2186⟩,⟨(R u127 Z3154 127),(R Z7554 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z365,(R (R Z5223 u26 26) u90 90),Z365,Z365⟩,⟨Z1370,Z6619,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7132,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z7812 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5538 u26 26) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6776,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z7240 u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3593⟩,⟨⟨(R u79 Z788 79),(R (R Z5780 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2024 u104 104),(R (R Z6907 u70 70) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7410 u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5062,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1095 22),(R Z6223 u82 82),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2241,(R (R Z7027 u70 70) u110 110),Z2241,Z2241⟩,⟨Z3208,Z7642,Z3208,Z3208⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5269 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u12 Z1411 12),Z6703,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2514 49),(R Z7169 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,(R Z7850 u110 110),Z3378,Z3378⟩⟩,⟨⟨Z680,(R (R Z5571 u26 26) u90 90),Z680,Z680⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z6800 u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2732 113),(R Z7271 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3644⟩,⟨⟨Z960,Z5843,Z960,Z960⟩,⟨(R Z2105 u33 33),(R (R Z6932 u70 70) u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2955 113),(R Z7499 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5114 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1184 22),(R Z6379 u88 88),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2295,(R (R Z7046 u82 82) u104 104),Z2295,Z2295⟩,⟨(R u63 Z3242 63),Z7673,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z5423 u26 26) u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1481,(R Z6728 u70 70),Z1481,Z1481⟩,⟨(R u49 Z2546 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3456⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R (R Z5664 u36 36) u100 100),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6856 u104 104),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u102 Z2793 102),(R (R Z7287 u82 82) u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3694⟩,⟨⟨Z979,Z5995,Z979,Z979⟩,⟨Z2137,(R (R (R Z6952 u70 70) u88 88) u104 104),Z2137,Z2137⟩,⟨(R u63 (R u60 Z3024 60) 63),(R (R Z7515 u88 88) u104 104),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4769,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z984,Z6019,Z984,Z984⟩,⟨Z2142,(R (R Z6957 u70 70) u88 88),Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z7520 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5138 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1193 22),(R Z6394 u88 88),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2319,(R Z7051 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3250 127),Z7680,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z503,(R (R Z5430 u26 26) u90 90),Z503,Z503⟩,⟨Z1499,(R Z6734 u88 88),Z1499,Z1499⟩,⟨(R u49 Z2551 49),(R (R Z7202 u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3465⟩,⟨⟨(R u15 Z734 15),(R (R Z5710 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6866 u104 104),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u63 Z2815 63),(R Z7293 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4818 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1021 u88 88),(R Z6091 u70 70),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2166,(R Z6983 u70 70),Z2166,Z2166⟩,⟨(R u63 Z3125 63),(R (R Z7542 u88 88) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z331 79),Z5178,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6563,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2364,Z7107,Z2364,Z2364⟩,⟨(R u63 (R u60 Z3270 60) 63),Z7754,(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5516 u26 26) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1549 u90 90),(R Z6758 u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2632 113),(R Z7229 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3542⟩,⟨⟨(R u15 Z760 15),(R (R Z5767 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R Z6894 u70 70) u104 104),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,⟨Z2871,(R Z7398 u88 88),Z2871,Z2871⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4867 u36 36) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1083 22),(R Z6186 u82 82),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2212,(R (R Z7012 u70 70) u110 110),Z2212,Z2212⟩,⟨(R u127 Z3166 127),(R Z7559 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z374,(R (R Z5230 u26 26) u90 90),Z374,Z374⟩,⟨Z1387,Z6663,Z1387,Z1387⟩,⟨Z2465,(R Z7152 u104 104),Z2465,Z2465⟩,⟨Z3324,(R Z7824 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,Z6785,Z1629,Z1629⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z7245 u82 82),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3616⟩,⟨⟨Z917,Z5819,Z917,Z917⟩,⟨Z2038,(R (R Z6912 u70 70) u82 82),Z2038,Z2038⟩,⟨(R u49 Z2917 49),(R Z7440 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3826⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5092 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1153,(R Z6294 u88 88),Z1153,Z1153⟩,⟨(R u60 Z2254 60),(R Z7034 u70 70),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3218,(R Z7660 u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5274 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z6716 u70 70),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2526 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨Z691,(R (R Z5585 u26 26) u90 90),Z691,Z691⟩,⟨(R u102 Z1755 102),(R Z6805 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2744 113),(R (R Z7276 u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3661⟩,⟨⟨(R Z967 u81 81),Z5854,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2113,(R (R Z6939 u70 70) u104 104),Z2113,Z2113⟩,⟨(R u60 Z2976 60),(R Z7504 u88 88),(R u60 Z2976 60),(R u60 Z2976 60)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4776,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z988,(R Z6042 u70 70),Z988,Z988⟩,⟨Z2146,(R Z6971 u70 70),Z2146,Z2146⟩,⟨(R u60 Z3073 60),(R Z7526 u88 88),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5149 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1197 22),Z6443,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2343 u110 110),(R Z7083 u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3254 127),Z7687,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5457,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1504,(R Z6741 u104 104),Z1504,Z1504⟩,⟨(R u113 Z2572 113),(R (R Z7207 u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3491⟩,⟨⟨(R u79 Z742 79),(R (R Z5714 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1897 u33 33),(R Z6878 u110 110),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2837 127),(R (R Z7313 u88 88) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4825 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R Z6115 u88 88),Z1064,Z1064⟩,⟨Z2176,(R Z6987 u70 70),Z2176,Z2176⟩,⟨(R u63 Z3137 63),(R (R Z7547 u88 88) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z341 79),Z5189,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1287 u81 81),(R Z6587 u110 110),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2373 u38 38),Z7113,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3274 63),Z7762,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5521 u26 26) u90 90),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6762 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R Z7233 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3560⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5771 u36 36) u100 100),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1978,(R Z6898 u70 70),Z1978,Z1978⟩,⟨Z2880,(R Z7403 u88 88),Z2880,Z2880⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1088 22),(R Z6199 u82 82),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2224,(R (R Z7019 u70 70) u104 104),Z2224,Z2224⟩,⟨Z3188,(R (R Z7563 u88 88) u110 110),Z3188,Z3188⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5237 u36 36) u100 100),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1392,Z6679,Z1392,Z1392⟩,⟨(R (R Z2501 u104 104) u110 110),Z7158,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3351,(R Z7831 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1645,(R Z6793 u88 88),Z1645,Z1645⟩,⟨(R u49 Z2707 49),(R (R Z7261 u82 82) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3632⟩,⟨⟨(R Z943 u17 17),Z5825,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6916 u70 70) u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),(R Z7483 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5104 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1171,(R Z6353 u88 88),Z1171,Z1171⟩,⟨Z2269,(R Z7038 u82 82),Z2269,Z2269⟩,⟨(R Z3227 u110 110),Z7666,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u65 Z446 65),Z5293,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z6720 u70 70),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z7186 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨Z696,(R (R Z5613 u36 36) u100 100),Z696,Z696⟩,⟨(R (R Z1787 u33 33) u36 36),Z6824,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u22 Z2768 22),(R Z7280 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3668⟩,⟨⟨Z972,Z5870,Z972,Z972⟩,⟨Z2121,(R Z6944 u70 70),Z2121,Z2121⟩,⟨Z3008,(R (R Z7508 u88 88) u110 110),Z3008,Z3008⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4799 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R Z6063 u70 70),Z1004,Z1004⟩,⟨Z2151,(R (R Z6975 u70 70) u104 104),Z2151,Z2151⟩,⟨(R u60 Z3085 60),(R Z7530 u88 88),(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5154 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1235,Z6523,Z1235,Z1235⟩,⟨Z2349,(R Z7087 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3260 127),(R Z7712 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5463,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1516,(R Z6749 u82 82),Z1516,Z1516⟩,⟨(R u49 Z2595 49),(R (R (R Z7211 u82 82) u88 88) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3498⟩,⟨⟨(R u79 Z747 79),Z5729,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1905 102),(R Z6885 u70 70),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2847 127),(R Z7318 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4849 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6151,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2183 u110 110),(R Z6991 u70 70),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u127 Z3151 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z349,Z5215,Z349,Z349⟩,⟨Z1364,Z6607,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7123,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7787 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u12 Z587 12),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6772 u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),(R Z7237 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3578⟩,⟨⟨(R u15 Z768 15),(R (R Z5776 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,(R (R (R Z6903 u70 70) u82 82) u88 88),Z2015,Z2015⟩,⟨Z2896,(R (R Z7407 u88 88) u110 110),Z2896,Z2896⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4902,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1092 22),(R Z6215 u82 82),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2237,(R (R Z7023 u70 70) u110 110),Z2237,Z2237⟩,⟨Z3200,Z7638,Z3200,Z3200⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z5264,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u60 Z1401 60),(R Z6691 u110 110),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u49 Z2509 49),(R Z7163 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3372,(R Z7839 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5563 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1655,(R Z6797 u88 88),Z1655,Z1655⟩,⟨(R u49 Z2719 49),(R Z7267 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3639⟩,⟨⟨Z951,Z5834,Z951,Z951⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6927 u70 70),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),(R Z7496 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5110 u26 26) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R Z6371 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z7042 u82 82),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3235 63),(R Z7670 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5419 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,(R Z6725 u70 70),Z1478,Z1478⟩,⟨(R u49 Z2543 49),(R Z7191 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3434⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5659,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1808,(R Z6835 u110 110),Z1808,Z1808⟩,⟨(R u102 Z2787 102),(R Z7284 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3690⟩,⟨⟨Z976,(R Z5963 u82 82),Z976,Z976⟩,⟨(R Z2134 u97 97),(R (R Z6948 u70 70) u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z7512 u88 88),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4813 u26 26) u90 90),Z35,Z35⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6082 u70 70),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2155,(R Z6979 u70 70),Z2155,Z2155⟩,⟨(R u60 Z3093 60),(R Z7537 u88 88),(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩,⟨⟨(R u15 Z315 15),Z5169,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1273,Z6547,Z1273,Z1273⟩,⟨Z2355,(R (R Z7091 u88 88) u110 110),Z2355,Z2355⟩,⟨(R u63 (R u60 Z3265 60) 63),Z7724,(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5472 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1536,(R Z6753 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2621 113),(R Z7215 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3506⟩,⟨⟨(R u79 Z751 79),(R (R Z5762 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1956 102),(R Z6889 u70 70),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2855,Z7338,Z2855,Z2855⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4862 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1079 22),Z6167,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2187 u110 110),(R Z7007 u70 70),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3162 127),(R Z7555 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z366,(R (R Z5224 u26 26) u90 90),Z366,Z366⟩,⟨Z1371,Z6623,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7133 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7814 u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5539 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,Z6777,Z1606,Z1606⟩,⟨(R Z2695 u124 124),(R (R Z7241 u82 82) u104 104),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3595⟩,⟨⟨(R u79 Z792 79),(R (R Z5782 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2025 u104 104),(R (R Z6908 u70 70) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7430 u110 110),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3810⟩⟩,⟨⟨⟨Z139,(R (R Z5063 u36 36) u100 100),Z139,Z139⟩,⟨(R u22 Z1096 22),(R Z6227 u82 82),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2242,(R Z7029 u70 70),Z2242,Z2242⟩,⟨Z3210,Z7647,Z3210,Z3210⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5270 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 (R u12 Z1413 12) 60),Z6707,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,⟨(R u49 Z2515 49),(R Z7173 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380⟩,⟨⟨Z682,(R (R Z5577 u26 26) u90 90),Z682,Z682⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6801 u88 88),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2733 113),(R (R Z7272 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3645⟩,⟨⟨Z961,Z5846,Z961,Z961⟩,⟨(R Z2107 u33 33),(R Z6934 u70 70),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2956 113),(R Z7500 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5128 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1185 22),(R Z6383 u88 88),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2300,(R Z7047 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3244 63),(R Z7674 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z5424 u26 26) u90 90),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1482,(R Z6729 u70 70),Z1482,Z1482⟩,⟨(R u49 Z2547 49),(R Z7197 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3458⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R (R Z5665 u36 36) u100 100),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6857,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u102 Z2796 102),(R (R Z7288 u82 82) u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3696⟩,⟨⟨Z980,Z5999,Z980,Z980⟩,⟨Z2138,(R (R Z6953 u70 70) u88 88),Z2138,Z2138⟩,⟨(R u63 (R u60 Z3025 60) 63),(R Z7516 u88 88),(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩,(R (R Z4758 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4770 u26 26) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z985,Z6023,Z985,Z985⟩,⟨Z2143,(R (R Z6958 u70 70) u88 88),Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R Z7521 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),Z5140,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1194 22),(R Z6395 u88 88),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2338,(R Z7054 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3251 127),Z7681,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5432,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1500,Z6737,Z1500,Z1500⟩,⟨(R u113 Z2568 113),(R (R Z7203 u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3467⟩,⟨⟨(R u15 Z737 15),(R (R Z5711 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6870 u110 110),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u63 Z2820 63),(R Z7308 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4819 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z6095 u70 70),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2170,(R Z6984 u70 70),Z2170,Z2170⟩,⟨(R u63 Z3126 63),(R Z7543 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z334 79),Z5183,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6567,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2367,Z7109,Z2367,Z2367⟩,⟨(R u63 (R u60 Z3271 60) 63),(R Z7755 u110 110),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5517 u26 26) u90 90),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1550 u86 86),(R Z6759 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2633 113),(R Z7230 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3545⟩,⟨⟨(R u15 Z761 15),(R (R Z5768 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R Z6895 u70 70),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨Z2872,(R Z7399 u88 88),Z2872,Z2872⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4876,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1084 22),(R Z6189 u82 82),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2217,(R Z7015 u70 70),Z2217,Z2217⟩,⟨Z3175,(R Z7560 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z377,(R (R Z5231 u26 26) u90 90),Z377,Z377⟩,⟨Z1388,Z6667,Z1388,Z1388⟩,⟨Z2477,(R (R Z7154 u104 104) u110 110),Z2477,Z2477⟩,⟨Z3326,(R Z7826 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1630,Z6787,Z1630,Z1630⟩,⟨Z2700,(R Z7246 u82 82),Z2700,Z2700⟩,Z3618⟩,⟨⟨Z935,Z5820,Z935,Z935⟩,⟨Z2039,(R (R (R Z6913 u70 70) u82 82) u110 110),Z2039,Z2039⟩,⟨(R u49 Z2920 49),Z7459,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3829⟩⟩,⟨⟨⟨Z173,Z5099,Z173,Z173⟩,⟨Z1155,Z6330,Z1155,Z1155⟩,⟨(R u12 Z2255 12),(R Z7035 u70 70),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3221,Z7661,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5276 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R Z6717 u70 70) u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u113 Z2527 113),(R Z7183 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨Z693,(R (R Z5598 u36 36) u100 100),Z693,Z693⟩,⟨(R u102 Z1756 102),(R Z6811 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2745 113),(R (R Z7277 u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3663⟩,⟨⟨(R Z969 u81 81),Z5856,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2115,(R Z6941 u70 70),Z2115,Z2115⟩,⟨(R u60 Z2977 60),(R (R Z7505 u88 88) u104 104),(R u60 Z2977 60),(R u60 Z2977 60)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R Z6043 u70 70),Z989,Z989⟩,⟨Z2147,(R Z6972 u70 70),Z2147,Z2147⟩,⟨(R u60 Z3075 60),(R (R Z7527 u88 88) u110 110),(R u60 Z3075 60),(R u60 Z3075 60)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z5150 u36 36) u100 100),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u22 Z1198 22),Z6447,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2344 u110 110),(R Z7084 u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3256 127),Z7692,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z510 u90 90),Z5459,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u22 Z1508 22),Z6742,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2573 113),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3493⟩,⟨⟨(R u79 Z743 79),(R (R Z5716 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1899 102),(R Z6880 u110 110),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2840 127),(R Z7315 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6131,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2177,(R (R Z6988 u70 70) u110 110),Z2177,Z2177⟩,⟨(R u63 Z3139 63),(R (R (R Z7548 u88 88) u104 104) u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5208 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,Z6591,Z1341,Z1341⟩,⟨(R Z2374 u38 38),(R Z7114 u110 110),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3292 127),(R Z7765 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6763 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,(R (R Z7234 u82 82) u110 110),Z2645,Z2645⟩,Z3561⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5773 u36 36) u100 100),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1984,(R Z6899 u70 70),Z1984,Z1984⟩,⟨Z2881,(R (R Z7404 u88 88) u104 104),Z2881,Z2881⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1089 22),(R Z6203 u82 82),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2225,(R (R Z7020 u70 70) u104 104),Z2225,Z2225⟩,⟨Z3189,(R Z7564 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R (R Z5258 u36 36) u100 100),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1393,Z6682,Z1393,Z1393⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7159 u110 110),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3352,(R Z7833 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5559 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1648,(R Z6794 u88 88),Z1648,Z1648⟩,⟨(R u49 Z2712 49),(R Z7263 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3633⟩,⟨⟨Z948,Z5827,Z948,Z948⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z6918 u70 70) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),Z7486,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3847⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1174,(R Z6355 u88 88),Z1174,Z1174⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7039 u82 82) u88 88),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R Z3228 u110 110),(R Z7667 u104 104),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u65 Z447 65),Z5297,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1468,(R Z6722 u70 70),Z1468,Z1468⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7187 u82 82),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3418⟩,⟨⟨Z697,(R (R Z5614 u36 36) u100 100),Z697,Z697⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6825 u110 110),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2774 u38 38),(R Z7281 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3670⟩,⟨⟨Z973,(R Z5899 u88 88),Z973,Z973⟩,⟨Z2125,(R Z6945 u70 70),Z2125,Z2125⟩,⟨(R Z3012 u124 124),(R Z7509 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4802,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,(R Z6067 u70 70),Z1005,Z1005⟩,⟨Z2152,(R Z6976 u70 70),Z2152,Z2152⟩,⟨(R u60 Z3086 60),(R (R Z7532 u88 88) u104 104),(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z5156 u36 36) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1254,Z6527,Z1254,Z1254⟩,⟨Z2351,(R (R Z7088 u88 88) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3261 127),(R Z7713 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5466 u36 36) u100 100),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u22 Z1520 22),(R (R Z6750 u82 82) u88 88),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2597 49),(R (R Z7212 u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3500⟩,⟨⟨(R u79 Z748 79),Z5734,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1906 102),(R Z6886 u70 70),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2849 127),(R Z7319 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4856,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u81 81),(R Z6155 u110 110),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2184 u110 110),(R (R Z6997 u70 70) u110 110),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u127 Z3152 127),(R Z7552 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z353,Z5218,Z353,Z353⟩,⟨Z1366,Z6611,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7127,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),Z7805,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z5535 u26 26) u90 90),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6774,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2680,(R Z7238 u82 82),Z2680,Z2680⟩,Z3589⟩,⟨⟨(R u79 Z786 79),(R (R Z5778 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2016,(R (R Z6905 u70 70) u82 82),Z2016,Z2016⟩,⟨(R Z2906 u104 104),(R Z7408 u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5058,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1093 22),(R Z6216 u82 82),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2238,(R Z7024 u70 70),Z2238,Z2238⟩,⟨Z3201,(R Z7639 u110 110),Z3201,Z3201⟩⟩,⟨⟨Z406,Z5265,Z406,Z406⟩,⟨(R u12 Z1402 12),(R Z6695 u110 110),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u49 Z2510 49),Z7166,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,Z7841,Z3375,Z3375⟩⟩,⟨⟨Z671,(R (R Z5565 u26 26) u90 90),Z671,Z671⟩,⟨(R Z1656 u88 88),(R Z6798 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2727 113),(R (R Z7268 u82 82) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3641⟩,⟨⟨Z952,Z5836,Z952,Z952⟩,⟨Z2083,(R Z6929 u70 70),Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R (R Z7497 u88 88) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3860⟩⟩,⟨⟨⟨Z194,(R (R Z5111 u26 26) u90 90),Z194,Z194⟩,⟨(R Z1180 u88 88),(R (R Z6373 u88 88) u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z7044 u82 82),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3237 63),(R Z7671 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,(R (R Z5420 u26 26) u90 90),Z455,Z455⟩,⟨Z1479,(R Z6726 u70 70),Z1479,Z1479⟩,⟨(R u49 Z2544 49),(R Z7192 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3437⟩,⟨⟨(R Z720 u110 110),Z5660,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1809,Z6836,Z1809,Z1809⟩,⟨Z2790,(R Z7285 u82 82),Z2790,Z2790⟩,Z3691⟩,⟨⟨Z977,(R Z5975 u88 88),Z977,Z977⟩,⟨(R Z2135 u97 97),(R (R Z6949 u70 70) u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3016 u90 90),(R Z7513 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4814 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z6083 u70 70),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2156,(R Z6980 u70 70),Z2156,Z2156⟩,⟨(R u60 Z3094 60),(R Z7538 u88 88),(R u60 Z3094 60),(R u60 Z3094 60)⟩⟩,⟨⟨(R u15 Z318 15),Z5173,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,Z6551,Z1274,Z1274⟩,⟨Z2358,(R Z7092 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3267 63),Z7726,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5510 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1542,(R Z6755 u82 82),Z1542,Z1542⟩,⟨(R u113 Z2622 113),(R Z7216 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3510⟩,⟨⟨(R u79 Z754 79),(R (R Z5763 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z6890 u70 70),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z2859,Z7340,Z2859,Z2859⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4863 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1080 22),(R Z6174 u82 82),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2188 u110 110),(R Z7008 u70 70),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u127 Z3163 127),(R Z7556 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z368,(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),Z368,Z368⟩,⟨Z1375,Z6627,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z7816,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5541 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1617,(R Z6779 u88 88),Z1617,Z1617⟩,⟨(R Z2696 u100 100),(R Z7242 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3613⟩,⟨⟨(R u79 Z793 79),(R (R Z5783 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2027 u104 104),(R (R Z6909 u70 70) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7432,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3814⟩⟩,⟨⟨⟨Z141,Z5068,Z141,Z141⟩,⟨Z1129,(R Z6231 u82 82),Z1129,Z1129⟩,⟨(R u60 Z2245 60),(R Z7030 u70 70),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3212,Z7652,Z3212,Z3212⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5271 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u60 (R u12 Z1414 12) 60),Z6711,(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩,⟨(R u49 Z2518 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3392⟩,⟨⟨Z688,(R (R Z5578 u26 26) u90 90),Z688,Z688⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z6802 u88 88) u110 110),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z7273 u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3647⟩,⟨⟨(R Z964 u81 81),Z5847,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2108 u33 33),(R Z6935 u70 70),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2958 113),(R Z7501 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3865⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5130,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u22 Z1186 22),(R Z6384 u88 88),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2302,(R Z7048 u82 82),Z2302,Z2302⟩,⟨(R u63 Z3247 63),Z7677,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5425 u26 26) u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1495,(R Z6730 u70 70),Z1495,Z1495⟩,⟨(R u49 Z2548 49),(R (R Z7198 u82 82) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3460⟩,⟨⟨(R u15 Z726 15),(R (R Z5668 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6859 u110 110),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2801 u86 86),(R (R Z7289 u82 82) u110 110),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3697⟩,⟨⟨Z981,Z6011,Z981,Z981⟩,⟨Z2139,(R (R Z6954 u70 70) u88 88),Z2139,Z2139⟩,⟨(R u63 Z3037 63),(R Z7517 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4773,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z986,Z6027,Z986,Z986⟩,⟨Z2144,(R Z6960 u70 70),Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R (R Z7524 u88 88) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),Z5144,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1195 22),(R Z6399 u88 88),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2340,(R Z7068 u88 88),Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R Z7682 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z507 u76 76),Z5443,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u22 Z1502 22),Z6739,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2569 113),(R (R Z7204 u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3488⟩,⟨⟨(R u15 Z739 15),(R (R Z5712 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6873,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2829,(R Z7309 u88 88),Z2829,Z2829⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4821 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1025 22),(R Z6099 u70 70),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2171,(R (R Z6985 u70 70) u104 104),Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R Z7545 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),Z5186,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6571,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2369 u38 38),Z7110,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3272 63),Z7758,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u12 Z576 12),(R (R Z5518 u26 26) u90 90),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z6760 u82 82) u110 110),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2634 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3551⟩,⟨⟨(R u15 Z762 15),(R (R Z5769 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R Z6896 u70 70),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,⟨Z2875,(R Z7400 u88 88),Z2875,Z2875⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4877,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1086 22),(R Z6191 u82 82),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2218,(R (R Z7017 u70 70) u104 104),Z2218,Z2218⟩,⟨Z3177,(R (R Z7561 u88 88) u110 110),Z3177,Z3177⟩⟩,⟨⟨Z378,(R (R Z5232 u26 26) u90 90),Z378,Z378⟩,⟨Z1389,Z6671,Z1389,Z1389⟩,⟨Z2478,(R Z7155 u104 104),Z2478,Z2478⟩,⟨Z3327,(R (R Z7827 u104 104) u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1631,(R Z6789 u110 110),Z1631,Z1631⟩,⟨(R u49 Z2701 49),(R Z7255 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3619⟩,⟨⟨(R Z940 u17 17),Z5823,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2040,(R (R Z6914 u70 70) u82 82),Z2040,Z2040⟩,⟨(R u49 Z2921 49),Z7481,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3830⟩⟩,⟨⟨⟨Z179,(R (R Z5102 u26 26) u90 90),Z179,Z179⟩,⟨Z1167,Z6339,Z1167,Z1167⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z7036 u70 70),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R Z3224 u110 110),Z7662,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u65 Z440 65),Z5288,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z6718 u70 70),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2530 113),(R (R Z7184 u82 82) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3412⟩,⟨⟨Z694,Z5603,Z694,Z694⟩,⟨(R (R Z1762 u97 97) u100 100),Z6818,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2753,(R Z7278 u82 82),Z2753,Z2753⟩,Z3665⟩,⟨⟨Z970,Z5863,Z970,Z970⟩,⟨Z2116,(R (R Z6942 u70 70) u110 110),Z2116,Z2116⟩,⟨(R Z2990 u26 26),(R Z7506 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4781,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R (R Z6046 u70 70) u88 88),Z990,Z990⟩,⟨Z2148,(R Z6973 u70 70),Z2148,Z2148⟩,⟨(R u60 Z3082 60),(R Z7528 u88 88),(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨(R u22 Z250 22),(R (R Z5152 u36 36) u100 100),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1202,Z6461,Z1202,Z1202⟩,⟨(R Z2345 u110 110),(R Z7085 u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3257 127),Z7696,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5460,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u22 Z1514 22),(R Z6744 u110 110),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2575 113),(R (R Z7209 u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3495⟩,⟨⟨(R u79 Z744 79),Z5726,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1900 102),Z6881,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2841 127),(R (R Z7316 u88 88) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4828 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6139,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2178,(R Z6989 u70 70),Z2178,Z2178⟩,⟨(R u63 Z3140 63),(R (R Z7549 u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z344 79),Z5211,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,Z6595,Z1343,Z1343⟩,⟨Z2401,Z7118,Z2401,Z2401⟩,⟨(R u127 Z3293 127),Z7771,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z5528 u26 26) u90 90),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6765 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R Z7235 u82 82),Z2647,Z2647⟩,Z3572⟩,⟨⟨(R u15 Z766 15),(R (R Z5774 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2001,(R (R Z6901 u70 70) u82 82),Z2001,Z2001⟩,⟨Z2883,(R Z7405 u88 88),Z2883,Z2883⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4890,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1090 22),(R Z6211 u82 82),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2229,(R (R Z7021 u70 70) u104 104),Z2229,Z2229⟩,⟨Z3194,(R Z7565 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z5260,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1394,Z6683,Z1394,Z1394⟩,⟨(R (R Z2504 u104 104) u110 110),Z7160,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3357,Z7836,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5561 u26 26) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1653 u88 88),(R Z6795 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2717 49),(R Z7264 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3635⟩,⟨⟨Z949,Z5828,Z949,Z949⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6920 u70 70),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R Z7489 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5107 u26 26) u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R Z6363 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7040 u82 82),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3229 u110 110),(R Z7668 u104 104),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u65 Z449 65),Z5307,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,(R Z6723 u70 70),Z1470,Z1470⟩,⟨Z2541,(R (R Z7188 u82 82) u88 88),Z2541,Z2541⟩,Z3420⟩,⟨⟨Z703,(R (R Z5653 u36 36) u100 100),Z703,Z703⟩,⟨(R (R Z1789 u33 33) u36 36),Z6826,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2781,(R Z7282 u82 82),Z2781,Z2781⟩,Z3684⟩,⟨⟨Z974,(R Z5955 u70 70),Z974,Z974⟩,⟨(R Z2131 u97 97),(R (R Z6946 u70 70) u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7510 u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4803 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1006,(R Z6071 u70 70),Z1006,Z1006⟩,⟨Z2153,(R Z6977 u70 70),Z2153,Z2153⟩,⟨(R u60 Z3087 60),(R Z7534 u88 88),(R u60 Z3087 60),(R u60 Z3087 60)⟩⟩,⟨⟨(R u15 Z308 15),Z5167,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6535,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2352,(R Z7089 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3263 127),(R (R Z7714 u104 104) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5469 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1529,(R Z6751 u82 82),Z1529,Z1529⟩,⟨(R u49 Z2598 49),(R (R Z7213 u82 82) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3503⟩,⟨⟨(R u79 Z749 79),Z5738,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,(R (R Z6887 u70 70) u88 88),Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z7335,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3746⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4860 u36 36) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u22 Z1077 22),Z6159,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2185 u110 110),(R Z6999 u70 70),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u127 Z3153 127),(R (R Z7553 u88 88) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z357,Z5219,Z357,Z357⟩,⟨Z1369,(R Z6615 u110 110),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3300 127),Z7807,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u12 Z590 12),(R (R Z5537 u26 26) u90 90),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6775 u110 110),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2686,(R Z7239 u82 82),Z2686,Z2686⟩,Z3591⟩,⟨⟨(R u79 Z787 79),(R (R Z5779 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2022,(R (R Z6906 u70 70) u82 82),Z2022,Z2022⟩,⟨(R Z2907 u88 88),(R Z7409 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5059 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1094 22),(R (R Z6219 u82 82) u110 110),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2240,(R Z7026 u70 70),Z2240,Z2240⟩,⟨Z3203,Z7640,Z3203,Z3203⟩⟩,⟨⟨(R u1 Z408 1),Z5267,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 (R u12 Z1404 12) 60),(R Z6699 u110 110),(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,⟨(R u49 Z2511 49),(R Z7167 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3376,(R Z7845 u110 110),Z3376,Z3376⟩⟩,⟨⟨Z676,(R (R Z5569 u26 26) u90 90),Z676,Z676⟩,⟨(R Z1657 u88 88),(R (R Z6799 u88 88) u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2731 113),(R Z7269 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3642⟩,⟨⟨Z953,Z5838,Z953,Z953⟩,⟨(R Z2104 u33 33),(R Z6930 u70 70),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2953 113),(R Z7498 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5112 u26 26) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1183 22),(R (R Z6375 u88 88) u104 104),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z7045 u82 82),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3239 63),(R Z7672 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z459,(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),Z459,Z459⟩,⟨Z1480,(R (R Z6727 u70 70) u110 110),Z1480,Z1480⟩,⟨(R u49 Z2545 49),(R Z7193 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3452⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5662,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6852 u110 110),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u102 Z2791 102),(R Z7286 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3692⟩,⟨⟨Z978,Z5991,Z978,Z978⟩,⟨Z2136,(R (R Z6951 u70 70) u88 88),Z2136,Z2136⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z7514 u88 88),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩,(R (R Z4754 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4815 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z6084 u70 70),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2164,(R Z6981 u70 70),Z2164,Z2164⟩,⟨(R u60 Z3096 60),(R (R Z7539 u88 88) u104 104),(R u60 Z3096 60),(R u60 Z3096 60)⟩⟩,⟨⟨(R u15 Z320 15),Z5174,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,(R Z6555 u110 110),Z1277,Z1277⟩,⟨Z2360,(R Z7093 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3268 63),Z7731,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6756 u82 82),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2623 113),(R Z7222 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3536⟩,⟨⟨(R u79 Z757 79),(R (R Z5764 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R Z6892 u70 70),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,⟨Z2860,Z7389,Z2860,Z2860⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4864 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1081 22),(R (R Z6178 u82 82) u88 88),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2189,(R Z7010 u70 70),Z2189,Z2189⟩,⟨(R u127 Z3164 127),(R (R Z7557 u88 88) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z369,(R (R Z5228 u26 26) u90 90),Z369,Z369⟩,⟨Z1376,Z6655,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7142,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R (R Z7819 u104 104) u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1627,Z6780,Z1627,Z1627⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7243 u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3614⟩,⟨⟨(R u79 Z794 79),(R (R Z5785 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2028 u104 104),(R (R (R Z6910 u70 70) u82 82) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7437 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3820⟩⟩,⟨⟨⟨Z147,Z5072,Z147,Z147⟩,⟨Z1130,Z6246,Z1130,Z1130⟩,⟨(R u60 Z2248 60),(R (R Z7031 u70 70) u110 110),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3214,(R Z7653 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5272 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1425,(R Z6713 u70 70),Z1425,Z1425⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7176 u82 82),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3393⟩,⟨⟨Z689,(R (R Z5580 u26 26) u90 90),Z689,Z689⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6803 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2739 113),(R (R (R Z7274 u82 82) u104 104) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3649⟩,⟨⟨(R Z965 u81 81),Z5849,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2110,(R Z6936 u70 70),Z2110,Z2110⟩,⟨Z2961,(R Z7502 u88 88),Z2961,Z2961⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5134,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1190,(R (R Z6387 u88 88) u110 110),Z1190,Z1190⟩,⟨Z2312,(R (R Z7049 u82 82) u110 110),Z2312,Z2312⟩,⟨(R u127 Z3248 127),(R Z7678 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5427 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1496,(R Z6731 u82 82),Z1496,Z1496⟩,⟨(R u49 Z2549 49),(R Z7199 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3463⟩,⟨⟨(R u15 Z730 15),Z5693,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1817 u97 97),(R Z6864 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2806,(R Z7290 u82 82),Z2806,Z2806⟩,Z3699⟩,⟨⟨Z982,(R Z6013 u110 110),Z982,Z982⟩,⟨Z2140,(R (R (R Z6955 u70 70) u88 88) u110 110),Z2140,Z2140⟩,⟨(R u127 Z3056 127),(R (R Z7518 u88 88) u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27161 ok27161)
