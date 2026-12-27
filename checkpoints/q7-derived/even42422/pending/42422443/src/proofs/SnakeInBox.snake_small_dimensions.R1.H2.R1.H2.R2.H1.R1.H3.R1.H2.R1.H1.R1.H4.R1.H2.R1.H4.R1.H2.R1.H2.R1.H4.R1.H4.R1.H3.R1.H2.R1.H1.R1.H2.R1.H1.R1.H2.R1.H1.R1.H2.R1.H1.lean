import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37465 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034801) (lf 93469494558756) (lf 57349)) (node (lf 8117414157133615890572) (lf 14228676692) (lf 1062964968565866578) (lf 8117414157133615890572)) (node (lf 1026937276696404162) (lf 138551887888456) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 106994141370981130044981282) (lf 9395339272) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760533807327459983364) (lf 3260715) (lf 8707745999584586399782) (lf 79791760533807327459983364)) (node (lf 2751782949) (lf 963849490866487312) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140427) (lf 123152819290188) (lf 51132727140427) (lf 51132727140427)) (node (lf 108807751488355205487820840) (lf 945859281344233480) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 936836693155233932) (lf 3293523) (lf 8560136028093227171896) (lf 936836693155233932)) (node (lf 3020234769) (lf 1134992876326453276) (lf 3020234769) (lf 3020234769)) (node (lf 102158438020455122562727954) (lf 828743701672427540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584211053) (lf 8560036924712169029644) (lf 7584211053) (lf 7584211053))) (node (node (lf 13745439023113) (lf 3187075) (lf 8560181070686570725444) (lf 13745439023113)) (node (lf 12416639129) (lf 116553870311468) (lf 12416639129) (lf 12416639129)) (node (lf 53332555817037) (lf 1004417079266902084) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615731) (lf 7231889370199221420052) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1597573) (lf 3326211) (lf 7231970443788607258660) (lf 1597573)) (node (lf 1269911) (lf 10939383884) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 119860995244116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 1062930883167813640) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3424567) (lf 103365502009386) (lf 10403029131)) (node (lf 101716168335525) (lf 83567984345112) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458639373) (lf 1008922872280514644) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925227) (lf 936857579513495560) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3318163) (lf 7748569360841078079544) (lf 12013723795)) (node (lf 12550824083) (lf 102265856147496) (lf 12550824083) (lf 12550824083)) (node (lf 51132995625029) (lf 765702102982148132) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 7674674273965792755724) (lf 16846315731) (lf 16846315731))) (node (node (lf 101165808427156) (lf 10939924496) (lf 129755526299716) (lf 101165808427156)) (node (lf 94905178124558541550665754) (lf 981902372551442476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 1004418179181199434) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727732084829) (lf 8117396136133673811988) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 108862657576996) (lf 2483134469)) (node (lf 15100813469) (lf 92368640737296) (lf 15100813469) (lf 15100813469)) (node (lf 44535120437257) (lf 16912449648) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 936839987327189000) (lf 15369543845) (lf 15369543845))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 8707800044979138199594) (lf 80999653353768227677749252)) (node (lf 15772115115) (lf 136349643374616) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434569) (lf 103360468844552) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 15838576648) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 3539303) (lf 7674728343549600366652) (lf 86321931657363)) (node (lf 103366442500260) (lf 1116985074618597416) (lf 103366442500260) (lf 103366442500260)) (node (lf 120960574963860) (lf 122606553301028) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121147447) (lf 8560172032700990390284) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 13087506460) (lf 129755660517446) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 119858981978166) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344028) (lf 990907373118521426) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653533) (lf 111060607123476) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 11006804004) (lf 4765048839)) (node (lf 10773348921001831055364) (lf 9664299024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 116553870327884) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 936846584397053960) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 3391821) (lf 8117459203021131530290) (lf 9731956875)) (node (lf 4094009357) (lf 9297996768450533867548) (lf 4094009357) (lf 4094009357)) (node (lf 101553310987325458780586000) (lf 846753702135431180) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 110016824868412175078228012) (lf 8707529812508821061644) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3691192343) (lf 3457393) (lf 8560226102284798001212) (lf 3691192343)) (node (lf 101717107859607) (lf 639020) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 1004411581171810364) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 115458116829196) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 103914386186381) (lf 119857706909740) (lf 1062960570519355466) (lf 103914386186381)) (node (lf 680003) (lf 138550948364346) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 1044956066809110620) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 115457138689183988937637950) (lf 8560280123490093989908) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 548869) (lf 17249050849) (lf 7453286336677250744356) (lf 548869)) (node (lf 778273) (lf 15033720928) (lf 129757942218856) (lf 778273)) (node (lf 1026937276495052932) (lf 14630469708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876163) (lf 738671705165299720) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209028) (lf 3211569) (lf 127554489745446) (lf 79791760605869320014209028)) (node (lf 2751782921) (lf 1134986279256702992) (lf 2751782921) (lf 2751782921)) (node (lf 59928551710789) (lf 963886874261880910) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915945) (lf 1062952873400696840) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114359947894924) (lf 3408215) (lf 107764488110136) (lf 114359947894924)) (node (lf 167128720539664) (lf 8265123215508996046876) (lf 167128720539664) (lf 167128720539664)) (node (lf 133605361361107) (lf 909808494965243924) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194641) (lf 7674611223571009454092) (lf 7584194641) (lf 7584194641))) (node (node (lf 10330320810210796666888) (lf 3416479) (lf 8117477227315245695044) (lf 10330320810210796666888)) (node (lf 136901614297241) (lf 136347495530540) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605909) (lf 990899676537126980) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 93468420816916) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1204363) (lf 3260681) (lf 8560136017098110894116) (lf 1204363)) (node (lf 1826967) (lf 138546787221539) (lf 1826967) (lf 1826967)) (node (lf 963880284776317062) (lf 138552693194836) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047258149) (lf 846766893925957640) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3359035) (lf 7674728333653995716650) (lf 13624270987)) (node (lf 101166412513444) (lf 1116976278525018136) (lf 101166412513444) (lf 101166412513444)) (node (lf 100344827939109294114947084) (lf 9298167937122211463254) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742763) (lf 13556596744) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161436819) (lf 3473761) (lf 936849885348102200) (lf 14161436819)) (node (lf 133603213598867) (lf 116559507521576) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 909817291058266148) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 828739305035202572) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6107144219) (lf 89619861979152) (lf 990899677946413124) (lf 6107144219)) (node (lf 103916399583387) (lf 1135026961187029036) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890978005) (lf 1044946171204460618) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366109) (lf 103364025614356) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630814725) (lf 3326229) (lf 111061680865316) (lf 4630814725)) (node (lf 303139) (lf 9664036880) (lf 303139) (lf 303139)) (node (lf 12101532530700077023240) (lf 1008916274136842312) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7986815079) (lf 846770192460890120) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720907) (lf 3162439) (lf 8707908131370195288106) (lf 86321394720907)) (node (lf 3020251173) (lf 8265123213309972791320) (lf 3020251173) (lf 3020251173)) (node (lf 62127843434513) (lf 122609640030216) (lf 62127843434513) (lf 62127843434513)) (node (lf 68726792478797) (lf 1062977062656868360) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295408787) (lf 3309929) (lf 882808888842813500) (lf 14295408787)) (node (lf 103366442385556) (lf 100060658843692) (lf 103366442385556) (lf 103366442385556)) (node (lf 1761367) (lf 1004406082405629994) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8707754992490189996044) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537319477269) (lf 963859940924637212) (lf 114362765934666) (lf 33537319477269)) (node (lf 11658900734477227884572) (lf 138550679928886) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1826911) (lf 1062972121699680338) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 909808496374530068) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 1044925281288912932) (lf 13355901063)) (node (lf 15369281669) (lf 119856431841296) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060747) (lf 7516831820) (lf 50032947060747) (lf 50032947060747)) (node (lf 1908841) (lf 1044932977064558600) (lf 1908841) (lf 1908841))) (node (node (lf 1171591) (lf 3408207) (lf 114361155321906) (lf 1171591)) (node (lf 59927477723173) (lf 116558702215196) (lf 59927477723173) (lf 59927477723173)) (node (lf 123159329702032) (lf 945832893937762316) (lf 123159329702032) (lf 123159329702032)) (node (lf 15906717924) (lf 6936714439023520940044) (lf 15906717924) (lf 15906717924))) (node (node (lf 5838921751) (lf 3195253) (lf 120958896275516) (lf 5838921751)) (node (lf 135801968320663) (lf 15033172012) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357895706) (lf 1004417078730031164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259515448) (lf 9396191244) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506840682645) (lf 13087719478) (lf 129756331606096) (lf 121506840682645)) (node (lf 1728707) (lf 1135009369000869946) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 1062977062656868447) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2105567) (lf 1062930883705405460) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 6936804524210208047140) (lf 548871)) (node (lf 188431) (lf 1335408) (lf 1062977063193772136) (lf 188431)) (node (lf 56630687899719) (lf 16912449612) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892547) (lf 846758097832804360) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3162419) (lf 6936804527508742930474) (lf 5033271307)) (node (lf 2751766537) (lf 1116971880479064080) (lf 2751766537) (lf 2751766537)) (node (lf 59928551710733) (lf 1117010363385823310) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 936856480001851400) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5570207763) (lf 3539287) (lf 882806689819557944) (lf 5570207763)) (node (lf 1369155862324903952) (lf 92364211585064) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 133605092909203) (lf 1004418175557320724) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 7231925394598193938444) (lf 1990771) (lf 1990771))) (node (node (lf 10330428900450345582600) (lf 3383707) (lf 8117504248913009967172) (lf 10330428900450345582600)) (node (lf 136901614182553) (lf 123151745400876) (lf 136901614182553) (lf 136901614182553)) (node (lf 68725718605853) (lf 945864779774967878) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 7305712375291212873748) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 3178765) (lf 7453367401470543560740) (lf 1597587)) (node (lf 2214830105) (lf 123156241842254) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 138552827412566) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 936838887815544840) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3178813) (lf 7674737340853250474026) (lf 7453250302387237781643)) (node (lf 127555698237606) (lf 109961363914776) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929465358) (lf 1135030259722092640) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 13959299080) (lf 16040960235) (lf 16040960235))) (node (node (lf 46730922074131) (lf 3162467) (lf 129754720993336) (lf 46730922074131)) (node (lf 12416606357) (lf 11275206696) (lf 12416606357) (lf 12416606357)) (node (lf 64327672045589) (lf 1004418176631062564) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389332) (lf 7674692288364302270476) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537361547) (lf 89620398571544) (lf 7748542346939895201862) (lf 10537361547)) (node (lf 138001260044443) (lf 136347495825452) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733455517) (lf 1004418179583852624) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419804) (lf 7453367392674450538516) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074183301) (lf 3375389) (lf 114360215797796) (lf 11074183301)) (node (lf 1351843) (lf 981863889644126224) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 954873077803106376) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 11408850952) (lf 6912794663) (lf 6912794663))) (node (node (lf 79174300680324) (lf 3342663) (lf 8560118010396182773810) (lf 79174300680324)) (node (lf 33538124898341) (lf 900805692213264412) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192781) (lf 127550328922120) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930605) (lf 6567707499954620760076) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268876933) (lf 3244397) (lf 108864268189756) (lf 10268876933)) (node (lf 93694038668630720082395158) (lf 1008906378532012076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 14966669354) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 8117477196528920117260) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569869) (lf 92369916100648) (lf 115462277578826) (lf 51131384569869)) (node (lf 139100906021021) (lf 109963645616186) (lf 139100906021021) (lf 139100906021021)) (node (lf 778319) (lf 15570108479) (lf 778319) (lf 778319)) (node (lf 1139548160517701820) (lf 936830094138802196) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 40133315338247) (lf 3162407) (lf 101166210285606) (lf 40133315338247)) (node (lf 10847144904496058220550) (lf 138548129792016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99740291179273090748661770) (lf 1008922871206674508) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755017) (lf 936849882931986440) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1140957193) (lf 3539279) (lf 120958225186866) (lf 1140957193)) (node (lf 11476983951) (lf 136349911810076) (lf 11476983951) (lf 11476983951)) (node (lf 123159329702032) (lf 1062926485121916940) (lf 123159329702032) (lf 123159329702032)) (node (lf 1957999) (lf 7748371178268217606156) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 3342709) (lf 8560280145480326545468) (lf 14429659287)) (node (lf 1107986675685179542) (lf 109956263641132) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733373595) (lf 1004423675799896124) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 1062926485658894348) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572181645) (lf 13087752250) (lf 8707908152260916215888) (lf 121506572181645)) (node (lf 97926090784102505085681668) (lf 13422395464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564843680) (lf 765688905285599240) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023663) (lf 8560036937906308562980) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1106053) (lf 3260675) (lf 7674674287159932289060) (lf 1106053)) (node (lf 1319067) (lf 16644333688) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 917582) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 945837291111350280) (lf 1925283) (lf 1925283))) (node (node (lf 5033385995) (lf 3309875) (lf 8707691958588081111082) (lf 5033385995)) (node (lf 3825541129) (lf 92369177608216) (lf 3825541129) (lf 3825541129)) (node (lf 59929625501773) (lf 136347495825486) (lf 59929625501773) (lf 59929625501773)) (node (lf 1049465172316979368) (lf 1044942872669356040) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 3178845) (lf 8707755016679445807160) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 92366493286440) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929188018558074372242) (lf 1004423673115541524) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332403) (lf 6936804511016068513804) (lf 8255332403) (lf 8255332403))) (node (node (lf 87971199107220) (lf 3506559) (lf 8117513256112264724548) (lf 87971199107220)) (node (lf 67624059232307) (lf 1008922871206674476) (lf 67624059232307) (lf 67624059232307)) (node (lf 68725987057741) (lf 1062958370958917695) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250171) (lf 97866467393556) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 8560172045895129923620) (lf 1409359877)) (node (lf 6509830169) (lf 83572547584016) (lf 6509830169) (lf 6509830169)) (node (lf 57729796874311) (lf 15033303136) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 1062939679260966920) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 3350935) (lf 8560199070791429079082) (lf 24740957921293)) (node (lf 10994736881380184383522) (lf 117657945423896) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 53331750412365) (lf 122605478772744) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943819) (lf 1062964968028782600) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981046451145187346) (lf 3309923) (lf 1044936276405190712) (lf 10182981046451145187346)) (node (lf 12685090981) (lf 92366493548584) (lf 12685090981) (lf 12685090981)) (node (lf 121510330785941) (lf 1044925280483532836) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936101522781798484) (lf 7453367388276404027404) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14698111123) (lf 10201096216) (lf 8560226107782356140102) (lf 14698111123)) (node (lf 1126003273486385306) (lf 12214435894) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103322218653) (lf 1062972121565462608) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792886373586534460) (lf 8117450179329202356244) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1105927) (lf 3522845) (lf 8707809048879858073636) (lf 1105927)) (node (lf 1351717) (lf 1134986279256424464) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747652) (lf 1135017065582280776) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257863) (lf 93466273333256) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3244363) (lf 8707709977384637136946) (lf 1171471)) (node (lf 59926403964941) (lf 1116978477548273692) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 666609717040283660) (lf 53331750363153) (lf 53331750363153)) (node (lf 110016824881924623630630988) (lf 7453151215494289850380) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14295474325) (lf 3211631) (lf 8560199080687033729084) (lf 14295474325)) (node (lf 93696104730988573316399126) (lf 900822184887795756) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 1004410481391730744) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 114358605185036) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663780156267462668) (lf 1597484) (lf 13556940874) (lf 85837127663780156267462668)) (node (lf 516151) (lf 117660227125306) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 15839518828) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 120956211920916) (lf 1007735) (lf 1007735)))) (node (node (node (lf 40133852274697) (lf 3309863) (lf 8560136018197622521894) (lf 40133852274697)) (node (lf 15503532199) (lf 963849490866470928) (lf 15503532199) (lf 15503532199)) (node (lf 119860392116362) (lf 1135024762163740748) (lf 119860392116362) (lf 119860392116362)) (node (lf 66528037642313) (lf 882808885621522440) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907356971112272592904) (lf 3342673) (lf 8707908135768241799218) (lf 82209907356971112272592904)) (node (lf 11409866894) (lf 9298059818845317169180) (lf 11409866894) (lf 11409866894)) (node (lf 50033618214931) (lf 765693306889125908) (lf 50033618214931) (lf 50033618214931)) (node (lf 13503521126143666995278) (lf 8707601870102859120652) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14429642887) (lf 3424633) (lf 1062952873937961020) (lf 14429642887)) (node (lf 66524279136297) (lf 109958679560236) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029609626) (lf 122608163913788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754200477880) (lf 8560027921910960783380) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117288054694580748428) (lf 13423370312) (lf 127557442535506) (lf 8117288054694580748428)) (node (lf 125908377215173) (lf 119860189937736) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 891789696731021320) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 7231889378995314442276) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90117) (lf 8658034785) (lf 8560054952304818077732) (lf 90117)) (node (lf 270363) (lf 14362894422) (lf 127558113624156) (lf 270363)) (node (lf 954873085387358340) (lf 639052) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892581) (lf 990868890009567240) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605864921497911300) (lf 3326251) (lf 8707755006783841157158) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 1008885487811280912) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162635) (lf 1135030259721961548) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807456308923179341512744) (lf 12616957960) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 114358941237388) (lf 3342675) (lf 8707709980683172020280) (lf 114358941237388)) (node (lf 7583670313) (lf 85769423798300) (lf 7583670313) (lf 7583670313)) (node (lf 120410953392339) (lf 1004410478975811604) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129722695761) (lf 8707610877302113878028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759301653) (lf 3219847) (lf 8707755023276515573828) (lf 31337759301653)) (node (lf 16711622839) (lf 119852807847980) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 1004418178778546244) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615723) (lf 7453250299084138692628) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1138823) (lf 3178761) (lf 7305757420083579682852) (lf 1138823)) (node (lf 1269903) (lf 116559171977292) (lf 1269903) (lf 1269903)) (node (lf 127008023060679) (lf 123159530176596) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 81371645247496) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3473719) (lf 8560136020396645777450) (lf 11476770955)) (node (lf 128104447402149) (lf 83568118562840) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 9150593983432754987092) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 13288128520) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 3375457) (lf 114361557975096) (lf 14161207443)) (node (lf 16308986035) (lf 109962437656616) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045651) (lf 846766896274964516) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 101164465455116) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 9664225296) (lf 13154287684) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 117655261069356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 13556768842) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727732084797) (lf 8560117993903508357140) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 4630618117) (lf 3227925) (lf 8560181053094384680996) (lf 4630618117)) (node (lf 10805780625) (lf 7379454313390888255504) (lf 10805780625) (lf 10805780625)) (node (lf 57729259970569) (lf 138555109113976) (lf 57729259970569) (lf 57729259970569)) (node (lf 1062977070777794724) (lf 11140382728) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 81000834017446539126980612) (lf 3260741) (lf 127554758180906) (lf 81000834017446539126980612)) (node (lf 15771984011) (lf 138548666662936) (lf 15771984011) (lf 15771984011)) (node (lf 44535523123217) (lf 122608700391432) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727060930667) (lf 950280) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10268876947) (lf 3178857) (lf 107764756545596) (lf 10268876947)) (node (lf 103366442500244) (lf 1134999473396514856) (lf 103366442500244) (lf 103366442500244)) (node (lf 117112082825364) (lf 1004410480183771174) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986896951) (lf 8707745985290935238668) (lf 7986896951) (lf 7986896951))) (node (node (lf 1286173) (lf 89620667269148) (lf 13288505414) (lf 1286173)) (node (lf 68723570860061) (lf 123157516910646) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520860) (lf 1004423677276291154) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224653501) (lf 8117477200926966628372) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 8560280132286187012132) (lf 11208351879)) (node (lf 10773348923200854310916) (lf 9664315408) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50033081294923) (lf 117653516173388) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 945853783786012680) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3457357) (lf 111062620389426) (lf 9731956871)) (node (lf 7315365933) (lf 109961632350236) (lf 7315365933) (lf 7315365933)) (node (lf 101553901350691461298454544) (lf 909804095509356556) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110016824881924623227781164) (lf 666609718449569804) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5838675991) (lf 3482023) (lf 8707800054874742849596) (lf 5838675991)) (node (lf 135802102669479) (lf 14227767340) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 909830485197799484) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528440295481) (lf 120955675049996) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 121506572230797) (lf 7516741676) (lf 115462680232016) (lf 121506572230797)) (node (lf 1614019) (lf 900822185156345914) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450596896) (lf 1062970465587028060) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105595) (lf 8707854076080038838292) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 90119) (lf 17249018081) (lf 7674647265562168016932) (lf 90119)) (node (lf 221207) (lf 15033172035) (lf 15570206824) (lf 221207)) (node (lf 1630279) (lf 15033172044) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 765693303332175880) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3244337) (lf 129753513033766) (lf 1138699)) (node (lf 7046766631) (lf 8265105194513416765456) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 116555749425230) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 103361878130696) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1204243) (lf 3424599) (lf 8117450199120411656248) (lf 1204243)) (node (lf 167133283975208) (lf 11274649640) (lf 167133283975208) (lf 167133283975208)) (node (lf 120410819158163) (lf 1004413777510744084) (lf 120410819158163) (lf 120410819158163)) (node (lf 8657969257) (lf 93467883945996) (lf 8657969257) (lf 8657969257))) (node (node (lf 10330428900450345598996) (lf 3506557) (lf 8707773037675025088580) (lf 10330428900450345598996)) (node (lf 12416524441) (lf 138546787221548) (lf 12416524441) (lf 12416524441)) (node (lf 51133398294557) (lf 1062957271447494724) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599027) (lf 8117333085738890510356) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335435) (lf 3293449) (lf 8707709969688055742500) (lf 1335435)) (node (lf 1826959) (lf 138551552344140) (lf 1826959) (lf 1826959)) (node (lf 1035937878814244998) (lf 123159664394326) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852630117) (lf 882795691481792520) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3391803) (lf 107763548586026) (lf 11476885643)) (node (lf 1044936279962468516) (lf 1134990677302935576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114897932) (lf 9150593986731289870426) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255266891) (lf 990902974870536200) (lf 8255266891) (lf 8255266891))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 115461069619256) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 117659019165736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158293) (lf 1004413778584485924) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159701) (lf 7231970430594467725324) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3959644179) (lf 954852740864573456) (lf 8707908145663846449220) (lf 3959644179)) (node (lf 138001394393259) (lf 123152819290156) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218715) (lf 1062960569982378058) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 8560136008302017871892) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 8117477209723059650596) (lf 10000375941)) (node (lf 319523) (lf 900799095143497744) (lf 319523) (lf 319523)) (node (lf 12101532530700077006856) (lf 109958679593032) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274567) (lf 882798990016725000) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720901) (lf 3227975) (lf 1044928579823796266) (lf 86321394720901)) (node (lf 4094009387) (lf 92369446043676) (lf 4094009387) (lf 4094009387)) (node (lf 53331750395977) (lf 778248) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792478765) (lf 129750157590536) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321931657349) (lf 3342697) (lf 7453376421863937851452) (lf 86321931657349)) (node (lf 1499191) (lf 100060793061420) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 909820589593149482) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 7674755338759085572108) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537050976269) (lf 92369915838504) (lf 8117504252211544850506) (lf 33537050976269)) (node (lf 1423205656064000028) (lf 900819988549009462) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 794719) (lf 122609640308818) (lf 794719) (lf 794719)) (node (lf 1153060609606910140) (lf 7748569341049868779540) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 1062939679798427684) (lf 13356032135)) (node (lf 1026913085091496068) (lf 123154966773776) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 58829040082955) (lf 136347495546956) (lf 58829040082955) (lf 58829040082955)) (node (lf 66528037642343) (lf 1062947375842476040) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187857) (lf 3440975) (lf 8560226096787239862322) (lf 1187857)) (node (lf 59926403915789) (lf 117658213859356) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027391120) (lf 9396019212) (lf 14027391120) (lf 14027391120)) (node (lf 16913375466) (lf 7231862344203410636812) (lf 16913375466) (lf 16913375466))) (node (node (lf 10268893331) (lf 3228021) (lf 127555966140476) (lf 10268893331)) (node (lf 828762948696850582) (lf 917548) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439179) (lf 1004418178241675324) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872496543863466164280) (lf 8560280119092047478796) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 103914654638221) (lf 100066497495094) (lf 13959594064) (lf 103914654638221)) (node (lf 1613893) (lf 9298140900131284402234) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 129757338304620) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2056439) (lf 6936723459416915230756) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 7231952429390097743908) (lf 155659)) (node (lf 778263) (lf 917571) (lf 778263) (lf 778263)) (node (lf 56630687948871) (lf 14227767374) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892515) (lf 882786895388639240) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3195187) (lf 7231952432688632627242) (lf 2885804043)) (node (lf 7046766629) (lf 702645107706527768) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 1135024762163740750) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835670185) (lf 945863679390810120) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3422773267) (lf 3391835) (lf 7674737348549831868472) (lf 3422773267)) (node (lf 1466419) (lf 954855485616783400) (lf 1466419) (lf 1466419)) (node (lf 133605361344659) (lf 9932890132) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255348851) (lf 7305712370893166362636) (lf 8255348851) (lf 8255348851))) (node (node (lf 101715094462613) (lf 3408255) (lf 8560226106682844512324) (lf 101715094462613)) (node (lf 1116994424628641944) (lf 7516831788) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555767885) (lf 13288333382) (lf 53332555767885) (lf 53332555767885)) (node (lf 16846315739) (lf 7453286327881157722132) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 7674728330355460833316) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 10939662414) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453701) (lf 123159932829786) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 11006148616) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3277117) (lf 8560181056392919564330) (lf 1155085)) (node (lf 127555698237604) (lf 10201169944) (lf 127555698237604) (lf 127555698237604)) (node (lf 100949364644900102929432590) (lf 1135043453861691504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 1044949469739221000) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944596496389) (lf 3195235) (lf 12348981304) (lf 15944596496389)) (node (lf 12685041829) (lf 136350717116456) (lf 12685041829) (lf 12685041829)) (node (lf 64327135043605) (lf 11006631972) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681444) (lf 103363488743436) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12550643867) (lf 107212584615960) (lf 111063962566726) (lf 12550643867)) (node (lf 846779546229620890) (lf 138546787516460) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103053766813) (lf 13959422032) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 7674728321559367811092) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 8560226089090658467876) (lf 13221666949)) (node (lf 1368227) (lf 1008885487811002384) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 1008916274136858696) (lf 128107132035269) (lf 128107132035269)) (node (lf 108203214782563847118569510) (lf 990885382684229640) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 85771571798154) (lf 3424585) (lf 7231970451485188653106) (lf 85771571798154)) (node (lf 24741897609229) (lf 85767141818396) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395921) (lf 129749620613128) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722466349) (lf 6936642381429482881036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235077) (lf 3260781) (lf 8117459208518689669180) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 100063074762796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 1044928579018416170) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 8560199054298754662412) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127537679366701088780) (lf 360483) (lf 120959835799626) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 12482871354) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 15570108511) (lf 1843423) (lf 1843423)) (node (lf 1153060608667254972) (lf 115458653700116) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 40133852209159) (lf 3211559) (lf 8707691956389057855526) (lf 40133852209159)) (node (lf 88859811120682653817520134) (lf 900799095412162576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 1135023662652096588) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500754985) (lf 12348489736) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 44531361882121) (lf 3178833) (lf 127555295051826) (lf 44531361882121)) (node (lf 16040419495) (lf 138548935098396) (lf 16040419495) (lf 16040419495)) (node (lf 1728595) (lf 738671709124853780) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 90169349013516) (lf 7584211051) (lf 7584211051))) (node (node (lf 12282159251) (lf 3252619) (lf 8707854098070271393852) (lf 12282159251)) (node (lf 1107986125593821334) (lf 109956397858860) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956933029675210) (lf 1062952873400721468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 6936714443421567451156) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121508719730837) (lf 102265520750650) (lf 1044949470544724048) (lf 121508719730837)) (node (lf 97926681079912863791333380) (lf 13422411848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 828739301008310280) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 8707610890496253411364) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 101166076067876) (lf 1138821)) (node (lf 1319063) (lf 16643981379) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 16643981390) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 9932275720) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3326259) (lf 7231970447087142141994) (lf 5033517067)) (node (lf 7046897705) (lf 756688307798474776) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 138546787516494) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150634525732254580904) (lf 1062957271447273480) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403094675) (lf 3244381) (lf 7674755362948341383224) (lf 10403094675)) (node (lf 12550856883) (lf 1116985074618040360) (lf 12550856883) (lf 12550856883)) (node (lf 8929206032956583854226) (lf 1044916484390510612) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 7231952416195958210572) (lf 7718199347) (lf 7718199347))) (node (node (lf 828750302635278484) (lf 3539327) (lf 945863681672626244) (lf 828750302635278484)) (node (lf 32439015923739) (lf 116555749425196) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555702301) (lf 1062972120894373958) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846119099) (lf 8560090972305744085012) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2483101701) (lf 3424531) (lf 8707745998485074772004) (lf 2483101701)) (node (lf 6509830161) (lf 85771570872336) (lf 6509830161) (lf 6509830161)) (node (lf 44535120453641) (lf 136354475212896) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 90167738400776) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 3547567) (lf 8707773023381373927466) (lf 42333143965709)) (node (lf 10994736873683535806474) (lf 119856968712216) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434573) (lf 90166329114632) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846250187) (lf 115456506216456) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981044251920580612) (lf 3342691) (lf 1062950674914705464) (lf 10182981044251920580612)) (node (lf 12685090965) (lf 92366493564968) (lf 12685090965) (lf 12685090965)) (node (lf 117112149942421) (lf 1062939679261188132) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250566740) (lf 7674728317161321299980) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12550627467) (lf 13087473688) (lf 8707800060372300988486) (lf 12550627467)) (node (lf 1126002723126591642) (lf 12214452278) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139103053717661) (lf 122609506091088) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 8707745989688981749780) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1006706695) (lf 3359007) (lf 120957285662756) (lf 1006706695)) (node (lf 10773096719422698307588) (lf 100065222246416) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 127556839325892) (lf 8265123239698251857992) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257831) (lf 846774590507466760) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301739535) (lf 3260747) (lf 107764085456946) (lf 5301739535)) (node (lf 4094009381) (lf 100066027552796) (lf 4094009381) (lf 4094009381)) (node (lf 62127843385361) (lf 1004384090159480844) (lf 62127843385361) (lf 62127843385361)) (node (lf 110016824881924623630630956) (lf 7674512144379207122956) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14295408773) (lf 3285391) (lf 8707773033276978577468) (lf 14295408773)) (node (lf 101717107957927) (lf 981886979388424236) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 14966784056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 8117504218126684389388) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736230924) (lf 10939367468) (lf 8560280153176907939914) (lf 85837127663781805736230924)) (node (lf 565315) (lf 123157785346106) (lf 565315) (lf 565315)) (node (lf 12987084341976450695248) (lf 950335) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007711) (lf 127553281785876) (lf 1007711) (lf 1007711)))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 8707709970787567370278) (lf 40134926016521)) (node (lf 12282290311) (lf 1008885487811264528) (lf 12282290311) (lf 12282290311)) (node (lf 128656485138570) (lf 1008926169741606988) (lf 128656485138570) (lf 128656485138570)) (node (lf 66528037642281) (lf 891816085010481160) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114908697059469) (lf 3162451) (lf 1062947376379822130) (lf 114908697059469)) (node (lf 15973302438) (lf 954848888547278876) (lf 15973302438) (lf 15973302438)) (node (lf 63228026183699) (lf 1004396185324437524) (lf 63228026183699) (lf 63228026183699)) (node (lf 1958123) (lf 738667312487628812) (lf 1958123) (lf 1958123))) (node (node (lf 14429905047) (lf 3449251) (lf 7453376426261984362564) (lf 14429905047)) (node (lf 66524279136281) (lf 1117002666804314156) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 1004411581708681284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905708339384) (lf 8707601874500905631764) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 8117414157133615939732) (lf 1335372) (lf 129756465823826) (lf 8117414157133615939732)) (node (lf 117111478853765) (lf 123158724870216) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 909804095508938760) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 7305676355290286866468) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 155653) (lf 8657969249) (lf 8707628904894762926116) (lf 155653)) (node (lf 270359) (lf 14631329882) (lf 129757136912476) (lf 270359)) (node (lf 1026930679425286276) (lf 14227767372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925349) (lf 1044912086343319560) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869319544422404) (lf 3391789) (lf 7748542329347709157414) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 79172354031632) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921869) (lf 136347495825484) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751456828358694338600) (lf 990895278289027080) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 936836693155233932) (lf 3424597) (lf 7453367412465659838520) (lf 936836693155233932)) (node (lf 7583670289) (lf 8265096193911231774748) (lf 7583670289) (lf 7583670289)) (node (lf 133605092925651) (lf 891794096455729172) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584194665) (lf 6789167508031340363788) (lf 7584194665) (lf 7584194665))) (node (node (lf 18143619751945) (lf 3375485) (lf 7674755369545411149892) (lf 18143619751945)) (node (lf 101717107875993) (lf 123151745384492) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332555816989) (lf 13154115652) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 7674611227969055965204) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1204359) (lf 3211529) (lf 7674692301558441803812) (lf 1204359)) (node (lf 1826971) (lf 117658683621452) (lf 1826971) (lf 1826971)) (node (lf 118210990497927) (lf 14227996756) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 765702099425329160) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3506487) (lf 8707709972986590625834) (lf 13624254603)) (node (lf 128105521160359) (lf 954846689523761176) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625468941) (lf 981902374027870294) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255283307) (lf 1044943972181000200) (lf 8255283307) (lf 8255283307))) (node (node (lf 12013756563) (lf 3408225) (lf 8117504242315940200504) (lf 12013756563)) (node (lf 102816619585683) (lf 11274911784) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 1004406082002976804) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 8560117989505461846028) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946378251) (lf 13087408144) (lf 8560280149878373056580) (lf 1946378251)) (node (lf 94905178124557991190806554) (lf 1008926169741606956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 105181121531399715726983244) (lf 14966931530) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 70926889558125) (lf 828743703081713684) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 8707755005684329529380) (lf 2483200005)) (node (lf 15100813465) (lf 756683909751963664) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874249) (lf 109956397891656) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1062940778772611080) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3293509) (lf 129753781469226) (lf 81000834017453136196747268)) (node (lf 129205167022219) (lf 981868287690915864) (lf 129205167022219) (lf 129205167022219)) (node (lf 62128917192783) (lf 111057050353672) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722712141) (lf 1062970465587003400) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 117108257235091) (lf 3211625) (lf 8560172059089269456956) (lf 117108257235091)) (node (lf 101167016476820) (lf 12214255660) (lf 101167016476820) (lf 101167016476820)) (node (lf 990909030104334484) (lf 14966636582) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986798679) (lf 882782500563746828) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 89620667285532) (lf 8707854103567829532742) (lf 15944730714125)) (node (lf 68723570745373) (lf 12214730806) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135028616763703452) (lf 1044950569250971730) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224522429) (lf 8560199058696801173524) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 8707854084876131860516) (lf 13355835527)) (node (lf 11342749829) (lf 116557896908816) (lf 11342749829) (lf 11342749829)) (node (lf 58829174317131) (lf 119852807864396) (lf 58829174317131) (lf 58829174317131)) (node (lf 15503777959) (lf 11945787400) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187983) (lf 3490125) (lf 8117477217419641045042) (lf 1187983)) (node (lf 7315234829) (lf 10469605404) (lf 7315234829) (lf 7315234829)) (node (lf 123709085524113) (lf 909804096918732812) (lf 123709085524113) (lf 123709085524113)) (node (lf 138554371817700) (lf 6272631652368769122316) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3691175955) (lf 3506545) (lf 936852084371357756) (lf 3691175955)) (node (lf 100617327796375) (lf 14362001452) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072629275) (lf 1004413780195098684) (lf 67626072629275) (lf 67626072629275)) (node (lf 70926621122665) (lf 127552744914956) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121508719730843) (lf 138546787147820) (lf 120960238452816) (lf 121508719730843)) (node (lf 1630403) (lf 9298059835337991585850) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 1062972122370768988) (lf 141302345474257) (lf 141302345474257)) (node (lf 2105591) (lf 990873289667346452) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 155655) (lf 141304157634784) (lf 97867541135396) (lf 155655)) (node (lf 221199) (lf 15033983072) (lf 15838642284) (lf 221199)) (node (lf 47834058006599) (lf 917580) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 801722100888010760) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3309873) (lf 11141021734) (lf 1006739467)) (node (lf 57727112241161) (lf 1008885488885170192) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 1008923970718318670) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835899593) (lf 891820483057057800) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 3473751) (lf 8560172056890246201400) (lf 1812111379)) (node (lf 1369155862324903952) (lf 900812289283031080) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 133604958691475) (lf 1004417076045676564) (lf 133604958691475) (lf 133604958691475)) (node (lf 7584161873) (lf 8560054939110678544396) (lf 7584161873) (lf 7584161873))) (node (node (lf 10330428896601853558792) (lf 3539325) (lf 909834884653596740) (lf 10330428896601853558792)) (node (lf 16711622825) (lf 116553870327852) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605901) (lf 1062972120760156228) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599019) (lf 8560054943508725055508) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597579) (lf 3326217) (lf 846766897684250660) (lf 1597579)) (node (lf 999887088542466190) (lf 116559171977294) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8486466154191170060422) (lf 14362214486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 891802890870751240) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624369291) (lf 3440955) (lf 8560172049193664806954) (lf 13624369291)) (node (lf 127554691580068) (lf 100065759117336) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535523139655) (lf 1135026961187209306) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255266859) (lf 1044946171204288520) (lf 8255266859) (lf 8255266859))) (node (node (lf 1220629) (lf 3514795) (lf 120958627840056) (lf 1220629)) (node (lf 12685090995) (lf 119858042454056) (lf 12685090995) (lf 12685090995)) (node (lf 64327672045637) (lf 1004417077119418404) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 7305757406889440149516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107389979) (lf 1008895936393117712) (lf 1044942873474957380) (lf 6107389979)) (node (lf 102816351084699) (lf 1117015860944044076) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890977949) (lf 1062972121162809418) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 8707709960891962720276) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11074117765) (lf 3424537) (lf 8707773020082839044132) (lf 11074117765)) (node (lf 352291) (lf 79169937834000) (lf 352291) (lf 352291)) (node (lf 114912455614661) (lf 1117002666804346952) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 909820588183601160) (lf 7047274535) (lf 7047274535))) (node (node (lf 702640716170477700) (lf 3260743) (lf 1062942978333311018) (lf 702640716170477700)) (node (lf 3020251149) (lf 819740897712635932) (lf 3020251149) (lf 3020251149)) (node (lf 62127843418185) (lf 1826824) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722662989) (lf 6051198665889813790732) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10537345173) (lf 3178861) (lf 7674737350748855124028) (lf 10537345173)) (node (lf 31339772796967) (lf 954863182198259756) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248573974) (lf 1004413778987139114) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 7748542315054057996300) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237020685) (lf 11275624488) (lf 8560226109981379395658) (lf 51129237020685)) (node (lf 12685107357) (lf 1116992771199696950) (lf 12685107357) (lf 12685107357)) (node (lf 778331) (lf 14764728412) (lf 778331) (lf 778331)) (node (lf 1153060609606779068) (lf 114359142055956) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13745036271623) (lf 3309861) (lf 8707628905994274553894) (lf 13745036271623)) (node (lf 1368103) (lf 9664593936) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918146) (lf 138546787237964) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129454243913) (lf 882806686598234120) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1140973581) (lf 3457359) (lf 115460666966066) (lf 1140973581)) (node (lf 59927477723149) (lf 123155772080156) (lf 59927477723149) (lf 59927477723149)) (node (lf 15034097808) (lf 14966423564) (lf 15034097808) (lf 15034097808)) (node (lf 138554371817700) (lf 7453223273088327909388) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10268893319) (lf 3277173) (lf 129754989428796) (lf 10268893319)) (node (lf 1107986675685277862) (lf 16643981356) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139091) (lf 12617244732) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259417144) (lf 8707854071681992327180) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121506840682637) (lf 100066497511478) (lf 8707854109065387671632) (lf 121506840682637)) (node (lf 46734412161093) (lf 9298167921729048674362) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564941984) (lf 666609712007053320) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 7674593222366639472676) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 548875) (lf 3219847) (lf 7305739405685070168100) (lf 548875)) (node (lf 778255) (lf 1597552) (lf 778255) (lf 778255)) (node (lf 47834057990151) (lf 14630469710) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 891794094777597960) (lf 1990891) (lf 1990891))) (node (node (lf 5033287691) (lf 3227955) (lf 101166478721066) (lf 5033287691)) (node (lf 31338833158153) (lf 85772107743256) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 123152819290190) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129425608) (lf 13153894408) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5570453523) (lf 3490139) (lf 108863999754296) (lf 5570453523)) (node (lf 11289920815357227327522) (lf 963862685005742120) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8929206034056162730178) (lf 14966489108) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 97865930522636) (lf 7852679251) (lf 7852679251))) (node (node (lf 101715631349909) (lf 3441023) (lf 8707800059272789360708) (lf 101715631349909)) (node (lf 1531963) (lf 136347495546924) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 14966898758) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315707) (lf 7674647256766074994708) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3293453) (lf 107763145932836) (lf 1089541)) (node (lf 6509830173) (lf 117658683834454) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 14630649946) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 990882084149297160) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 3309885) (lf 8707755008982864412714) (lf 42332338626571)) (node (lf 1400875) (lf 10201186328) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 76972189384712) (lf 1712209) (lf 1712209)) (node (lf 15906726091) (lf 1062963868517138440) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 3228003) (lf 990893080876646456) (lf 46731190542357)) (node (lf 12685041813) (lf 138549740404776) (lf 12685041813) (lf 12685041813)) (node (lf 12544308438262509879316) (lf 14966620196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936103172250681428) (lf 8560136003903971360780) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14698127515) (lf 10200834072) (lf 8707773038774536716358) (lf 14698127515)) (node (lf 1126003273486450858) (lf 102266795671606) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218709) (lf 14966980688) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792889672658288700) (lf 7748515297854340235284) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221798021) (lf 3440925) (lf 8707800041680603316260) (lf 13221798021)) (node (lf 1400995) (lf 79172353753104) (lf 1400995) (lf 1400995)) (node (lf 1044949476249747652) (lf 109958679609416) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040927463) (lf 1044928579017981960) (lf 16040927463) (lf 16040927463))) (node (node (lf 85771370446980) (lf 3457353) (lf 103366038880306) (lf 85771370446980)) (node (lf 59926403964965) (lf 1008892084880769052) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843418129) (lf 129757338238984) (lf 62127843418129) (lf 62127843418129)) (node (lf 59930162339885) (lf 7231790286609372577804) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14295441557) (lf 3309933) (lf 8707755018878469062716) (lf 14295441557)) (node (lf 93696104730989123407855638) (lf 1116992771199516716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1004417078058942514) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 8707773006888699510796) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280084) (lf 1335340) (lf 127556905664586) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 12482887738) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 15571083368) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 8117513229723985657876) (lf 1056887) (lf 1056887)))) (node (node (node (lf 40133852209157) (lf 3227943) (lf 7305757421183091310630) (lf 40133852209157)) (node (lf 12282306727) (lf 900799097828081680) (lf 12282306727) (lf 12282306727)) (node (lf 99740291233317385788735498) (lf 981902372551442508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 1044936275599491080) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5435957261) (lf 3211601) (lf 129754318340146) (lf 5435957261)) (node (lf 16040419471) (lf 900805692616146972) (lf 16040419471) (lf 16040419471)) (node (lf 50033618231379) (lf 747678908379611156) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 8117306059743079727116) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429642899) (lf 3375481) (lf 8707908141265799938108) (lf 14429642899)) (node (lf 1515577) (lf 954873077803057196) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 1062952873400983612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754200477928) (lf 7231862348601457147924) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 121508719730829) (lf 102265520767034) (lf 1062963869054238800) (lf 121508719730829)) (node (lf 97926681115941660810297348) (lf 116561655005256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 846753699786227720) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 6789167521225479897124) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 8560118002699601379364) (lf 1204357)) (node (lf 1319055) (lf 16644595832) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 16912449614) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 990873288056143880) (lf 1990819) (lf 1990819))) (node (node (lf 80396297311661228071944203) (lf 3359031) (lf 7453331375972059414570) (lf 80396297311661228071944203)) (node (lf 7046766601) (lf 10200907800) (lf 7046766601) (lf 7046766601)) (node (lf 59928820162573) (lf 8265123246295321624660) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020816129196200) (lf 107759924707336) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 12013707411) (lf 3277149) (lf 111063023042616) (lf 12013707411)) (node (lf 12282388627) (lf 1134999473395957800) (lf 12282388627) (lf 12282388627)) (node (lf 8929206034056095482002) (lf 1062972117538930708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 7305739392490930634764) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165338640532) (lf 79169333854224) (lf 120959433146436) (lf 101165338640532)) (node (lf 67623924949035) (lf 1117009263874179116) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 1004417079669555274) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 7231952420594004721684) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3490067) (lf 882795694703280164) (lf 4630585349)) (node (lf 10805813401) (lf 9150287701274697891856) (lf 10805813401) (lf 10805813401)) (node (lf 57729259986953) (lf 138553498501216) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 846767993437601800) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 3178821) (lf 114360618450986) (lf 42334217707533)) (node (lf 90068884532266470469812234) (lf 123155503644696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523155985) (lf 122607492284424) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846250155) (lf 14764703752) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981046450943836164) (lf 3424615) (lf 7305793462074738245692) (lf 10182981046450943836164)) (node (lf 12416491669) (lf 981877085260431400) (lf 12416491669) (lf 12416491669)) (node (lf 121510330671253) (lf 1062939679261450276) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 107761535320076) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 10469269532) (lf 936857581929496646) (lf 14698111115)) (node (lf 1548349) (lf 116560447045686) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 14093639762) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067180221) (lf 882786898610257940) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617319431) (lf 3408159) (lf 127554355527716) (lf 2617319431)) (node (lf 10773348923201055662114) (lf 102264245534736) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 127557309112518) (lf 1008916275210747976) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040911047) (lf 882803388063301640) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723147) (lf 3342667) (lf 8560172053591711318066) (lf 5301723147)) (node (lf 3020201997) (lf 102265050841116) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 738667311078342668) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016382146554406048989228) (lf 81373255860236) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822122132367603810436) (lf 3375473) (lf 114361826410556) (lf 7822122132367603810436)) (node (lf 101717107957911) (lf 13422362668) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553853078) (lf 1004423675531460664) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 8560226075896518934540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86322065875085) (lf 10939383852) (lf 8707854105766852788298) (lf 86322065875085)) (node (lf 581699) (lf 12483166266) (lf 581699) (lf 581699)) (node (lf 12986944728738600452128) (lf 950367) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 974943) (lf 129752305074196) (lf 974943) (lf 974943)))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 7674728331454972461094) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 79172354015248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173196812426) (lf 119854284357708) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129453998121) (lf 909830483788398600) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114909770817677) (lf 3227987) (lf 7674692312553558081592) (lf 114909770817677)) (node (lf 15973302414) (lf 981870486714155036) (lf 15973302414) (lf 15973302414)) (node (lf 102158438020456222141603906) (lf 801722103908155412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1958119) (lf 6789149493632830849036) (lf 1958119) (lf 1958119))) (node (node (lf 7896026202252887867526) (lf 3506553) (lf 7674737355146901635140) (lf 7896026202252887867526)) (node (lf 66524279021593) (lf 1135017065582231596) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 909834883244310596) (lf 1810525) (lf 1810525)) (node (lf 1153058410315186360) (lf 6567788569145960087572) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117414157133615939724) (lf 1597516) (lf 14093811794) (lf 8117414157133615939724)) (node (lf 125907571875973) (lf 13422690376) (lf 125907571875973) (lf 125907571875973)) (node (lf 843811) (lf 936825693675814920) (lf 843811) (lf 843811)) (node (lf 8658067569) (lf 7453250307880231714852) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 286725) (lf 17249050873) (lf 7305712384087305895972) (lf 286725)) (node (lf 270351) (lf 15033172003) (lf 14764900444) (lf 270351)) (node (lf 8412670170696942895236) (lf 14362001484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 1062926485121237000) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209030) (lf 3178801) (lf 114360350015526) (lf 79791760605869320014209030)) (node (lf 3825541159) (lf 1116971880478785552) (lf 3825541159) (lf 3825541159)) (node (lf 51132458688581) (lf 138546787516492) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835915977) (lf 1044938474622779400) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114359947894926) (lf 3359063) (lf 7674728341350577111096) (lf 114359947894926)) (node (lf 7583637521) (lf 9298113862040845713436) (lf 7583637521) (lf 7583637521)) (node (lf 118211795902611) (lf 1004411578487455764) (lf 118211795902611) (lf 118211795902611)) (node (lf 8657969261) (lf 6936741460621285212172) (lf 8657969261) (lf 8657969261))) (node (node (lf 31337759285257) (lf 3391869) (lf 111063828348996) (lf 31337759285257)) (node (lf 136901614297257) (lf 7516815404) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294605) (lf 14966882372) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615675) (lf 7748398204264028389396) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597575) (lf 3227913) (lf 103365099356196) (lf 1597575)) (node (lf 1237135) (lf 119857706909772) (lf 1237135) (lf 1237135)) (node (lf 1035945575462789314) (lf 136353669906516) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 828752495148040200) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3522871) (lf 7453367404769078444074) (lf 11476787339)) (node (lf 128105521160357) (lf 83570400264216) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827885064449117683724) (lf 1008923971792142422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315742795) (lf 1062958370958917640) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161240211) (lf 3440993) (lf 8707800052675719594040) (lf 14161240211)) (node (lf 133603213631667) (lf 11274928168) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 1004410480049553444) (lf 64327135158341) (lf 64327135158341)) (node (lf 1126035163082014898) (lf 8707691942095406694412) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3959660571) (lf 89619861962768) (lf 8707854102468317904964) (lf 3959660571)) (node (lf 103916399648939) (lf 119854284357676) (lf 103916399648939) (lf 103916399648939)) (node (lf 105180088500219139439820828) (lf 990902975072010314) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926889558077) (lf 7674692292762348781588) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 4630683653) (lf 3293461) (lf 7748542328248197529636) (lf 4630683653)) (node (lf 15100813457) (lf 819734300642869264) (lf 15100813457) (lf 15100813457)) (node (lf 12101532530700077023300) (lf 954873077803089992) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449944167) (lf 828755793682972680) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000834017453136398098436) (lf 3342661) (lf 11409457194) (lf 81000834017453136398098436)) (node (lf 1053944578863022218) (lf 9150539907251877609496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412305) (lf 115455096930312) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722712109) (lf 120954064437256) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10537312403) (lf 3260777) (lf 8707746011679214305340) (lf 10537312403)) (node (lf 103366039732372) (lf 900819985864507436) (lf 103366039732372) (lf 103366039732372)) (node (lf 120960574849172) (lf 846770194809847850) (lf 120960574849172) (lf 120960574849172)) (node (lf 7986798647) (lf 108861046964236) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 954852741669879836) (lf 8707908146763358076998) (lf 18143888187405)) (node (lf 1423205656064114716) (lf 136351656640566) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1135030266232471708) (lf 1062964968028889170) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104127525053) (lf 8707773011286746021908) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 8707908128071660404772) (lf 11208417415)) (node (lf 15369314469) (lf 117657408552976) (lf 15369314469) (lf 15369314469)) (node (lf 43435877294091) (lf 123151745400908) (lf 43435877294091) (lf 43435877294091)) (node (lf 9076870068535266164902) (lf 990889780730806280) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171595) (lf 3359055) (lf 7748569357542543196210) (lf 1171595)) (node (lf 33538124849165) (lf 10469621788) (lf 33538124849165) (lf 33538124849165)) (node (lf 15034097864) (lf 1004417075508805644) (lf 15034097864) (lf 15034097864)) (node (lf 138554371817700) (lf 6789140486433576091660) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838659591) (lf 3178869) (lf 115461338054716) (lf 5838659591)) (node (lf 135801968418983) (lf 14630469676) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 936852082962071612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 129751768203276) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88521223348365) (lf 12215148598) (lf 127557308317776) (lf 88521223348365)) (node (lf 1663171) (lf 102262098198586) (lf 1663171) (lf 1663171)) (node (lf 123709890896033) (lf 122610311397468) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105583) (lf 8707908119275567382548) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 286727) (lf 3162371) (lf 8707664933691781955620) (lf 286727)) (node (lf 778267) (lf 917539) (lf 1062970466124005468) (lf 778267)) (node (lf 43435608825863) (lf 16643981388) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990887) (lf 828743699054886920) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3326257) (lf 97867943788586) (lf 2885787659)) (node (lf 3825541157) (lf 9150593946049359642640) (lf 3825541157) (lf 3825541157)) (node (lf 51132458688525) (lf 117655261069390) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835899561) (lf 909834881834975240) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3422724115) (lf 3490135) (lf 8707746009480191049784) (lf 3422724115)) (node (lf 167133283942416) (lf 92364077367336) (lf 167133283942416) (lf 167133283942416)) (node (lf 133605361377491) (lf 945837291984273428) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991999184976) (lf 8707628891700623392780) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10330428900450345598984) (lf 3359103) (lf 114362363281476) (lf 10330428900450345598984)) (node (lf 16711622809) (lf 117653516173356) (lf 16711622809) (lf 16711622809)) (node (lf 51133398229021) (lf 122608700784708) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980599003) (lf 7231925398996240449556) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335443) (lf 3440907) (lf 7305793448880598712356) (lf 1335443)) (node (lf 1318945) (lf 117658683621454) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 136353804124246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 909817289648668680) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3506491) (lf 8707746001783609655338) (lf 13624500363)) (node (lf 1044936279962468516) (lf 102264782405656) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465414) (lf 1117015860944175200) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7181262891) (lf 1062960569982205960) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944596496403) (lf 3539297) (lf 127555697705016) (lf 15944596496403)) (node (lf 12416606373) (lf 123156577386536) (lf 12416606373) (lf 12416606373)) (node (lf 51132995510293) (lf 945846088077295652) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306045013) (lf 7453331359479384997900) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10537361555) (lf 89619862257680) (lf 1062957271984472132) (lf 10537361555)) (node (lf 138001260109995) (lf 1135030259721961516) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766869) (lf 122609103437898) (lf 139103053766869) (lf 139103053766869)) (node (lf 68726792364093) (lf 846758101591228436) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13221601413) (lf 3490073) (lf 909817292467552292) (lf 13221601413)) (node (lf 417827) (lf 79170072051728) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 1135017065582264392) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 936842186350477320) (lf 7449927719) (lf 7449927719))) (node (node (lf 702640716170477700) (lf 3293511) (lf 101167015591986) (lf 702640716170477700)) (node (lf 7315234859) (lf 10469343260) (lf 7315234859) (lf 7315234859)) (node (lf 44535388905489) (lf 120952655151112) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727060930637) (lf 6272559594774731063308) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525703317) (lf 3195245) (lf 7748524327043827548220) (lf 117108525703317)) (node (lf 65424633258023) (lf 963870381587218476) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 11409285162) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 111060070252556) (lf 16712130775) (lf 16712130775))) (node (node (lf 51131384569877) (lf 13087604776) (lf 8707800062571324244042) (lf 51131384569877)) (node (lf 16980091067) (lf 8265123229802647207990) (lf 16980091067) (lf 16980091067)) (node (lf 778327) (lf 14967079004) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 8117504222524730900500) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 22541129293831) (lf 3326245) (lf 6936804525309719674918) (lf 22541129293831)) (node (lf 56628540137479) (lf 136349106503696) (lf 56628540137479) (lf 56628540137479)) (node (lf 99739700883462732043010058) (lf 981901273039798348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243881) (lf 909828284765110280) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140973577) (lf 3490127) (lf 8560235103986494619698) (lf 1140973577)) (node (lf 90673421238057828838834188) (lf 10469900316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123159329702032) (lf 1044912086343999500) (lf 123159329702032) (lf 123159329702032)) (node (lf 16913375460) (lf 7674584201973245181964) (lf 16913375460) (lf 16913375460))) (node (node (lf 12282175639) (lf 3309941) (lf 12617416764) (lf 12282175639)) (node (lf 1107986675685277846) (lf 16912449580) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003542139083) (lf 14966816828) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710125199416) (lf 8707908114877520871436) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 103914386137229) (lf 954863187500105782) (lf 990906275016179792) (lf 103914386137229)) (node (lf 97926681115943860034904130) (lf 1135009369001164858) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9445746397716005126304) (lf 738667307118723080) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2056415) (lf 91270471270436) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7453313358275015016484) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 16643981347) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687883271) (lf 15033172046) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925315) (lf 909808493555515400) (lf 1925315) (lf 1925315))) (node (node (lf 2885902347) (lf 3277107) (lf 8560118005998136262698) (lf 2885902347)) (node (lf 57727112224777) (lf 756688303235072024) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 1117015860944044110) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425576) (lf 990899676335603720) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 82814444134824463330082835) (lf 3539291) (lf 8560181064089500958776) (lf 82814444134824463330082835)) (node (lf 11289920813158002606098) (lf 1008898681950535720) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8043744303020015894674) (lf 990873288258060308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 8707664920497642422284) (lf 7852679219) (lf 7852679219))) (node (node (lf 828750302635278484) (lf 3473791) (lf 115461874925636) (lf 828750302635278484)) (node (lf 33539064487979) (lf 138546787237932) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 1004423676470984774) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846250203) (lf 7748434233061047418900) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 872488965) (lf 3326221) (lf 8117450188125295378468) (lf 872488965)) (node (lf 2214797329) (lf 684626311150501904) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 136354072559706) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 1044925280483049480) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3326269) (lf 7748542331546732412970) (lf 42333143932939)) (node (lf 10994520700901422022666) (lf 116558433779736) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535523156041) (lf 81370235961352) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726059) (lf 14093533192) (lf 15906726059) (lf 15906726059))) (node (node (lf 10182728842672787832836) (lf 3260771) (lf 8707908139066776682552) (lf 10182728842672787832836)) (node (lf 12013838485) (lf 900812291967615016) (lf 12013838485) (lf 12013838485)) (node (lf 121510330785989) (lf 990882084351082532) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724918087124272316500) (lf 8707709956493916209164) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12550627475) (lf 10939990040) (lf 114362497499206) (lf 12550627475)) (node (lf 1126003273486450842) (lf 109963377180726) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890928797) (lf 1004423677142073424) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672121417788) (lf 107762072190996) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 882795696851353733) (lf 3473693) (lf 936838890231824420) (lf 882795696851353733)) (node (lf 1466531) (lf 1116971880478507024) (lf 1466531) (lf 1466531)) (node (lf 114362699792580) (lf 1117002666804363336) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577798375) (lf 1062942977795899400) (lf 16577798375) (lf 16577798375))) (node (node (lf 85771571798148) (lf 3162443) (lf 8560136024794692288562) (lf 85771571798148)) (node (lf 59927477723179) (lf 85769423519772) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192777) (lf 14966226952) (lf 62128917192777) (lf 62128917192777)) (node (lf 68726792233005) (lf 7305577262904345001996) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312389) (lf 3342701) (lf 111063291478076) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 12482723884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 14966734898) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 909804098328018956) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 548908) (lf 129755928952906) (lf 85837127663781805736280076)) (node (lf 516155) (lf 116560715481146) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 15838576735) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 945837293393559572) (lf 1056863) (lf 1056863)))) (node (node (node (lf 22541666230281) (lf 3260711) (lf 103365233573926) (lf 22541666230281)) (node (lf 11342766215) (lf 79170072313872) (lf 11342766215) (lf 11342766215)) (node (lf 128657491845314) (lf 1008923970718318668) (lf 128657491845314) (lf 128657491845314)) (node (lf 66527500738633) (lf 1062950674377408520) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957257) (lf 3244369) (lf 11946328114) (lf 5435957257)) (node (lf 16040386703) (lf 900805694897848348) (lf 16040386703) (lf 16040386703)) (node (lf 63227757764691) (lf 1004393986301149204) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584211023) (lf 8560027917512914272268) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159239) (lf 3408249) (lf 1044938475428446268) (lf 12282159239)) (node (lf 31339772715033) (lf 1008916274136809516) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956933029675162) (lf 1062972120223285308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315186360) (lf 90169885884436) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6936696433977169445004) (lf 963872585778118714) (lf 120960372670546) (lf 6936696433977169445004)) (node (lf 97926681115943859833552900) (lf 117661166649416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 882782497342062600) (lf 942181) (lf 942181)) (node (lf 1153058960071049438) (lf 6936741473815424745508) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8707691955289546227748) (lf 1335429)) (node (lf 1826977) (lf 16913031292) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 117661971955796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 1044916484389896200) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3408183) (lf 7674692304856976687146) (lf 9597722763)) (node (lf 57728185999369) (lf 900803493190008856) (lf 57728185999369) (lf 57728185999369)) (node (lf 59929625468997) (lf 9150566961834990714964) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117020815994978472) (lf 909835981346619400) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14161191059) (lf 3342685) (lf 8707773031077955321912) (lf 14161191059)) (node (lf 16308953267) (lf 100066832859176) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 122605479559188) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 7453313345080875483148) (lf 16577880243) (lf 16577880243))) (node (node (lf 101165808427158) (lf 9663963152) (lf 127556503011396) (lf 101165808427158)) (node (lf 67623924949019) (lf 1135023662652096556) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725718556749) (lf 945866978798223434) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727732084845) (lf 101165002326036) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 7674737337554715590692) (lf 1409392645)) (node (lf 10805813393) (lf 756683905188560912) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874309) (lf 16643981424) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 882796790993436680) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3195205) (lf 8560226092389193351210) (lf 42334217805837)) (node (lf 12550758539) (lf 10201464856) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412361) (lf 103358321360904) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772246187) (lf 15570108424) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981046451145187332) (lf 3506535) (lf 7453367414664683094076) (lf 10182981046451145187332)) (node (lf 12684927125) (lf 1008898683024703528) (lf 12684927125) (lf 12684927125)) (node (lf 120960574963908) (lf 1062972118612672548) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121147479) (lf 8117450174931155845132) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 10469531676) (lf 127556637229126) (lf 14698373275)) (node (lf 33539064438813) (lf 117659958689846) (lf 33539064438813) (lf 33539064438813)) (node (lf 1008927827197329564) (lf 14966997074) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067049149) (lf 108861583835156) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4764803079) (lf 3440927) (lf 129753378816036) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 109960827043856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127557309112516) (lf 1135017065582559304) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040911015) (lf 909824986230177800) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723143) (lf 3375437) (lf 108863597101106) (lf 5301723143)) (node (lf 7315234853) (lf 7379535384781250838556) (lf 7315234853) (lf 7315234853)) (node (lf 101553901350691461298487368) (lf 765688908842614796) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110016824881924623630434348) (lf 8559955859918876213260) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1237015) (lf 3441009) (lf 8117504244514963456060) (lf 1237015)) (node (lf 135802102669491) (lf 622636) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 1062972119954849848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 8707800028486463782924) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 13086867500) (lf 8707908148962381332554) (lf 121506572230805)) (node (lf 614467) (lf 136351925076026) (lf 614467) (lf 614467)) (node (lf 12987084341976450695200) (lf 1826932) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 909407) (lf 9933062164) (lf 909407) (lf 909407)))) (node (node (node (lf 79790579942186610048679940) (lf 3244331) (lf 107763280150566) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 954842291477528592) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 1135026961187029068) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500509225) (lf 936852081955274760) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87970662170764) (lf 3277139) (lf 103366441533496) (lf 87970662170764)) (node (lf 15973269646) (lf 1008892084881031196) (lf 15973269646) (lf 15973269646)) (node (lf 102158438002440724053245970) (lf 1004400583371014164) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 6936723446222775697420) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1253401) (lf 3539321) (lf 108864805060676) (lf 1253401)) (node (lf 12416639145) (lf 5235114028) (lf 12416639145) (lf 12416639145)) (node (lf 53332555817045) (lf 1004413780731969604) (lf 53332555817045) (lf 53332555817045)) (node (lf 140754200363192) (lf 6567806583544469602324) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 8117414155484147122316) (lf 1597518) (lf 990907374527807570) (lf 8117414155484147122316)) (node (lf 125908377182341) (lf 136352864600136) (lf 125908377182341) (lf 125908377182341)) (node (lf 942187) (lf 945832893064773640) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 7674611236765148987428) (lf 8658067553) (lf 8658067553)))))))
set_option maxRecDepth 524288 in
private def p37465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x433c38b88651022235c4488639221218ec31b913107b6406c02482490c42182c30486070c0a0fcc1fb92bd2532147c29392952256447428d86a70ac211cc009809b063242541ca82c6902f21b440f88c510d6206c4b68869102e2544394912f0c7244241ed863b203601248998637226218843d582e9249a0fdc37092950d4e4472926c729225e44cc31c91090c6e44c431086090c0a1224953849f223a44b494a847d255a15ac38a912a8eff1ca48978639221218dc898877f10e3122488e92a7252d1dfe394912f0c7244241ed913325120cd47cf47298c4239cc957877f20360a5c3949071249a204443892d2a5171c1436d4b138386171240ac4e50be11ca6739877f20360a5c9578621102a18f489882df04be21a440b895110ca2044498928b223a1a9c12486690ef644cc159870516361b6c396872916264b141fc8671161923260e185610f3a171240ace730efe406c14b8249255e188413088c91ce6442422192af251644741ef91330c4221b440f88c507e60fd424584870a3e14cc29388151e4644b47cf912b00d6012c0f892bb0aa205740cf824301ad2326739910908864abc945911d07be44cc31086090c0e205403588c910da207c46283f50a3e14cc2938f9f22564aec28c48c99ce61dfc80d829704924abc3108260902b39cc88484430efe406c14b8249255e188488a805f249a204446480eb0106209440a886704c14936124886504c12326739911500be19a422d910908864a2c88e83df119249342569290a5a7092c326828d00ba09c23bfce73053a4b4a3bdc77f0fca1dea96ac1f501a94b4e31f91310c824424945911d09121c141338b38a55f00f401d92af22114a961248260a53b4ac4434529b920e2644425528ba5164a5e304860508f54a56299852d0a4e3e7c896912b023e4a5a945ce732266188401480a51e4600dc94a910907b6110c94d928b07ea4a9494b912ca53739cc0528f23006e02bc84a929b0c42231440f886d253a44c431f901b25a30a5c12f529d9182205c4198e73252a44240528f23006e022c953929ca52b39cc0528f23006e02bc84a929b049a022c01480232266188430486030c8218f480d9131052e1aa412f886510d2204440b8931106625449669123259e44b494a912b07c21c54300864b222a113421552958c12181c29b9294a59f1ea425286e0a59b00dc24e80f301854a96250848725494a5e30486070a3e149c94b52cb8f8e1baa964c2930592097a963c94d130224c2962c3df0d4e1802961c7a90a621ce2950c24900824a82960c48b22394aee085886d103e2314432881111f60f6c8998621023a047c867912b0e2e149c27f83f50a924aea95fc24905a2098a95ec3db25120fdc7cf8527023e44aa95dc6090c0610c421a842d22292116461881b108a04f295cc0cd03ba079c11652b7875208b295ac3f30dc24ace46092b192e62542957c64120354ab63d58738a5570b7c898529988624a62954c29304bd4a9e24484a3254b44740528f22a547206c4b68738a5430bac131529f8eb605ec1b7529d9ce603c417280c2a5370b6416991310c7e406a94cd29b2532445294dc02d0c06008c2155299886e39ca94bd12b252b15ac28d529391ae260445e529189d6448a947c0f11ce54a3638286dca5170f6c1f9803d1ce54a2631880470a660fda943c61b0c0e1022942c52b022204f2941c63304c54a063ad817b0ab549fe11a82170bbe216c4c88922a4fb04f493dc86b24f3256c422485d842e244c4c4885ca4ef013c202527582c61cfc939c18f24e31db4937c84f125a25f2936c21d04360bfc3f88370a4d71adc30f802d058d49a61ec81610e820d5c3b69267913a26444ba4def9bde0b7c16e8e069bdf37bc1728e38a4cb028c06645f18ba617c27d7c3e71f5d1b8e32d82a506c2019c13e46df8dc617d436f52638d4e12343704faf8d7e02bc23d4fa59f5e0ce47d252618f320ed292dc007000a496a92fc11b023208b2471c8911302259a3e9c8e310e11f463e887e30fa549760348032a4b71c5c18b525982de0e040cb52498dde08b2467c921119d21ee924887aa4af260446b525590222322471c9811285215e42b896311c5494e4c0887aa4a305c411650a78d521a9c853524f903623fa926c64b0839490e3428945902a251244bc6392485224e40d889690e721cc4c188929e8300f401d8037006a3d047758eef24863bda925c6e111ae49264c0894ca48f260c43952458c76190431f91aaa4870f8c229840490fb21cc4c1887ca4833dd4809833b20413d067a08eeb0c723bda91fc98110e148f644a887f92e621fa7a0c63b0c823d0291dc9291073258c41c5239847e032c0fc46ef82ea05e401946eb8dde1814375417782ee05cc019523782da05ac01952358f1e06d42bb523380d609f2918c8a913222612917c2df05ba0b24787522da0be0b94779522b85ca0b348525229a452447c2519104a4531244245910ea27f128c89f5227843a088c0fe5225886a110c751425f8492097a911c7e3244306cc1db521f8e121c348ba521ba436314c90e8c4909ba29ca90ec4d70982319a90dd21b190229f426c8c4aa437486c62e84d314e9486e26584cf096e2a0a629c4cd09a212ec62952198fd2018c033822ca42f013c2045215807200fc0228deea427484c7b384a12409484e251849f1ec5) (ReplayFast.packedGroup 6 0x20429dcc0530a7a10221d2c3d707490e861eb83a087470f5c1d145678b9a159a2a5c5cf0a9515362e7854c895f174425744b38ba212ca90ec4cd243911be1ef846e88e70f7c239446d87be11b2280c3e10a014ede2e585de8bb7172c2ed45dd8b9617729cac3e327294dfe151937ea6bf174c9af521787c6485a9adc3e326b54c962eb9324a6cb09549b2535987d24d62984c63926114bbe33292eea63b1abc98e52e787ce4b9a97cc72525f14af61f392bca5130f6c94452a18c5e4a82948c24125214a561eb9294a5af0f9c96b48d787ba235a943c04f250d08061f18200a4ef0f8c93b52bb8baa4aea91ac5b32469101e1f18406880b0f8c20245738baa15ca201c3e3080510261f1840888030f8c200447987ce11e223bc3e708ed14561f4851484fb094c13e42c784aa0b1a28ec3e90a39145e1f48516885b0f94216455f8bae157a2aec5d70ab9156e2eb855a8657095c195442f87ca10ba215c3e50855109e1f2842688530f94214447b87ce11ea23ec3e708f9146e1f4851a8aaf175c2ab45598bae15622f6c5d30bd915ee2ea857a8aef17542bb45758baa15d22bcc5d50af117ae2e985ea8bd3174c2f445ef8ba617ba9c6c3e527194ed631f92e8a6ab0fa49aa534384aa4d0a940c5d725014ece02788968dc7094c371527f821e0c5c982813c90a7172c2ef89251312214c1eb81a724fe075c06c80b301fd4ec60c593af924e21364bd884ca75b09f432f82fca75748cc13e865b08b54ea602383f4a74f04f49d2d31707e9243e496890e914325ec45053a380c608b29d0c243020d4e7e39b939d87ea4e6e462896ea733043c9b35397908e25ba9cac63d08114e4e122819ea72301ac22d538f8fee0bdc116538d80d61994217538b84ae1e443c5832aa71303a4073803287eb0f6c1fa53878b6a17b2971c4d125c54e16180830314d94e0e9c1852b0a4e3eda9c1cfd30a66465a9c0c78f0b661f329bfc2510cb64bd400c827ca33314ac8cc537d9006165c9b88235125e075442cc8bb10b14dee0d6878909ea159a9bcc243032d4dde3c883b48bc7172c2f153758cb61a6a9b9c92712f325ec4bc53718b9608d42cb85dea6df4dbc54c837b163d4dbe1be837915594dae9b5936f039e07446f6536f9c3a072c701536d8cb61a5a9b5ce111bea07347424f578912128c7ab53158c824c528ffc109117946a67f291a90a5247fa9b4c7e50fd61f229b3c3db008e04ec98b83f4a6bb4d745605351a6a22bc2211c5d70eae108c2ae536587ce1afc30f5351a6a22db29b1c5d3048a20242f65361843208840cb535f848a17b2441c8b911054d765998377178d4d6e02a8408a6b3047c28d5357865600cc15f81bb07714d562ea85d70a294d4e331865f0fed0c5e1278316a6a30efc5ef451987d2047c28c534f8f220eda9a6c6a9049a0b5c926534b87d214629a4c63f01ad1a16325805f0d0a02149a3c9491057248441553458f220ee29a1c6bf015e0b1a9a0c5b909e13c1e9a08f07059e3cda9a0c2e305963c3a915c2e124554cfe3138684a67b093404782b6a6770bec99cc6fd0df6187a1f8c3db07e14cde126808f05794cd6217845aa6674ccc8cf843d22fd4cce2218437237d4cbe79181871db94cb6996932f1e7e12247b6532fa65a4cbc2438f42a663110c31383f4a65f1234996cf551ea2127c79c51898936125c2429188a65703d407b8df2a6531fac3f1877c98fb31f4643858319013c0614e82891e014c9e722828b1d914c960b8855aa647123c24591a6a643010c98d531f843208840cc531d849a026c15e531b8c5a0fda462c921118949ee10c8221033d23fe08880450a564a0c93d813a908f248442342618c66092447f88fb12b62604435896704c24c661be8736a62f231c424c8b910914c5602a80d6a627127c2508e06a4671994919531187b6125431683f2a61f18ac3d586e0a61b18bc354824d011e4a8415d930ba4a62192984c63b0c6e40ea983c70920654c16084883ea6074b6440387f6a6030f942eb842ea5ff091c13552fd8ee21dcc3fb489181360aea084c9811121040e084821d020506860d086330c5e46ba0d0d03b0c5640f20cec19d0436068297dc1550a8d4be6094851c86ab0f641aa52f78efe22fa97ac63b01ad4bce01e83f2a5e30f94032842ea5df0d6c91952eda31e128c7ac52eb8c764ba602680d6a5cf029423c52e58bae1bbc01981af04594b8e26e84c514ed4b862e585e103a64b7e49292dd9312214a96dc171033d4b663c6878b0c3d2e0e2c28b8284d7039408340d784a209aa069c0d30036035a96bc0a508f548ce1299232a58b4b5c8ca92c523094b5e96b848b09123d7a96bd1cf09463d2a963c1a90ad14b1624884891e754af6052847ca5771e4c28485769bfb3a4475a84a31bf94abe957919509423d7a957c49f094a3cea955cf5b23da128c8c852a78c6e4a6635a86e8925724b449552978096497c01952958f1206b41d052918ba616dc2f6420180a610120ffc1ff04320802926c601258e1b82867c533021e04f24a8c62904c1235e3288061083d21c6121819e904b0a0c40fc25f1037020c40bc8670eff260c41247298c421ca4897863b0c72406c884824900921dfc1318729225e18ec80d86372555204617482628eff1ca48978639221218dc89888710e5244bc899886d103e231440b90ff0efe)) (q (ReplayFast.packedGroup 6 0x69c1e18787189951fe9a182550af602ac0dc82c70c2e00ca916d22d05be0b747b3547d8da21ee2a3dc17b0abd51e63c292e0a8ef08e40c754758e7e1da25a7c16102c62d3aa35c16128d5049e0d781f68247049c091822ca8e7475c7b3848b234151c62818556a8df140c2a1546da42646720cdd3db02de0cd40cd4b078b32166c2c98b06a8d7200c9fac23927e951a600c802301a9512612085b70bd5504e0d9822c995f06cc1dc4c9780f2504a548c14f03312a3e5478caf1522131c64c4a8f951e13742648c96951f2a3c2628a86a68b05a4a244c8587a24d12626c8a907451a7e34f8c850972326234fc4d109ae313234ec69d0c061a7aa33c0e904f60bfa0a2c14502a600caa32c5030ab5518e17c822706e5518603c818ea8bf1af4163545d8c824ee2a2dc20b074551663c287b6a8af063c42788a4a7ab4f540ed545585f20afc0bb4325864a4e22a29c4b128a323b449447b58b2a08e43da544f82f615723dad3b7259e1ed249fc8a7127d4b863ff92e0a89b4e2417f544b87d20f9c2ba54498e920d529fbd3f711d523c641e88f0a88f1f943f39440931b069c3c3898d03ad51160259264a8872514431543f84ea0bec17c87f1287d510613a82ff287f089c1b8543d88e612c2a1dc0c3106e231aa1cc945117d50de1368669056150d60279394a86745bc7d48533228550c61118106a85f1984216540f846a04d4a079370a85b06d42d681fca857091c40485f0a8530b5484f5427826a074aa12d3ef07e94f2e40493caa84708742f85421920e248c2f1541f84f60c94019541d8c761a6a9dec8092779506e06492e581964b929fdc1a727f550660d781b10065505e13682b0a82b05c42ae53fb87864feaa09c161031d504648988e8a68b06cc9a2540fa75e0642a06c83712ad502e3a987f68e3f1c7c3fb5409928a219aa03c7990771501611e819ea8071e3c2d587cea803203c4328262a7ff16743ff85e0a7fb1fb41dc53fb8f0e0e8a784c2dd1e1149462eb925091ab235449453f98296050401953f7921615329fac5e3275e063a4a7c945129d4fce0278402a7e30be417f86fb058d4fbe43788c6a7db090c9ee93eb844e065a9f4c78908c615a29f3c17706e14f963cd857aa7c704d40c553e1881a1d240b4854ca7bf494c15d53dd848603fa9edc16f06dd4f6602580ce86531e540db832907754f5e09a8fdca7871b3c3fe85a303521e1423187b7278615a29eac855109a062a4c6c7b710b321644c653d3864a0daa9e8c21d044e06629e7c7ff0b321b5c970d2e10bc14f3631e8400a79709042dc85eea79306d42bc53c78dee12c29e2c66508594f0e45c898aa78306fc3cd8578a77f039417e53bd8b724c8a9ddd2df03ad4eb60d381d6a757029406a539f83ae4e1e96f85e0a6f71e3c2bc4815848a20529aec2470bd94d5e2729331848e17c2991c2410bd94c8631c8400a637493c461530d9216152a979c227033d4b863db92cf92b22492441c88310bd4b260b1818aa58f207442d493b842e24ea961c631273d4afe93280cd01ce0be295cc0b30205214e11a8852a56b095c9ab52af80964ae2955c3db25694a0e12993aca4d7094c9d54685887a1a12934c23525c1209601d88248bbf200c2ef50cf84aa49aa4cdc62b2585266631992ac932f18ac967499586f649a24c9d2af255526462e99386931f17349bd498989224c8a4c3c4a32641260e01e933093034dbc9ae48ff849223fa4bdc3db263525ce175930c92db0f6c97948918d5e22424b1c5cd258d2586022928292a318cc95f492d84922542490c047219d245640387cc917718a4964425b8492096a15cc24d05710af612682bc8577093415d447587be11d22f0c5cb0bc110661ee8418883f0f7420f435787b20d5a139c24b04e509c6125827088e30f7c238435987b20d621a9c3d906a50d461ec835084bb092412e42b7849a0ada131c24904c50c661278318862b093c18a43f387b60fca1f7c3db07dd0fde1ed83f689ff0f8427f441b87ba106a20ec3dd083910861ee842089fb0f8427e45698b9a15a2258c5d1096120f645d883c914f22ec4534217925a085a08bc92d022d239649688e491df24b447748b9925a2452427c92d109d005e45c8016916f22e445b488f9172223a437c8b910dd20de45c8836905b22e4416489b9172226a40ec921103920d6490883492032484480495b92c62582476c96311d923564b188d4926b25ec49a482192f62082482c97b1209242e4bd890a91a725ec46949599312261a489c989122523864c488e09157262445548859312221249bc991126d20be4c8882e920f264448348e79322239a454c991115122764c8889c9283256c4b6491d92b62472459c95b1165246e4b9891a91ef25cc47b48d992e62362445c973111520ce4b988328df3260c37c48f5930623d2444c983111121864c08860901f260440748fb930223ea3f0c9970fc124fe4cd87e0927b264c3f0493b93321f8249cc9950fc124de4c787e08df3256437c46539282194a49ac93d0ca524ce49f86528c0324dc3004931926a1802431c9330c012186498860090bf24ec300485b9272180210bc861042d20f643182169077217c10b482f90b6085a08bc83d022d208641d8116813b20bc04e40179042005a40ec81d002d206640c80169027204c00b480f901e005a408c2490c56) (q (ReplayFast.packedGroup 6 0x11f46fc8dfb0c961a9c2b186011c06250493c8739250a1e7458946cb8492240c92788fb10de259c49689610e721cdc33986cb0c012dd676089018e2a0444950886510da21ac47d8847128214049428739133615840e1879d0b8a3af2188c7150222181431083e12b4e2dd41888249052e4a94432886d10d623ec42388351282140494287390ac2070c0e6879d08fa171490291d305d601c2188c71502221814310860307c2417c803824f0622211c48092852a0e10f402f8c47016e2072803c605200e124423d9008ab57192c21e805f0839401e3018c47087a10ac8034311862220fc47d95ac862325bc38a87370ec21d9c82f87390f3e56bc08883e1250a04ec0e281812b56493c8068899049e0c5c18c83110ce619fc30086c9188d0c4643c8311111b193402e8270862322341ab889f11560e8c35482d9011e180440c866b00da0c42ad7d2ad039625bc4239284a66f1aa416c9336aa0f13fc2a4842d20812dd630186212a0e1c5408895af12ce25bc47d884709fe4a1409d854903962dd40c3842d087a40541969022ab5f180c31095070e2a181439b87672b5a240c42492850396409c196872896eb311c05f8b74ab5b1c5408895ab89fe14042a48561085a11f482f90492082124421e8c46aa0f1c5408883e104920a5c952886510da541c47d884705d613fc9428549017e10b4623843d2381569e38a81111de60a5c952886510da21ac47d88471282140494287390ac2070c3ce85912b4d56a61ad827cab4f17147b155a3ab463da2ad2d58d04bd568ead1920c9027491c40955a39d860444310803507c2418412482eb052e097c432886d106a568c038c0910922203c0618071188d568e5ba843d23b2565c8e14471892211c2a83c86d108e04eca83807316e9541ea838b80ab430cb4159559f9fb6482c0888621006a1c54904905d1eca3afc12482eb2b3e2584280886d10d615844238941250a1ce44cd81c30f3a1714901559f8492240c47d884910de259c09d8961254a1ce436b807d188d5676424813aab371fac3f287caab3302b405783b8a8f71d6ca3d55978c0a180c215802308f5565622f8426a49702443538491249611c2ac9c041007637daac8c271061a21d64458874ab1f4c6c1fb558da48e219aac5c56b26b156264a09587863224841e18738ab0b18cc38b92a5062e560e0848864ab03075c3b6897910a955f608a957caaff18d40248262aafb1c6c280557b89121a9c370557980260c62abbc94112a555d618c889b9136217aab9c109116155c64629288aadf203c41f556da47e09c2ab5c79d0dd555a635486dcaacf00a400e80d0aacb008c0685563803a00a4067556187ee557e95986dcaabb00a406a555b8c6e1a52aacc4412a7d4ab629587152559555e35486daaaab1d9c39b555385d6097a4cbc6a9132d4a7612e929d0db9554604193470d05553e3868682aa9b1c14aa5c64b0d05552695293ef07e5551e0f780d4aa8b2edc1bd8bfeaa87070c06755418c6e1ba2a9fc03d07ea4bdc04148838d5e220c98e553d816e203aa9dc37b168954e635086e8aa6f20aca9255358c1a1b92a99c6032a631834374552f823a0caaa96c16328ea54ae937818aaa531ad496b55278386171a9ccc5332731549602f8084a96301140c382952961548e3648860aa435094952551f8e0a1a0aa82d50509fd5476432825caa2b1aa44304bcdaa2a2f32a8dc86f1259546600e8408aa2f183423d551586f6303aa89c2971259544692788ccaa1f00ec4964817902e097aa86c3a12639542e93c813aaa1303ac275550790ca21b44078847016e04f2a82c90110d9540e40e886caa0318bc131929d24c553fe01180cea9fb2194436886924ae20d495884710186132436e54fb8c724ee2a7cc86d106a0312a7bd42504c510663258418a9eb15ac95e54f381224b32a78c091018953be251928ca9db2294427818aa9d721ac4a08732a9d30f4c56754e782521c9419554e58d6a1b92a71c639242d538695886daa9bf30fca6ec37b1789536e0c38684a6331c5c08794db062e2264084884712ce4c6409d54db86ee0de409d93970e6d5366311928ca9af023c06254d5872e1aa499b54d3906621a2a68c1cd0279533e21e864b299b017c20f54cb8cb210b2a64c71b022a13faa63c2630e6e53164a0886aa9871c5c39b54c187ae1e1c49b54bfa7de097a391c25504a60bea38fc7230e3d52f63c387b6a9771adc37254b989463edaa5bc171033152d6276845ea8a708ec06d94530bc552ce01d82950c6652c604294af902e4a9292ec22d02464972a56c1bf0f3615daa55c8070ef152a6405877881c303840718032a94f16dca52c80b2645528e0d38787074152861198923125220bc41c81c501f148663f3921905fd527e11d84d90bc552763a4816906ad526e2ce81d6a933058c39f854aa92f4ccc7605495914222b2a49d02b05223a22a48d41301a9523e437885ea91b0c4c1a3548b807624b440b8088931b0f0c4c65489a9120a74148901ca91339d41498e26925f178ca4188a7125d521e0bb8033063a0dba94bc0a304aa4a5aa42c0a301a92c0e26b84bf16052bde2628af6a77708d40d4858527764edaa35c37b28d5520e1bd81610e820d5a77bc2e505be3bdaa40c2e505be3b9a996cf2705ba407a909d06705ba3dba4c4d32d1312484c8c34c4d92ea) (ReplayFast.packedGroup 6 0x54261e987caa9fb175423c84770036037e302840881bb037406f880ea873175c2ea8e5ea78b0124a5f83f6a60b12841fb4c8d82762a2e9cb873894f3174c2eb8c8d151629e425c8a80991b175c64684c709a6318a646c5d30bae323425e8c76904f20cc4135295902e022293ac443087a361c6ca8429084e00643018404928f25044a350078bae175408f85169d3f1c5c08783f5117a231c46181091092562272fc3e925f138be2ea8e218d6a11da70ec79b037e0ee270bc6a70c5a558270ac7190f0e0c62589c25304a20aaa581c06b27892bde2e585950e5a177c9b9876895eb0f3c9a7498b96062bdc57a4973870a0dc247fc10f0e2e04ec365d30506310ffea1c8682838f0a74a8f40b7962602dc761871507fe147c01a82490c6625cc8038e1d038e0c4c36588ff05a62584432886d10d6494c47d88471282140494287390e6e07140e687fb0f0a1edc4c58985117222a4a8685688d971c541fd851f006a006c950886511f614042b0847d04921b2c75448ff838e00d44b98ec30c660ffc28f90071c3a02dc00d8e51058e0e9c74141c792e63b0c31983ff200e02dc38a83110036071c17582d311fd383e1ca82c691ff147c7328e51058e0e5418c810912ce1ce43ce86ed1d81071e01a86330a3e092438a896111fe2194436886b247e042447d88471282140427f92850e721cdc2e68163038e1e143fd873f1cca0c6418b83d706f649d40c7884b113a241c49b949d0a9a193c1428e0b80c209c24b9c05312e502de02980b712e7044470d40b787fe3b0c4b9871507f6147c02a8053006a006405b8e091c2e092431980911c1e21947054e0f8c1a1a841f088fb10c2203c27f8549082e3852705d2a104c6388416986b71c1502de5898ec30c660ffc05b824f0d421c5428f803507c20b744b088ff10ca21b4435810911f621844238941062e13fc94287390e6e0dec72f81c70ff6192c93a40b79c1e2c4c3198055016e38bc4b9860d0d421c541fd851f062200d41f0890312e2217c27f87370ebe397c32584171d3e258495282d304fe1a6c76486b71ca93a7e3068865101e0244757955b1d59397e1fd80190c1a15242168ea29c1f2c4c02a80b71c5e21bc7074e2f8492093471c86b71c4902de02a80b7049238ca05bc62b0d421c541f08e2f016e2182717c05510ca38cc0b3c2eb12c102dea8480350c5656bc4b9860d0e2a0fec28f805500320f8447d850109fe15242168167016e203c20b8e2d1d3e1b2e17584910c56258443694fd106a1b2c75840b7812238bc72f8e7d1c9a3a7c93e83a7082202dc5f141678b9a495c1eb92950f1206b445788b902ce203c0488e2f0ad2073493e416782ce105c7168e9f24fa11c40e380df042d542635082d92a120b64126886512c22c4aa84c08f27bd25ce58980530d7e1ad4a8481111c4225cc70555098a3e18cc00c803507f61c5435a86bf2a12092435083e110ca218447d860d09fe1524216950f12e63942a87ce571d4e023c20b880eaa134a8413182d31cad541e18c923d266d53f604886a729f9541632c842a9c3b0b9c70e527da4fa4a8270ac42d1c290ffe1ff9006a013544427e500780a6386a464c7c729750ffe1ff88c91d853f260e59284919323245894ed78ac631ba464c52b0e2a04441888035049218cc4648ed7250a20fc93c884711f621ac4b7850112c21ce4169879d0dda1adc35a8e530ac6393276bc8c9039a3af2769c3cf058d232612480351192383a766c6b70dd12326319852b0e2a04444644e1d839649f41314e118d6a11ea1ffc03500363b0c1ff8b1380aa38ca1ffc6330a561c5408883ff16263b1470888c990ca21b443588fb108e2504280928511921ce2708c2491c1f0b744b04b13849214ac38a8111039a4a1441f927911f621ac28089610ac2158c1698eaf1cae240635f847c87ff18cc295890087fb21bc9504311809e01540298035003618f41fe83ff0c7201c4188852b16263b0a6f6c49d0e061b72589c01b006a0c442958b131ed1311eac183189627006c01a83110a56418400d803506222c4c295920c96eb01b40604b13803600d4188852b24160a5c31082eb04be21b441a8b128d9754243654b138a56181423d91d901e21b2e048849101850c467ed8e1b0c423b74188860508f63f02336c1b50af50c461888fdc89f70a5ca8743119eee12443538091052e0bac12f886510da21a492b8835256211cc96680c3018a1b842b0858901d6070c3ce84eb0b8a3f3a038c6070c0a18843018035003a006c00c83e109e6567c18886cb00e23b847668ee304921c54a89886510d6494c4a089991da60b7c23d8ed90d4e21843258ed7085a152427d8ed10cda3b3c98e9281072a0caa336c607003a0e9c940832a80e301c47ee44fb852e1c5408a95052a1d01c630286211eee2c4c038847b1f9101c614b82eb04be21a4958886d106a219492b824907c20244353849100e219b427d847296270a5c175825f10d24ac4432824907c21c5423d8fc10cdb1a9c24888610dba19b4623447181221a9c23846cb8c0a18847108e091c4637b4175871525422194436886b11f620d44a087390e6e26643ce87a90ece384470e8e0f065a3834abe856108fa171470b81c30122124406243118c0a1884301803500360064ad183111c661c5408883e104922dd470386cb09fe14042a48561085a)))) (q (q (ReplayFast.packedGroup 6 0x24b631e92768e6f18a4149954e8d03001c68a44158e6e251c3404007800e013420a82591baa1fa42e982250fe6175468381f1125a38bcac1833f066e0cf42df85c301aa535c3bb8af50a3e1e7401180a311e24d446a08d6b1a92359438a873b07c20934357896710c2191432593011ac124b620a800703e21fbc3f485d30baa556c2e1485f8f96170a003c00719d9160612686232a2910563f787e9082a217ca88885f082a16044968deb1bce1ebc6bc492d925a1ea43d68d24925b37943d5833f1ae1160642f84150fd237543f9833d0eee16043828deb1abe1d9c6214581925a174c2ea8cad0b0232c2496cde51bce35743828767196516062c08c7c90bf10540038dd50fde1fa42eb85d519b6327c68e8d190c46347c3e487a925ce342c1ef86a7091a28a45158c7f0ac6344497c8cff0e2e24c49588ca2882b345419f87ef0fd21f34375410582b2034a063c1150e3655d2003c0071c5e34540638d351baa37640038105082a341c42f8dbf0e2a377a42fcd872a1a35441ed8d070c4609343548dbf1bbe149c4c388bd10c22096326864b2b651cc63d48730882b0414a868ddf1aa2361c6e783db0a5a265c9598986820b377ca7e80b31baa10543f987e90eea1fbc29e87c91baa08ac2e9821f2b6208ac2e9821f020a2a3c6db87a90e0a32ca20ac33d11e10a1602e8824818f001c7178dd50012219c4a2886925620a4c16e8629000e54342e980c7193e33ec68e86a90e0a37b43418d0d0862139a063cdd5018e002443492b110ca0b7402086290492175c2ea951f08f211dc04580230d42183498082850e0a4a345d18ba71726278c2528dc3082a365a142c86f0c5209246e48d9b07c2192c42f87151bd5031e6ea80c70a7a02cc6ea800910d24ac411582dd0c52174c10f85d508f211dc01186a10c1a4c04ad880b31baa08ac2e9821f020a115490d8db929de3602063c00910d24ac4436883505ba010431485d30baa11e42df85bd08ee022c0e1879d0d42030407580f509da4a2c6dc40079baa0a1468a80070c5201040638009125a255c3f787e90f96543a4abc5d30baa56e2496c86d118a341c29e8cf6818f3754004886d118a560c02086291a0e33da004c0410c520b749544007850a34540638043000e560c6c340079baa010c01a8d0712ae001c6988d271b05001e01a80070a7a56ec69a40078c46010c00480071afe24b4353849105ca4a344a688610e2a363a695c64126b5255e6958d3e818f255c0638dd89a573634693c53d2b75349619f8d76818f0a1468a8d070ba617540638d2705c234940f987c70b85349e3f782250fe6014419f863f01ae0cdc1db87271a4e0b841668d489a4f1fd411590cf04f20bfa063c2851a2a560c6a180c71ab2349a063c0b30456174c10f80c7092e122cad88d9c818f341c6ea86250fde0894063833f066e0edc6968daf07ee22f446388c3021220dc4a093051a56030a696c08b1af63532695c5d301d603d42768db11ad2355438a8da09737045418c40c79baa18946838d311a56149c04880c707ee2e6c6964daf9a0e149c6df4d4d8122023c6a64da18e7204541e183189ab337543f487f3067a1ddc6ac876716d9350e1428d1512ae37ac6d08d431b5d36861708d419a8235e619f8d789a8736842458d429b43560c6c74d438122375431380c71b76350c5cdc0f52875031e6ea86270122560c2e980c709da147c075943b07ed031e6ea86271a0e33dc4638837018d255e68a82851baa255c5cd851f0a7a36bc6c784910e0a0b9470b4b9b9a0e372c38285d70baa0b945cd8ba309ea2e9a4abcdd5050a3454683955f05ca255c6d08d2b00a21c14add8d7f0a4e2e6aaddc6410811255e6ea86230d4e1244add883712ae4a32addc4910122174c2ea80c5038616faadcc1f30b7d557eadc82e52abd56e63538da4aabf0a1468a853d0a3e37543118d072b7236846bf83e10e0a128caaf8986ab730a1468a853d0a3e37546c384910e0a385aadbd25708e119be3378860ab6b110c4b640c78ba617542df84ed038603ac063555b867e1f2a968c62925a1535e31386251b1d4c1606294d7011602446a68d7b8d6e0b1a6a1c3f3087e36d2683c539200d33de6c38da51bbe36fc293956099471c1436c4285850a345264fc5d70c9a192c67b938d1a0d0a166e782851b4a123caad8dbf0ac6175460448f19bbe1d9c6ad44f991e212c220ac4f9082a203a496c5d70c9a192c6a1938d1af50a166c387f30fd21dd46e78dd50c4e010c6519305117a231c92a886f1bbe327c3b38d5b2b6a0cf469a8285125956d66ea85d71a8a4e3422d95b31b4a3334ad584ad1b6a0a7402f84350c4e174c27480eb2a7d56ce2eb8d45271a3652651c52d1bbd327e6ef80430c4e174c2ea852d260a230c4a095b30a7e327c65185830e7556ce29686270bae175408f851d0e221cda9cac053272956c607f84ec8b17174c2ea858b0b2e31ea422c5632af90fc642283f0ab5b175497355a792f224e2ad1c0610ca210729aac51726aa00943079300ab3f03fc274559da6e61db2ac4c7ef0fd2174c2ea85bd0b7e07d43e555198a2e4d543039518a5474a8c46155358c0654d2ac1c63d2771558624583f6aab714ec803499785b2265aa8fc5d70baa11e423b80290c2a1472a89d59d118d544619f87ceaa1f174c2ea85bcaa1b1754480c0af1201) (ReplayFast.packedGroup 6 0x45dc8a28fab21463504197839521ae363438b810f22b20c642448b40aaa72dacaa7cb6f2a431b3c5af551f8e16417c31d9208a8fb2004a3e55198e82543ead3876ca8fb1d04837c70f0eda25e44af502d81ca0be26b9c929195f256c3874b41aae22262385ccaf0e16536c16782e30e0a19a43f687e70fe21f2c3bb906f205a40447fb8767053635cc5a0506f84ce1c14837829b166141be16782e30e0a4244179906f05163eb2657d50f0fce1c2c33487f10eee32bc815901f20d60b2c14d8767200a2ccc6b9c2f3055532be133951f059632bc598829b2a320bcc84c4caf8c8219a43f887e70eee1fb43e586090fea0c141818d7328fa290459981b3195e08fc07282f3076e0afc1168269063648dc9b79073221e24fc73b551f8cd21fc43f3877722f2440c3b3829b04ce2ccaa87c70b20be099c33487f10fce1ddca87551985160a6c839551585360a7473b550f96d63ba6585867b16d91c2e334870b1dd2536c17182cf2a1e3fdca88c2f30559543e133870aa9fb3cbc2448f2aa9df039411f8106a9b71c145b554d7a9ae40c42488eeaa9af128c2448eeca947510c0e3549b89163cdaa10c0a301a13ba6774870aa1b355bc09e4ee984ce417a71dc2191aeb088c07f4d3ba35e47842458f70993f0ee465781bb01a91c2e64f870b0e0a28ac145829d1a760b8c1678feb05e63fda69dd0270fda1f9c3e58bb30f5638ea515c7ed0fce1f2c6ba470b993e536c3f687e716161f2c385493f807a110c3d1c05d25a628ac041470b993e40ac16590050c0a3ba405182f51a8234f469d83750cd218243f687f50de2190c835804f01aa03440d9823f16620edca09870b06260d743778b35163e2cac3d18749127e4d1271ec23f03ed35d67d68b18993f327c3828d7505c62daa6bacc9f0e0a1fb43f387cb1aea0b3c7d6828b053a38f41798e489f5b2ce436b8b429aeb1c1458c829d170e190473c86050912128c6fa92d71cf9327e3f687e70f961814a7e8c9f05c20b2c6ba830305160a7419794d71f5a3c0c6a0906c9f5b0b2c1798e569aeb35cc3f6947d036651e26b9cb3507822c8264fc33d0c8218848a391791f5a53bc023853307ea22f491f949b0c82451c19e8fad008e18848bc853307ea230c4a088bd021235d46b986f104da528ca1090d90e2e043c64f54fd96d61f9c585867b0cd21fc43ba8b6ca937526c83d54ef88863a2264fd2c306320c5c39c87650e82327c3c3893ea9b70a7471c54d78fda0edc0d98c41078a2bbaa6ac717021e0c62a51c32f28590ffe1ff83f29dd33ba417182e11df13ba677482e52055526e9698e88a8fb2cd41e28acaa8f30cbc1db5453847e03faa27c10f1a2136363f69599076e06fc6c6542d8fda0bcc1da54218c0e180c1ad95a9004a0caa063c3e1018d4a76317929ca4fb010493e488387be220aa0fc257283d4aae31692aa884b1d4c21254098c4a5552398c62b0e612bde3fd8af6a7ff18acad741c78c46071a9f6c58328f1484e26394529def3bdc90953e98ffa51f29ddc23529351ed63ff87b483370e040cd4c97846e325a6c1c6551b05349e2c28d26a7470104aa9535b808a4a929aac0432ac1059e12481669f9300fc7e453058c5a55ea980c2d729a948660749218a5f306b49f445df8b96177a867c803132937ae31a90ce85b30b646f552d180764b422c5c5a10b1525ce0b78972a5530124ac9528d8786528a945c241285948e611a93fea46b091496d51b9901226424c3c3db130d260e1ed898291230934448496184922582003c12d000d46062ea9234a19f01241f9509f85b60b2484f4ed78c4e56d270bc04f275537b6a44828f053638da6f5c08f0d520aea6f3c56b08f92dd61ef809116ea203a212c61d0c361bbc01984250ab937963ad944e9b97195432b87f69b9318e493b4dc38e820d526ddc2a90c760ac26dbc0a3013e0bf26d8c5e128a212ca6d7c029003a03f40f680ce9b4306d42bb4d9b848217aa548c23d1521365e03484289b1f363c220843b22fd363e75184331d29363635c847c9b071ac431b861e9aff19742154d798fe2175c0bc855d1aef01941164d71853252226b5cd6b01ee03d47004d6b9d6203c47ac4d65847e038c1164d61860a2d726afcd6b1abe359421e8d609abf35ac6af8e9108723a626b5cd711aca35ac6b04d719abe3a326b5cd65088a45f26b0cd61232535962208d649ad319341384d65888610dc8dc4d61888a10ec8c04d5f9abe3acc21a8ea09abf10fc2198ea49abb4d4c13e816d274535361108d4c9ab335642c28aef098a2b9a6accc15098a30d26aac6bf015e16cc23e4d4d847e07e491c80c9246d352606d84c90dee12ca6a1c0ad0ae211f26a0c0a3058d34fe3f387ed0f9134c640387749a5b08f49f680cb019248dc0cb4d278352347a692c23503a9347e11a81d69a3b175c2ea8dcf0a6e546268cc6250ece4c64a6d4d118e2e0c5a686c80304725084a4c45638ac6123c57e4d0ba5ce369267fc5d309d933ee40193ba99ef50d4ac44cdb84922584985889099670dbc4c04cb1ab56233c4364cad8bae17549aa44e98ba613a2651c1ef27b11cde31482930e6e50249524c9f808e0fd445e8109021e0c5ca41936698fb53149524ba7808a04ea5d1c8c125621b62547c271145748fc4114a298c2a181c37649e3809254824abc82d11a1251e29084871dad)) (q (ReplayFast.packedGroup 6 0x19cae3560f809e0352aaad55511ad3576385819b2aa63574b0a55bdac2238cc1448fee9abb3574b078691054a18e43018bfd201e541446b80192b7a48b2b0ad5530336583cb09c2ad2c230bccb065003a0062ff2b07ca451abb0c141818d5d22721a44520560da0be0b3c8004d5d89d63572b05c74124e2325ab04cf011bdd4c1e30182f3200756647fdd603260e0b3c801843d1ff5581e80282cd1df158161679002ab7f03443e9c0e72b7d1a0e32692d30fa61a0ab01ce39059e3892772c2e5059e3b92b00d5ff151b2a1454684b914f957fe60c84c7187157f682a82cf1ffd56d6ada8a85096e29f27f9ce311fe640caadac4c318315556a8280192b7951563f687e72b6951463a08af6a08b30e460c8c3f0476036c2638803096651442f14b379d7e489474a4a758446411417c4301966e0c0453a51c5881a4712192c325044e5152192c7f50fe208b41928372948b55549c28a44abf71b4c05f84631ea957e601c87a29af31fd421792f1004635e2afbc705232957d60d4937c951f2a3c04155f3a6663afaaf8d1e70e0a47a2af7c40d0da60fb48c155ed89ce035408155eb924e249442692dd0316082c0b081d515b557a607295e7847e57962738106abc713ac6af55e1848e139aaefc7e70fe21dda49dc74102c224ea145d05d05163fbaaeeceef01e238c2aedc8032bb308e42f154ff803253faaebd39104f9066e0cd8b6aabab19a43b655d3a826032cae055d1833a21c4025816d2b8205bc13e55cf8ef21a72ae6c0f7149e12ec52655cb83de034aae4c48912d94adea6089749af301a49f892b705f1235e6bf8427004603a46bc93f107520be243ec87d04e1233e43c88cf11ad571e1b0827cab8b2df43678b70a07f5714384903eab8b419c3869054ab3301ac215555f8142078406a5559914252729b0c2450be14c1e83383791c7149066b08a4aa07f1c148294317961a0c1c525429b881a50545b2419b85360c5c0cd903f227147fe0d38d1ea07f1a441548b5d0c7209dca82900f9c6640d421b90409fe710dc81f4fa3a03e1c1480e419ba1ae0c5c3858ee91fe62a7412186092ab6090c3f687f50fce1fc4438819d24f6066c0a88fa29fe72db486887289dd31f9c3f8877891ab23542f14e7586ee2c2a6aed05f0e12414218bc70b053644e418b827f054a1a441bf838b153a1bc431083bd06ea0cec73a91390c723ba46ae87070e123fcc9208e090de22db45ae8b45086e1d040b0876d12fa2d8442788ef0966081c0c54ff38de218841ba833b1cea44e431c8ee91aba38cc383870922723ba431c8e7506ea06143028b6d16ba2d1403c8741149255ec5b482472ab656bc567813516c62d7c96b86cf2ac216d45b74d5da07641ac7bd8e391fe614cc02e88ff01ee556247fcb6d28fa2d1218bc70b05360cec19691391dd218e430486050c421fb43fa87e721ae0c5c54e83810486556c98f819916be357481695c11a8200d41ca83cf248a40ec8358f7b201e14cc47f43178d3a10c40bf839306960c5c9b0505789ca4bfa18bc31716c1226e9ab8b68862f3ddc18b8047007238aa18bc9d313ae1c241a5843120ae11446f29061201a41045af8b650e2e043c18b86c50826226a82bd30720ae47fc8055361a07641ac7bd900f008e47fe2998717021e0c5c8ff83f49dd30e341c78a9d0d1a3ba471951399cea4172822c3a901564fc2774cb0b00fa2d7273ac70520bd0de621e904485372dacaa98ee905361c2cacc863b0fe21f9c3bb87070c82099c134833f06662db473a913921a22a749ed8b4506f22c2a89cd10d2abe3c9273ac7f10fce1ddc5b686090c4239d454e911784864f6c3f687f50fce065c9b08fa39aba570273ad0d11f4639d2868c37d16153e8e89c910d1f46434401e8533021e57146888b4511320db494f88c5271a0fd421b9116ab8b26541448b0aab87022c23d46a58ba205843a083d90eda26544be8975109e23bc10b889d126e062c6a4810d1b861a9438c8651073e55d2ae0c227246e56fe05182f8ab7b08740f5926505f156ee9d885e2ab5f07d469f954ea48b1b3c5b7429b9dd21c14aa9826716320a6c39450f98816116a774c70b1dd218ec19c9211248a188413390f8a633494c44850f9a26e0cfc1998fe721f2011c299931916153ba677495530c761fc43f387772b5e2ec2adcc22701fd4d1e9a38082ab6b16d43e455b1a5ae473a774c63b0fce1fc4aa9877704ce3ba2ad7c7292b4f1d9c906559984ce435aac9cf5f01e23ad2ac4c1a724d1554e19c870aa7ab08c49ea551f83ea034a993c1230a3944065b08b6716be41e62c68feb88c647725a0c7e70fe21dd2515c29d264d1c2e3f687e70e16547c5a0955305c60b3c83c90111fee1f2c17995891b760b8c1678ff705e63fac1438a2aa0f30b3c17187e70fda18ec3e5910121460bcc83c82872b12099c59855899b7645daaa9d5532a3d55eeace85e2aae309d41b8497384ea25caaa9c7e70fda1f2caa9555f89462d7aaadc0e501fd2d063f687e70f962d04aaf955aaadf1d043b65561aac240dc2469030aac3122424f904aaabf0b8caaf8bb30f564182aafc2e32a9d556e5a09026a923006403494909b1b00f46c6555586022cc28bbc6d106062cd286bca49060e2c2a5a0c7ed0fce1f2c5a04d8d81064bdc4b64b418c761904302833d2aa60b9417182cf1e6a) (q (ReplayFast.packedGroup 6 0x80c8be81a503c207d40f7822d0af2353472386c3148a0a3c1409072948b2cec59c8b3f09722a6a361c303165e2c9c54c8b35165a13145224203819608fc07280eb0c12181c30287ed0fea42941798d4120f6504c0d98281076e048495a805900d24554af48e890ca210c401d8a8e8323066c5858291051e0964302901d03222e1c96b8e77291239bc31c84891cd906460c8901d03362c2c148828f0c0a2d841018b5f25ae34fc2d58b6708c639ba101c19b16160a3c148901d2a9e39da0c8c19b16163c045b5828105260a3c0598b69100a2d84262907d077a064498381a581ca182430187f5047e032406581e107a208b40d7820283230ef45b084c5100a02cc30486210de22dbc0c88acf046a48e48018923124a24a402288e725ba256c1318d2727761c3c432820d034a1b3c3619257287941f65b084c5100a0a04149828f0c121bc41028b6f032241f4567501d96d649b40cd8b0b05220a04780910122fa4fa412386050c060f3c69f8d410b5640b480e80a12abe00740e053e9959e0ef45b082470c062dbc1ea8b5f0d9e4f0c5b381bf203a3912880d101040a2dba880cf0103362c2c149926d048e0a44140828f04b244045678b610c0a4fa41e18b5725ae2d7c3678e451d5e0bcc2318e1d16cd4fa6a909492a2031ff45b080e50c1218143fa86f10192032c0d78b5f25ae2d1436784bb0e1e257c450949d16ca1bbc11681e3036a4402936cf0124da2dac0598b69100a2d842628205077a45f4983cacf046a2d7c2cd85e1124a4b7468f81a7079e2d5a936c19b16163c049368b6aa2fb180c8be52cf8dde504a936c28105260a3c3048b6916de064456786f116c21314402907da47224a44ad907c83232d84262880501ca1bc43f8823f0192032c0d78b5f168a1b3c2cc870f12be2594450892b11de52742f08b65040e1bbc0c842039c8e4fc20edc5e1124a24a4470895b09561c3c1f586690c8507660ec820303b545f6072823f019207841e6901d27e144ee3c28938a0fb548438741af8fea05dca09822d27e206bc13d8032840b1fb43f387ca832341f4259418d832208140c650d7834e4df283ec40b0ab940763f687f50fce1fc4ae3938ea02f167491c92cf27d1400e2ce923925be076a7d1c68d1681290e586830514853ca67d187091d36420479491829f4745f483e8e911e53017c32882709e03290486b8b6a9dfb10ac07482f89ad301ac6bf493f874e0d12385c30514c90d3e1828a6e864b48fc6b4419b869e066c3858325127d36ee31d922c927f36ec49f4a2b9e520b9489d493fa02e2904aad8243048e24fc31d8ee505e649b477e8a2b13013bf6a40901e94571a34273493f9482556c121893f1dca0bcc9368fa2927f2904aad82470486086c11780eb202e12d43f387f10c821ddc849901d202a400c1798a2b05ca37cc77e8f251e363c0449f5003a0060b941678f04a03b0c0c4008a99165e178c49388a112f20ccc1b78981163e1d04a41876d04da1c145155017820629046ddcdbb05e6099c7724325869e066c1928dbb202618ecb08501384ce0aca192c34f03361824302860314820c9480e86390c761a34849905f2c364b5c80995d12029404e8099017226f12246065117964e1314597501d864a066c1a7870b203a44e4b014fa38fce1fc4b018fa30eee260280ec333009a190452080e50c12181430187f508be03f4aaf822d212e40b40338e47253e4cd267dcaef19f630d280acb3106fa2afa801d1372a2a2cc2723c06704f928ae89b8e77221e28ac49f9072864b0d3c3f387f12b9e0c92713c2432bc90c960cd9617148203941a7870b0c12180c3fa8e47064a090c9838a7511ae08b4ae0804f201d0c96385819b069e391c7138a412bbe585c30486050c86013c4c0911701fa4c1c1924e27ac2e29043018fa31c4e40748018445087a406480a80fd11ad445e52080e5207e041c801926c9c8f290430487f1009a0cfc19991170fe21f9c3bb8333009a1904b0b86090c06391c4c0836f02f605dc21380a3292e0b3c9998e509c8f190402696170c0a391c84bcd4101460f3406a509396660c0c61f4e47a6120b3c84b8e470886424a984d1371cee110c8874ee59dca581a192ca75205a0c946a048759ad221d41874fad80c235a277cd32309d935765fe830514bd2d0e05280d0967b40ec77c848b20992a6e54d8b431f5a2cfc59e8a4584724fb2520ca45270a0c14520434fac0a1c2c0cd95531aba56f4348834f2c264c22af6cc3f178a30e43a088032af54c260cd95532c0a56f43489308989f1b443698c4ea6132ff45f886d320bd0d3eade82a5205a039434786910c720dd430292ff0206041c6a0822f074e0f3c1bf834f17fa402e7199051088240d27f6d505003257b2383c4bf18310d3e334961d26121c2438386d11fda402c5e48c43187a0d3cabd5309a61238e42209054ac3b2fec5f98c01098a1b4482a55bdac3656f4598561b8606417cb0cc6d31649585e5fe83031645584e31c8603201e566446b80fd24595816aa9819b2c265812b0acc0d187212e460c56098972312ab02d6152aa6066c38596038c0a2cc4b018c0d05e6581417286d72c1231046a080a307a20354027864298bf317c36b8c4aaac35584826903b090e4192b02ca2b20cd580eb01829d2c0a419a801c60305e6400ab0ad55322714bde97b8088ab8f) (ReplayFast.packedGroup 6 0x224462350a5a3be10f48da50838076097c432886d24a620ac041805f216a22448da4eb581d60964156827f0c0a188413b82f31afe47348f88eb523763e8e01d92d1094f10f402f881a861720ac04140158322066c00a830b094e09643489511245d3d4e91f8e0a894f066c0c88015094e2daa185c19b002a0964916830a9e1f382cac692a49e1b05ec1b8430b9e1a18e4185481d903a382a185c19b03220054253827f0c424aa412f886911160c2a786c4eb0336064400a84a714aa2de40c8819b04b2420c1594b3f90de097a475c801132923a602492a4903b48fca8e46adaada2192253c259245a09fc12c86050c422d8440e84310d220ab41798b5f0976129c38286c50c8623a4432886d24a620ac35690bf1e1a3954226804101e2020c02f90b291d3097c9d1803b1c091ab616c88910576570c7a944a784fe20743488259055a0bcc13a8b4504da0acc1ba86ad094e29223f0c03b0082381a253c3eb16c22d7c25d86210de2036c7d18b6d10021d0412e886524a643141ec85d1112212c447588e911da228447087e106a6129c1ce933c8d5b2d8413f881d0d22096415682f316be12ec13a8b4504da0acc12486212552097c4328a490de21ab410180f11e1d1ab64eb8b6101b6494c1ec83750ba2188444884b111d6239c47688a112ba0e345b688010e821c3c3f083530cd61ab438c8860903b09fc30286212482207485286392552097c4329253217213ac5af86c5258a3ebc23d808b01ce0aec59f82f89cb33964725872d12f542e6852868f16da200431c8669103a49045b086f10e1e259447784eb1ebe3ad4ac99195149a122c21b84aea14b2074920827f04b2188415682f3214a1c142758f5d217e4e8c98582d8a14b096415682771afe13ac75a91f1087a46ea840cb6116ca10346a44b3f85e609dc6bf8e4e91770ab417990c10e1a432240ed0b116e613245254015903a00540cd82c905be0b6c0c890810d2209643f382ad05e64294069951f03d63be486085ef2c01207600a819b210206441828a6305920b7c16d869104b218143f682ad05e6429406992d714c2547c0f090bb08c615e4534409780922cfa00ac1912102066c00a8b6a80db00ec0248e4a802b096434882ad086209fc302862105e622ec04b8705002a395401d825f10da231406984ed25ae42e4ae490ad07f23e8c8658b63277a2db43968b6e802b025c382827f0d22096415682f3117609d415986050d524b5c1c584b5168a18843788a9d002a03bc756401582c20f64124803b04be2194436925311220aec6d4801500da292204bc69104b20ab4179809721890ade1c58a9c812f09fc3488259055a0bcc45d82750566181496b838b096a2d1431086f1153a0adc01d809704be477c98c8864856f18840d5ceaf01df2244929951c812f05841ec824900764b44432886d24a622446d58a4913ae01b6448823700da03bc5b084f9012e20740d582b6917749b49dd88bb21814eee38695cd1d9149b630286210e1247363828eb3217e00ec12f886524a6224496b91cc9177181475a91f1007622ec4329253112256c2840c19b032242049dd82c905be0b6c12c84eb1aba56d493653bba10235740cd82c905be0b6c0c88259060a298c26084eb24d94c1e8648e57088642ba936c6031d6a458c86082f3055a18e4aaa9195086e46ea91dd23b01f1382e3288e0aa39f2db4854c67923cd42068408b6aa1072e4c841838b154d420e26180791d61420627592412162064413f819b04b21bc484082b3055219a431c868f04da0bcc13a827716da420c5a28d7f10021d044ca8e4f153a0964303862104ba219492990a9239e065c1a2815f02d60c4c1ac832b11460e544ad82b90d521c3a8e7c14d27b142060c8838b248242041bf8b6d153a19e44008375238b2d143a0876d12fa213c64b8a48a2fb0ef41db50b189b61304527508384b2420c15982a90cd21a3c13a8b6d10022d144ca8a9d047a034a854c8910116029415d86a9239d393e85490b1086e393a841d24121022db433c880106fe0e2c54e8995168942063f387f10d1e1dd20c8c1910336096491690808f4700ec3d1508196d60644780819b16160a3c149829121064202880d2091eca128c8cf508396be2d8425d80e50c0a1fb43f386f101fe415c1178243047e2da454e8acf100a166ca0785e116c624a44ad870f0d9e2dbc3e485af08ee2d9c2318ea8a1033c04072819120e541f60af855ca0e703fc80ed5e10205400e123955a9cdf0fb48d04e458486556a6bcc1230a352cfea5f8dea9677131458b4a9ba9a6097a0edc40d0cf2471a0c8c19b03220b2416f8b3b1e0206440cd82db05be0b240ed916d0c0a4b5c5928b3f048e180c82b8b23153640b446b80a301aa013c6a6cec11a4f468421b91c09673420459c8e449537180c13682f3153656641018639188f42d421e90c8967f2c9c12380e50c12180c3f687f50fce032406581af034a07840fa8b35045a17bc2bc8e470dde13945968d7916562c8c2c691c483b706440cd82c905be076c59dc2810522080e72b82f31c89076e0cd819104062cc416f80b304b21bc41819117165e2b2c4028235164a166c0ed4b39886e420a54dc603151f0bcc522d5991cae42bc21b90b48d871c5c62342039e020644072819b05920b7c16d86090c0a180c3f687f5047e032406581af25ae))))) (q (q (q (ReplayFast.packedGroup 6 0x520c4ca88a50e1a213c497818b15da04d461144a79afe357c5ff8bfb17e62edc3f08ab0856f2dac00a86370fce1fc43ba84a716da200400a863f0c6e0ab413a8b4516c209dc13682b30c7a292426488eb09da1bac15b80db0e820f642e887ed0de208dc0b09483114a22844778217127212c40d1856508c22d9c2d5857891d7117c6b08d7f1abd129e5b584a711d62ce682b8b5c91d7005431f8637055a09d43f387f10eea23aa59bc60b0c12506a108cdb1124e08444508356828b18f431b860b0c12180c0a29334948b04b4a4648eb8c7e18dc156826d05660e2c46bcb69153a08e454e8b69168a2d845b687e1900a131449744a7802a18dc31e863f055a09dc2188d7f04074ccc59b419b8cf223aa0c8c443087a40ba077ce312066110c829407f8cf257ca036c6791d410056036860b033603bc16482df002a03ac0c8827f04b201fc2188691055a09b417982032916432203fc60b0336064407782df059201b452282dd002a1884253807f11ae0e2c558407f81d609fc7818e070fc20174a57807e91af182c0c8819b04b20054077806d094e0ab431c902d05be039416d827f0c0a180c3fa87d31a822ce478780fd11ae3902787d3a1157d2ce6305801503360644077806d094e40b43028d410fa6096415686390cd20b7c07282db04fe1fd478780fd1c82180c07e88d791ae188459c4e418c723a248a384371c824552787c6f125fe4e840838abd045e3fb2253c2df05922914075827f04da0a9417982032192129ca454a4584b20acc154863904da09dc17990cd040635fc84c8a452966017c85a406d8c16066c07782df04b206440368691055a0b2417990c49d4f01241fb406d8c16066c0c8801501de0b7c164806d1d4e03ac13f82590c423c3c156826d04ee0bcc1018d7f2192129c01d90b500be4d1caa54f0f81ca41cc5fe908301fa1814152902d1a82028c31c80e504fe18843fa8f0ea1071a3c33492ff17fa30e40728107045e0dd4383837f2bd9129e3018e57219210f42534ea78c1601b40cd80ef05920b7c12c819105660aa431c82f317fa29163018a44894f566485a406d8c160644036838d094d22ee92f817c894f22ec03680ef0c16066c16f819104b2005475382ad01de182c0cd82c905be0054075819104fe1884301826d05e6080cacc90c9007642d425392a49e1f390459c4ea7a1060394152902d0c7219a41ba827f0c0a18843fa86f106fe422c1238ea72ab62ce43e98e411a813a9e5ff947d176d2ce659c8d271d363a9c0248f0ea11730eca3e8bc2a10712d497f8bfb0982305a80ec3ad045922ee305819b01de064480e85d9117541fe617867917ed22ee16482df04b2139c45d501d8c16066c07782df0cd208e43788fed9d6a3a82036c0ef0c16066c16482df04b200540c882b30c7201b2794c74106f61db2036c0eb04fe096431082a904da09dc17982031afe01b485790b5254a017c21b881a9d6b135c2628bf29d4320146b985e281df03bc5b54e598b3e1ee25cfcb9f0b322e02721c3f90c852a3e26884c516fd051692894b701420512077c60b032203bc00a819b0d222a3c310827f01d610c47218e559d7e1c147604e4380764a52547c60b032203bc3488a8f1cb2390c72a4e598e121c347644e558c160054077905716d1390e305819101de066c12c869105660dfc1ba880527ea38fe0b08b44951f182c0cd8015032203ac13f86211c7d2226262946a835748a47938f1b09123c7a077c0ef0c160054075819104fe066c310830d1112219c12e40ef81de395425a860b002a03940d5907281df03bc5ae48919d423abc2458e0681df182c0778015203a556a077c60b033609640c882a905661a3c31c801501d609fc302862125ae0bcc72188911d1e03bc725489185e6180c310804904be2194436886924a623149588e59151e22447574e599d52122498288911cb22e22750c4891d51395630580150322066c31092ff1ca93a368db8437231d395662380eb1d62390e13f8e3f8076097c434888b0611311e62384c109ae2e42623cb77103b13145b94421877a1f2a142c651084106ae14286050336064400a8c4701fa03ec0d582a50c7209fc31087f5205a1f4c6a08e551d4239047218e3f103a3a32721c04904be219491f8ea31c16390a756c48912f53a863028191054a00548168d410fa64b5c07e80fb0d1e18e413f819b0c421fd401d825f10ca21b4434923f118a4ac47208ea122fe382c83f4ea1886e3a8424491b29d4310dc5c4897b238646cc39693049d2306fc0db851a9cab18140d582a5205a350415a87d3188e03f407d863904fe18843fa8e5504063a6c024825f10ca48fc7058e411d4d3956302902d1a821f4c07e80fb0c721fd46938e41a9225412142c19b032200540d582a50c0a0054075819b0c421fb43f3902d1a820a145b886cf16fa0f3c3e542859d820a148454c4783560a9413f8c4716b9387e1bf8b44988f4bfc31c86210fa657a47f68c471d423a4472080492b4a382a623c03b04be219491f8f29086e46da0d5c259055a03ac13f8eb501fa181496b86032b3209b431087e705e606ac3828c470076097c4329253218622448ea4c479caa3ab4448925310ca097c01a8049008a3a6470f840309ce14f42f641ab8c0a4b5c3108c47210606ac1014c478c0a4b5c3108ec10076097c4329253214a) (ReplayFast.packedGroup 6 0x1fc488b8b2f100a05943758faf164a24143ba81a4920b40b47d78b2701ca182c30486050fea090caad87d31a82574c0598b250d82181c3f68acb01aa08d42cd8019003a17840a2892511c212a42318b2d05ef06fc2bd9251269506965998805164e40b4072860b0c1218143f687f50de22a6411c8ea10fc2249c492884d1142241496e88e105ee2b2c11f955b0fa6350406581a5282606cc0d7934f02be2c7c4c085358626370a17bc239017e166c2548b3708c62c8459681bf0af215ec2d784f3165204d4934853504161d9c0c54165802a18dc3f387f10eea0592117c0150c6e1f9c3f8877502663c04108902d01ca005431e86370c0a180c3fa822f048e415caad87d31a820bdc6bcd491085508be0998b6d10022c2c33d8b611e02005436086f1045e2da2108c0150c6e1f9c3f887750421297e06580c9034a48dc3e681e3271d286e70e81bf0f8e15e2108c1331e02084482b80150c7a18dc50d83032126445c59786eb164a116c919938d02f6297c54c82430702067a59bc235077e4eb252fc801164e0bcc13680e50c1618243f689b504722c7c3f0892525ba238452f8acb047e556c06580c9035d297e36080bf0b3612a42308463165a297c0d181bf1a3e0efc5904a5f8af21f1c2d783b916522c8409a9588943704cc780821120ae005436086f116162db45b08b690cf62004117c4c50e1e259449586eb16c2131430587ed0fce1bc475084a7045e08d42be955b159e06943e64a17a0a60a44759421185e6005431b87e70fe235a43ba81331e02005431e863f0c6e1f9c0b282470dd60bdcb0b830321262c9433c899104222ca217bcb0b16ba19f4af9416582663c0400a86c10de257a417b96170606424c88b8b2f159619e40b242f796162d745b08b69159e19f42608165846a3a82099c0150c6e1f9c3f8877502ca285c61f80150c7e18dc1568275178a04cc13b82f704da18f430486070c061fd43f387f1183229b450d845f0dd6297c55f824526be264499a85ab1af24c9252fc4b501b61bc4a4188a511de43e42594a1b8c6e18f4a5a4a17802a18dc3f387f10eea04cc0b280150c7e18dc156827520ae18fc31b82ad04da0acc1c58bc52c2a282e61f8abf1872281e40189b48267005409982b78c6e2d02099c0150c7e18dc15682771afe0adc31e81331373578c6ae48eb881a1cfc2a6413381d6005431f8637055a09dc6bf816504ea09b4159827f0c7a1b041878c1917fa221c6af84e7048e556c3758c0d01660e2c6af84b5178a0f6461f83750fda1f9c55f816129062294450884f11ca04cc3e6857d09564894af941338ba2284c50783d3079e2bbc5ee8231034e062c41d8133025e03720b2c0150c6e1f9c3f88775002a18fc31b82ad04ee0adc0b2830504ea23ac531826d056618f430486070c061f9c3f8845f09da1bac4dc824526be264499a94b70b564d6499249b98f3a0c1453084b514b60d3c3a0880107b217444cf89a306ea18fc36086210de228e40b09483114a228c44e88a1109e23bc4ad897512721c3c33593bd01a628ec1188e40936b08e449748eb860a18dc31e8d7f2bc6297a0b2c0150c6e1f9c3f8877502c91f8640285e28e8705840c544a7900a176a0b2c0150c7e18dc159838b02c908461f690ad059240e20b2c0150c6e18f431f82ad05660dd413a82f704ee0adc25384b505e609b413f86c10c421bc43f0843120ae1bac47581651582286c50b8c1b1876303c0b0823904222bc4232c23f1416556a108c805017e166c2f08927124a24a445088e112b60d5c25584a90e1e1d0c3a3933f08ca510a0b2d057096a18f431f86370d8218843788211136a26e455a8abd1566281caad80b314162a5411a8164941718f431b86090c062cdc99a41658ba21d0440083d902c9281e2e889b9136a1d0440083d9045e08fc54a80bf02cb166c2f089271246249449488a1126e4b74470895b06ae0d4c254870f0416059438c84650cd6347c1df9574842320043ce9057096a182431086030de2520c45288a311de256c387866b140e556c505892f182e302c22d933508162cdc25784631866520c452884f02c2062c108812d28dd282e3f386f1040e08e41188c1718162bb425883d32702118c6194a07a90622744ba88a511de213c45081610e820f6425a822f047e03f44978aed140e305c5058c0b0ba224e4720c18b0ed2485409a812f0e261ce44b3886101ba119425848eb8d821fb43f38aad17762f1c5e18bb9100208e42f1892525ba2384475955b016639043e6857d0952118c5e085b31c3a16bc56d8bb5177a0efc09a95ea9c830ef41e983cf15b62ed42cd91fe91d71b0410c823f15b602fc2cd84a908c2118c5e085790f8e16bc1dc8bbd176a04d41df90d68fc3005431f8637055a09d431e82f704ee0adc25382f30c0a1f9c6bf87e111d62ffc60d84e7048e556c3758c0f25ae17b480785ab0f8e0b6c1648c3708c642724afc3ed0b4204d47dc48eb896a18fc31b82ad04da0acc1ba86c10de21fc4400874109ce091caad86eb016623ac55886790e1e257c450949d06ae41f455c48eb896a1f9ca41819b114a2fcc5f888e50bda15f42d584a908c62fe23f0c0150c7e18dc15682771afe09d431e8bb700fe2f1a253c26d25fe4e84083822f08be129a108c8010e821f8455a8a95157a2adc2cb84c50422178a3f0c80102c2)) (q (ReplayFast.packedGroup 6 0xc8ca16499d847220142e58b6d16c22d143a08889098a0f640b087e1136a56ec49389230496233c02e803912f2239c49b8d49095e020cab787690e261aac4ce88230cea19ac43042f586a209d400a87f1268a50fc1b6825505ea4ec618f831b267200b49f8534586fe0d42886c25707d21c9430f50d18fce1fc4349877c93bf20042628aa3132a2d2a4eec9b5286e55ba4d9c1352be926c64d889b30c3d14464ee89df0c3d0d465b58f010a220d426b4c24301ca1bf43f387f124a250542f6842b01fe00640118b3383c6035244dc31f06dd19f64ec861e86a32dac00a86fd06a210c434c8b4106a22c2c5b084c1002a3c049a389d926722a7403e867d0dfa10c434c86f10fe22db48688b3316ca44345b18d6911360e4a886c505225e4a041c94d6988622d7c20083ed2219226e0bd855d0df61bf43f88d69085640b41b98023064e0b1a1a8cb6b1e020d44288c24301ca1bec37e80150fce1fc407f86e925d22c2c288889aa66715f42cc8d3f16dd39d63a481690fda1fc448588a12689226e34b8e55052244e2288c38f0ef10e260b7838910e110963f8932524a252dc28880a1009610921a8cf0106a21f9c9ab8b5c86a32dac1a88f01268e00543f387f116ba2a749998b451cea2c2c4ec8b6916c24ce440284c5031e2db43ba823902c2226cadd8b65025a4c64282844f0a85063e11c90b3031e249a99ed3190a0a11449dd855aa6672a741a88f01268e005458589d916d22d8499c8239100a13146f68b650fc2249c4bc933327d22db2999d0d10cf64cca1a8c35116d5420e11c813527624dc244dc16104724cf21a8c89b16163c0407280150de22a745b48b6116c608e440284c50fc2249c45093e9168a39d40b093f52b760a2414e812d026a0d4447f8acf06261b0411f80ff2b5e032c06b834691372dac37e80150d2e2c2c78093470fda1f9c5ae8a9d16da27645b48b6116c6200444d90d10cf64ce411c84c50fc2249c4bc818f0ace1dac5a28b650e5a2dbc18f87cb29d24a7c19c833b026a420ca0753e98fce1fc41c18778a777086c083456782c63434a3a852b2b7506b63c481ad0acd4eb6821843720714e3e26180db1c6142e685c90f8a70f10bc22d534784aa094c816428b85160a4c9a353458a964d14279938186261c9a99ed33d0bc54d1e14090888fab1414992476f9fba52e476e476b8ede1f543b5533f8e5a1b3c906533da7ea249c1449558a6671cfc3b653198a0a155a985c6fb25bf00543744ded8a0a4a026b8cd711bd947fe8ff95fca53710348e3429b88160a6a809c38b20254a562ca859d0b322b94602814f1a5949b62c98595171549a652784bf14953fd67fa85dca45f129479e42b78aba0adc2ab52298af608842af51ff85be47fa8e6d1cd2c19489616f9050a42b08e40b090a49c6305a4718485990b207528ffd0c105924152718c40d0e9238c27fdcffb239b0b2416f90c4a1f338cc1498ebea1af1d9c8f350b9852241727f8c29d05120a447f84e598ff61cb472c4ee5817e0f1409a90b895ef48bc772481da52220723dac23915ee1cb43ec87b483b304d40ec50cd8b664f22865d52b0ed142fe3a094c0a1731b5c2d181d910b21ee2859c8030bc542be4c294bca14b4ec42ee509d82f60dca845c4911d81420e1488f78a0a7166c829507d89ae290a837c7d327e1414e9c38b36831f05844268979031e0a74ab75033abf256ea817c4dd098a293a7fad2df1a3d255e02f94cf12ae020a7f6cfed1dce0b247824fed85ba0b347fa4a438cf251f218bc3170606290a036c4d700d9233e4678e0a9e1f0584400946b28ee1c34427897d2add3ace3ff8595276d390610c85769c634fdc2594d7985b60b847794b33881a0514599890d040e23b42594b3382c6051494d818e94bf0dfc1a44a1b8fce4d5a482c5b50a8d226e585867b0d821f9c378889b11ff1314475c2391d411c669de86ea82271d040b083d9100217444eb89d311fe063c335884b113a239c41789371b8612c41cf81130d561c64aba481d81a62b3c05d8f5888cb16d45fa42f7900241ba15bc1750a350aae7db8fbf086a3f6a117c27506fe0aaa0d2c4d7103905160b188ea826718dc22f407f86362bd200ac07f02663c0400a863d0c7e18dc3f387f116d62cc40a2824720ae585c3758c0d034a19fc4c88c2507da40e41488e98828b005415b807f2c2a01fc61c813316d6424c4018c191e02039400a860b0c1218143fa89050dd6303411782432ab64b5c232902d0fa63504ae980b3181a1b0430387ed15de035411a859b003200742f08145124a2384254846305ee30d2232c0b3048630645b5860b0c121fb43fa87e70fe20bcc2328a5f15dd119636082350b36178449292dd11c22cdc2548bdd08c6286c61a422f80fe04cc78080150c6e18fc5988c0d0dd62dac849880301ca1fc480a8abf291208e41c985e3124a4b74599822f27e22f74011846515de02fc2cd8b36845f0c6c1178af496672dac072827b06b6119457780bf0b362cdc5ee83cf2859285e50b829d052638c2482cb310c7e18dcb0b867f09ce285a117c22106e508460b08dc282cb0064215407f82663c04108902d01ca005431b86050c061fd43f387f1045e0c0c0b2824720ae556c59187d31a8235e403f81a58eea424a03fc63d0c6e01fa0b2c22f060604cc7808211205a005431b86c10fce) (q (ReplayFast.packedGroup 6 0x1d040b083d9100216749db8927124621344508979298224dc0c58dc329061db43c0812f00720c6402e8679010620ac44c4b8d8d621b9a5b3c3d315a52d3e0d983cd06360eda32fc65f05612d2e129825706d91dae9b9876a95a71fb43f3899c95471fb43f395089227244c49e49d78caa1a5a4e9c6550d291ec6402872d0b2a1da43b587d90e0a1ec24cec7cb12e71ac4374488d8fce1fc44468876921f0c8c1db47698ff61cb43b448e592fa25d4477889d0966233c1ab40c7818e2daa446c6930ee9216e9d781889097456ca4d91469073008401680d486a33edc7df84371c3503e63fa925f02b9031e1a880f9018e1fc4355c38d2951104e7ee87051fb5031e00a80f9018e104c3558b6c905f415c07286fd27ba35a493b84272be520762848da08d571bf482b8695048e2ce433c86fb0dd21f9c3558b5e8e5f09d4366d3b106d91aae2f692090b6a16a4367847717522e5c23191d4882703e4063905708262dec5ce80150dfa1bec34a86e908022e241f684ab0d4b1c148d04413802a03e4063905708021bf434a84130cf22d8c5af84ab87da467a209c0f91672031e07c83510de21fc406390b116c2104c54e8973168a0e2c91a8a4901b638c45b2441396da20040638679002a1bf437d899d06a21fc4207940f23890c260d98af4818f490407c83510df61bf400a87e7018e2d844ce8a9d0e224d7c3748b5f061209fc1c5819d27264ee40a6816d01a610bc4e989d714922d9456780bb1ece3d1c7008f3d0d8a1b34209803d2a6e216a1cfd1312212128c7914309871648d2089c46323ad031e07c83510df61bf400a87e70de21fc41848b61133a2db45248b650ba2200439f840f281e2d141ec80c716c64a4456780d30dd22d7c73a9455017624e45b78f670f3e3da2063c3090fe20d4400a86fd0df626745b68b65081e2d14a078a4913a62d8407c86f1018e04d456786e916be044c5b782f78b7234fa089c4c90e7e503c17b89d3018e036c11b88010e5a1b3c2cf8769022625f4078890f11ca12ac2949498818f0f6439f816301b608dc26488010ba2062ca96884b0e5e22744738907126e20bc6e18d4909625264355839f0826031a207c37f081d0c261848b6109922922184c0f906a21bec37e80150fce1fc44ce8b6d149220c4a078b450d4a2d8c9488acf01a62d7c05d881d06123c8a352c74116c2292406d82371002275c4e986fb002a1bc441c86e916be44c417b87050d4920e607c86fb002a1ba45af8839267e034c9de8b6e9073292407c86fb002a1fb43f386e916be4cfc5b793bd0f962b3c19d80bb026a3b72418c27502f64a04392837281f303e45b4467d81ca389a207c2750cf903e607c83510fce1fc414dc38d0ef106963f687f10a0a1c9a07cc0f901ca0694218829b1c4e2a7214dc01501f22db437e81a508621a540758c4706a209fc11c90b3124e25e4230940f111903e65b088050b9606942188c4706a21bc43f889d313ae292411d80db293e484c49389231252213446988e7107242046a4840f15460a6c54e807901f202445698b4507b205844178189021a528401f89df101e19a441888eb0896128c0624ad384ea0e1c7864aa3834a005437e843109de311c34a91ce910f1424393456587160ac20d2c1a516d10bde33a86cd05ed157e19c9478864f09d41b9902d064e3502230c2750ac90c263f687f12632141422687270662150a0d2c351034a0c242af80e5110e090c083846109cd221e17a8a9e8abf490454e846187224342184c1a50abe11844438308951f05540ce488781ca12d426293a115451f56189832306b23504136902c8f731f844928959100a1b3c2cc8ea10ece1ee233ec31f06d915961bf82b086131fc400a86fd0df60d44230856501d609fc54e8b6d06122d944b988870e7e2d1491f86e916be19f499984a68cfb05a43f687f1124e242c450854b0a9a13cc705938106b115969a3867c88c30d443f88b6d16c22a744b98b450e820f6426288050b961fb43788a4916ca08ec06d921302d21f8423089271246242c49b882f0a96068c2b284f30af62d9a2afc1a50faa039400a855f1c4e2a7a2afc7f10dfa1bec9a3855f01ca2a744d8c243084a4f722afc9b10c3e05c41f483e50abd1f5640286fb0dfa005437887f116c22a744ce84c50faa50549928b630816143c5248b670476036c2bf8db093bf1f9c3f889d5871a1dda4cec9d50cf921de28285678ab6155c0bc842a834b0d440d282f516b914461f483e50aad0bd61c690d0834b2a3c5b681a504721f84493897905ea2d3ca07835104fe1bc49f482390fc2249c4bc88a11216248c402940f2b76172c5a2899d07b226d43a0956f1b863434a3a85670a9a24dc33a8fad021e1c5443b89411126385439c41a585ea4fd4288880506a21bf400a8b47034a1a545bd941713691446378835104fe0bd42a4899d01ca4fd4a07817f100a1bec37e80150fe24fdc25a870d098a041c5ca8b4b0a2208fc4ef816115a609b484182b1267a2e32a07d53b16d94fde5b682390fc2249c4bc86f106a209fc17a854927d226765b68b4506f62672192d5bb00ba249c01c897901061db41928822a7eb2a3c5b686f106a209fc17a854906ea267411c87e1124e25e49f4c0eb11194eee0b08f0f206726d446bd0332add22360bf880506122d1446b88871e1e55bc91f888ca68b) (ReplayFast.packedGroup 6 0x3fc10d837305e62bdc19c8599a4563c1a1d0c01502064ba450b8b3083475204996412f825e2b040d180c7025e005460d84c5047220145b38af115a60f3c5ef8c0f017e414a0d1c0c7025e1fc437883252126306c0d18bc7098a08e440287ed18861b441d08af1078a48e42ce835527da24a49708375186e256c3c3870f17be19a419181bf05620bcc1dd43a18f622f7c1e08787279e303a1aac6d102c208e440283c52472167484193ed124e4b846138c3711421f64284938106a9068e2308669181e1b4c47f412f900a031c19280150fda1bc43b0812f155a2ad43a084c5034616641d08ac28b3320142e586d10f462a5455985990f622abc1e094c1215d1ec61e688728f471b4440283c52472405c4948767195d068e25980c7025e2ad42628761100a0394192801503460e865b383a115291d8e196833305650e8611a87ed0fce178c49292dd12e62acc3e5859b017e0f3c59b8aae83472ab440287ed0fe22b0c0d18a95047e03fc06480cb156616643a0861d0c36172c3fa86f10bb6249c4918e7529822ae49678aae83471b4411a83c50b3a4fb4970945115761e1c55b87b3155d04be3b08805096603941928239025e12d438684c517760decab7810712fa086411f892b15ce4edc9b8857d1ab24aec609412f8ec2031c18184b301d60c9421880150de21ec4097837506f6068c1de82e311d619a41589345176a0f041df8bc916ce2b6a0d1c37b002a0e845b38adb0ec62ef44cf81a3034e2ed41918af48ec70dec11c90b3124a4b744918805018e172c00a86f115a60f3c5da876311d61b041728d3f0afa2cda3b1c3d706ea1fb437887f10cd21d8c159893706661e24393850917810e861bd82390de22f243dc8bb8825f12cc21880eb018e0c0c3b087b1100a0c9400a812f16ce19d456d9249074119d611c90b3124e25e440293ba8743222411c90b3124622a44938979177a2b4c3d183cf176a069c33a831306660e8415987d92ba92226841820b133d1e8e569832d0ceb26cc0d28bbe825f08e48598927100a031c07287110df600543f686f1171a04bc1de82e305b60b2c3d18675047e03fc06488731a824fc484c82a1200921ce19192208f470efc1e28be117920c8c0b08e7521062224618412f847242cc4928885124e25e4402830301ca03ac38884310fda1bc40978675047e03fc059887317923044787892f2ade1b4c13687a3205a0ad41774873847242cc49388a1124620142e586d10f6a4fb4475899d07b21d040b08f0f125e370c49b95bb25a6043c4398e14933b2ef45e0881d8b62207233ac2392166249c4bc88a1124620142e58adb137e26f457983d90e820584ab78dc3126e5304add866b0cea043c3c19574825f08e48598927114220140978bc902c239d46e1908318620c4c444c1a5185104be11c90b3124a256440283030de21b442ce87b527da52f4444812f1e1d22263f687f1177a2f045da87b38a120c8c39347b1847242cc4938979100a2c9c58f936f111205848194761818e0c0c19287f10ec2103c54c4761818e0c0c19285d90fda1fc4207831f222e1d841ba929f0f662caa3b0c2390bb2031c18187f1081e445c859892512b2249c4bc831f002a1fb43f389b3165637b459487b1166a1d841de899c8ec31fc420780c70606176488b8239216624944ac89230ec2268c56549b38fda1fc43d9ce271a191d8606383030fda2d3c59080c7002a1bc45b388050606172c59a917729821e1c75087610f65268e2ec80c706061fc42079117063e1fb439384f31a1a2cac6f6850f165226cc596432781ca041c081821b064d267e09a937c8967267c61f899f157e4be44cf84b30bb2031c5208bc506f658044ee499f818e0d3c063830514724be40638305096629045318a5b098a239e1bd89dc896712cc61f84b325f23c0413f8375064a10c45e28a6d0bb21bc411d95ff141642cc49390451cea233a259c0c7069e2014063830525f23c0413f8375064a10c43788a3914b6267c53189a30472058444484c5216624bcadd805d124e248c01c88a11cea239c0418dc3119e12cc411810f01b94be63f88f01081e0c9600a92f9267a4d1c99c939327620c944dd837b13d10c9697c933d064a4ec600a933d268e287499c4325a72600549a3933901d609fc2188a15100627fc4dd89e9098a08e4859874102c2222419289b4a727005499e86cda68e03943f8827506fe1b329b9c80313fe26ec50184c5047242cc39f959ca67b031c00a933326724c64063533394220c144d05319942a0c144d252f9818e005478093472672273e50a8303139d4ade12a825304ae518a940c7f102f64a04a3d83e52672094c12b8372a5031bec37e87f107d2443499c825306e51156aca8454a4930ef456952418caa1a62909c4d924d143e60b7838527b6065c19b82b29fe305bc1c288709d4b10347f8867f1d4942e685c829d21f1473e0a18196a38b094c12882a89a5b0e2c0a68d2ca277174497c87891225432e0b087412195434610d855aa16355cc1e45081a5d2040a7dfc227020d3eb695b947493bb08e4859937313b9389e27987269b4339d489d49dd90062772282c5050ab512ae20084aa9a931a541594c4787162a3a5d4c67909552e5e09a83ed1f6d03e612380f9009641ca5cac7f501fe032c0f080c924911e063f687e70b761f22097c2390b96)))) (q (q (ReplayFast.packedGroup 6 0x1e045698d3f15da0ef42be85af046230cc60581a908c61b4c25d80bf03ae215c25441afa61600541929347018e01b450693391876200460b8303165e03940ed86fb0fda1bc46118c0b0da6108411f80ff01924b5c06590cd035e30cc5e1858708c60f643a091dd227607d44398bda8843308c9a38a0d26721fc45768135017e1684210840f178510863f687e706f6058421093d4864f25cca2a4325818e0c140368a6b03b60c9451d85b9261634fa192c0c7060a298c37d87ed0fce4c2c3e58d3f0b56547c5308a6908ee57ea0edc0c700da00540ed832509660c9c3f39290864f076c1928015018e01b42598327188630a4608905713a610045d48c00864f076c1928015018e01b42598b8d0da2415c2008327184e2ffc7378c0e864f00540ed8325018e01b42598b8d0da2415c20089d30a1e0c9c5f98ba918250c9e5c689d30a1e1bec1938bf50e5a167c08985ad241d044e23b811317f114d61818b291752585a287c32717e112ce11f934701ca1fb461d8a0d182e30f440093390da212cc60584bb103a30cc3c2858d08c603fc60b85d1141a08fc9a380e50de202cc06580c9035e2f0c1ec8741126e237c25444b3982e174461d8801141a08fc9a380e50fda1bc461180ff0196032460581af17861d041bd81610ed225d44bb889d298225646e18bdb1cb20c4c0d9917c864b076c063830500da1f9c53592910fda031c18281db14e200549999319267212cc1928a6089670f043d88a5c864b031c1828a6514e21b4453185d1002a4ccc98c9339069e200478087ed0de21fc472c8985081e1ec452d90bf14b9076e063830300da00543f384b3268e143c29a935713a6076c50e8c1b18862bc460793390da21ff411883c5017e168c9e1898d186e0c945ef41db8fce4d5c9a38015171a031c37e87f103b6287c60e8c0118224ce433c86d310ee30c41d0c4272535076e3f39357268e00545c680c70dfa1fb43f886d107424ce443b84270b222bac57181db15cd164636883c50b220f5419187270a120c9c5f98bf127862fe21d0c3e313f220e41d089fc8b2345d433c8bf317e2168c9e191730b522fe229ac7ed0fe230ec5768a0d165e305c61e8801078a4ce42e886d1081e2f0c1bd81610a6a1e1c3c28bdb0f6630ca29ac74107b21fb437887f1126e24e44c288a10f6e370c2c88313110e30ca287c4b301ca00545c680c700da143c29a8c4315e2309c82b86d101f24f5a29ac015018e01b4259850f01ca2e3429a8af31852415c09a89d301f2104a29ac015018e01b418184b30a1e4d1c0728b8d0da214d482b89d301f2178c39693d715c619e490845e38de21fc45008bf518264ce4260840f177a0dec521453590022b2c594872d1dca2c92287cc3b15da30f461188010e5a3b9460544b3802a2e34063830500da1fb437887f1069e3c0498c933314c629ac5388a3b10024ce42e886d1078a12cc385840f14b60f643a0837b02c214d428783d506461c9c0d2850914ce3684534450fa2f2143c8b945358b5229a49e18a608a1f1d041ec87ed0de21fc42c887a114d224e428488a10a6a1c9a259c8010e5a3b9453043a18cf244021aac7fb046204d439690ca864f19e490443258b521424a56418f8afa075a097c0bf1ecd01b60c78ac1031e2afc0c78015025e274c2ec80c70fda1f9c3788303060a3ad454c89bb156226dc51c933901ca11845568741064a0c9c03683552bce2a52036c6791006172c3f686f100da2a543d883d3155e2b0c36894c112ba1c3a036c6f1046a01b43698ab286ab08d43d1806d15861b043e54327956219e48974325955a1d0433c88030de20dd483e957b0d821b4411a8ac315462a520c7c18f187e04bc0c7869f047200544e985d9018e20141928a19143a0d3c5ff8c1b2672178c493890b064e2f1c9f08c2f06aa0dd43f880e5056209dc6bf855d043657921aacbff0d3e08e440285e3124e242c60d8327178e4f84617816101ca274c2ec87ed0fe2579c57883552106310c6138ad30ec60692193c9d308c10c9684980c6831f04bc0c78327064a09fc1d084b30e0e582462a44b3a9ba03ac2878bcb06f612ca1d0c325031e00543664325864a0c9c0c78015025e274c06383a10e0e585a287cbc5047242cc4938979100651ac4da956f00e621d2259c50f17950c9e0c78015025e274c0638eb509660c94193837506f61cbc8548bb6864f0c9400a80c7025e063c9a384b304723ad4859892712f20c0c07589d30df61fc430d8327215219d2397d34701ca1fc439746758cea2eda30dc803267227e433c93732ade4a044f444b384720c0c3788b232c3201b2192c12f0bb2139a0c7c239002a04bc4e985d9018e1fc490d84ef2166249c4268a411aba4cf4854840f178a0dec64b8a6c825f04bc55f812f187e04bc19287f1031e103ca6e87f1064a063c207827f025e12cc07584310bb258545e2850f847242cc49389791006058449788d728d5063e09784b3002a275c2878393031e186c081418f8a1e04bc25a818e8c374ba46b88b30831f40544018bc5031e2cc2287c12f002a275c25983250bb2585418f89b30a1e4a7c616450f802a25cc07283a1063e26cc30e861b018e1fb43f387f10ec202cc07e92e90f720ef43938c2d0a1e2e5467d47b98f961ee417182db166238e414e90668f732cc46208c0d0dae524a3b0c0e50fe2) (q (ReplayFast.packedGroup 6 0x2a522a5d16b2286110c74145359b1e3a3475845119d62463c22191e68a1f061c7e644f38cba109a257c21b2b71129e10d8fbe884b2af41188aec86b347248c791e3128e479218bd3350cba116a180d6150602305c25d8c0a860313142688c02840f18dc4e941af8c5a36320c7c6b908f503e6050809f045901b603680f91482031a097c31706010196032842a82270284599406d8fce01b4097881501f2005437d8d6902261ba437e8427002a03e44eb80c72126585c0c78ffb1662306461682f31d4904be03680f9018e04bc1818511165e424c12180e501fe02cc37d93a125ae005437484b5268e109408980c706061fd44e78b2716562c9439f86d3239a0bcc6a081af2ba62b2a0d7c7ed0fea08d42cd87e1124e249448588e10952118c59681bf045a15ec0af84f30a95063e1819617164e2cac33c840d20860b7c8e3412f802a01b407c81131662005407c89d72171044e12192e92ab503e60368113018e00541c580f9060a06740a6897314c228ec06986d3025d03e6036838b018e1f9c08980150fda06740a68973181a2bbc2f180f9067e1f2c620411380da06bc6238015018e1f9c40a8d6925fe12d437d80e527ba4b5c0c786e924ee1bf421389d3040e044c60d8bff181e57bc6134113988e0e2c159826501ca4f742b282770df64b5c9a387e7102a090c06387ed06b227e45f98bf117ea12cc36980a1022615e42d5933f18010d6600a8679105d081e3f388151ad22fdc83f882e831f274c1c582b304ca03949ee856504ee0bcc05993470df61fc412190f90fda1bc461f8a1517fa2f146168c19181a4ce469684b3081a1d040b48e3115de02842a68207041a2424486891125ba23b445384af0faa118c1dd8c3517ba15e41df818e835f01b47f8806d018e00543f6838b094e30e461d8bc3141a282440086fb01ca1d0499c8d2d0cfa305c9ee8aed188e26c42e880b325ae1ba46118c0b18561b4c2d085e304b2099406a80a10fa609b41ac85c70af206ba1acc16907b21fb43f386f11a7e1f2c2df83bd079e15ec5ed84f30a962424488890b110a229c49c82ef073a0d62253c06d0716031c00a86fb01ca4d1c37484a7143a4ce433e89b10a1e178a253c0150df601b4374838b018e178c063806d002a1bec07293dd0dd2129c2888535188e4d1c6958591267226c4287459187d2287c41c8a010da205343968fe9240214a48d7450f81ca311c695826527ba4d1c1c5850f1a5a035401187d3085e0a8c22d4535988e4d1c1c58a15188230346128d2d252a1b5c39685c7241d144633e806c896748dc8e78032894f005437d806d0dd214442c880e52742311c9ee838b0486031c3fa85e304ca14d439f84a702be08b40cb80a10965129e07293dd04ca129c5518838894f03949d084b50df64f7496b93470fda34b406a8d3f014215f42df84a70af6249c279930c8a6b03949d084b527ba02cc9a387e70fda280c60f8c071a5a164c57584a70f9624941e792dd166e2f62288cc471006090c3f387ed178a30942c88c2d0f9605a429a44258fe2109428893388bc70aa417991cc8b230e2c12192da8a6b0ef41e983cf15de2f742cb88528a1f195432f44b38fea03ec11684ab83ba0352210c21928610e86886854286ab110c700432780960354192c02902b90bde84f902505963ffa0edc4050a8d06be6058c170b8630cc23b8fea828b48c4a5e40f98dae070c05f832481b7165c852406d81b62afc06d806d0dfa031c00a8305137626dc5608abd1472415c99c89d3156219e40a2897328aa03e20a2cab5156219e43f88b8d15861b4407c887707422ae207ccab3156212ac55b40db802a036c0ed897328aa06bc1938015028a036c0ed8973080203946128c0d17fa0bdc07c8b9715dd0c9e0a28a1b03b505160d78c3f01b601b40a28c38861f008c07493f0828b005419387f1018e3c0400a933326324ce41aa8a6d184a25cc60680bd028a30b40b1842105c60c3c5518aee88430bdc192c0d31ecd0c3e09a85a127a9051653680c7181a02f400a897326664c6499c8f010fe24ef44188aef01a62f1409a85a11ece058417193d481b7005406381af171a076c06d934701d61bf43f386f10fe230fc5098c19141e285462085d126721fec388935713a62ff41928877181a30b421386d70e7e0514206890b238e366449c867f0ce219dc3c1830f111624c2192c7e726ae2ff46128c0d08021b5c73740db818e06bc00a81db171a0c9406d4355881e5372192cc410fce4a4457780d3181a02fc36b8f6681b706bc60c8a6d01b617446208015018e4ccc98c9339270a3c0461f8b8d0fda1bc43f88c25064a303425e86d7084230b41aa8d5d080213ac1f6919488431cb43fd873f081e1ec4a6e8fad17b90d562188c190de21fc42a4883129ba2f143a0816111ca1da2192c1af184a310400a80c726664c6499c8f01187e1fc4577840f29ba0d545e241db835e01b461c41af8fce076c19281af048e264400a8325035e25cc0639057080210846138bff181e0fb436991a0884300540ed8325035e415c4e993bd018e1bec00a8973080210849a380e501f212cc28780c705c60b7c17282cf0e0a1b4c57281351f563de476f8f8d009a425a287c50f27ae2ea4571450f95ca2fc409a86791fcd12ce60286d30bc510861818535164906be0ed80c700da005460b930b035e) (ReplayFast.packedGroup 6 0x332a7eac5cd0b9e149c38a8fd512f516963d485a49fab4c6c27e4fbf8c821012236c5d10b9a1a9c23644198ba2173c20c4fbb812211ba48cd25712313eb63a793249bd717442e58deb1c46138247bc4e310d323dc4344e318ba2172c7184fab806e020a7bcc86512864b44369954a9e97202c9af4f0f8f5618ac36d4f0d8ea21fda75dc06b1d753c1e12285ea9dcb0f4c3e84edf803e00ac0684e2d8c2e182437641919c5a06449d64ebb8cca10aa716ce371c5610d4716450787d2141c9c44eb58756517a752c633298d3a8e7f18fbb090e3f1a750cfaf1cea11ea746c7210e3a1fda528ca5108c6293a743c63d080938467088faf1ceb039c17e4e6f8a6e4f32718cdeb1c46137a713c65b04f9388e47b88c09c33051c0ab93889ab7356c1164e158e9a1d2c30f4e05a25644cc29391089bf30e3c1c5869c9bdb16d42f44dc3846e51826ccc6871b3136863f58d309b331a3496c4d8f900e1f226bfc23f1c7a1f1c0fc4d738aa201a421640898e9e1572043c0890002021a6b4c63112421c5c54544f3884e13cc6b0c6610fed20568d188151d8506c6320840682972c0c27982fe8283052c0a09389045a06c49fc4d5d8cb61a5261fcd5d149635845bc470b96c61c2c612434f96da0d3c61f4d598c1e0192696c6f7271d3436029840299f71aec23b4cdb8fc61fac3ba48ef848a04fe40585f0827304fc002813891730924141805d2a06096a2b4c05f0e0a188c14e864b087a5542258c4630dee1ff4367858d0f0a1c3c4b288b911de15a410684b08fff20143ff8c40995f14cc5d44c9d8c564ab2595c03f27fd285e0f88b2a90e71b0450b454d8f2215323a9c23710e514163a985048cef200433b489b8eaa226a207c755081d08461bd8210992f18bc9d14c9590164d5a3d8c7950f6131763c790cc98ab1d6c7864c538d724b5a5bac03716e921661f2925c89f3174427c431790b20c5a621c49d09063c7a616d2c5185a125424e84831e7130de61b8c43092a127478d4c439e42128c8834c37a24e443c24b8f2698570f9c615818e986b46747b1848b23a530ce245910890b708e442d4b7f96fe2e142628b86985b30b42428497231530b67a1847f1ea930ae0159338897f30b490e8c2b097e31a2610cc2315d216146104c31a6b216cc3834c2da43a3204615d21d099612dc64a4c29890e3d2a60fc58f0b36327260ec6350092552259dcb3b1631306602494f6982718c40238533273a1cea603d12f053a39ca5fcc5371a552fde18d937697bf20146b985e097b318a421e805f10350a6e551930b05362f6491680c697b70c0c6064bd98fda1f9c19c87ca81b708d409a80da96772cec5884bd3893a120c7a74bd1a24639cc222912e979712bc4384bc9848612bc0cc4bc79be6110c78d4bbb9bee37e421a8e04933b26746254bb58c7a25ca598d23726f10a6e14d8aa39dd201b214dd30b05361fb43f38aa30f960f3c03683830dfa0394598906e975355fc31a804928492cce5998392973718c48344b97852216425cac24303312d9eabf93ef1bd52cde1a4897706812cd61a48b3386b60d1a598d46904f92cbe5978e131c32149c7114b2f965e14cc2948eba965f3a742958e9295770a0c55d4b2d8e2e1ce2595c04b0a721c1a594c01d2ab92c9e38a873895730a0c55c4b218142035258fce7320360a0c83849b193623122575ceb120a20a0c8434ad389723152565cacb1d0e39e421f8e7e95972b2c222844322812b2e8a2844122c12aee02e881a95730174317881a955b3ddc0c3901a903700ec40d92a494df3edc0c3910894d325b401e92f694cf483429391fa94cb011c29992c2905f1c944174a43808a384a50dc0452a01285e31681a093af275c5764a139c7615ea507caf7018d282e5718b5d077e2f424eed40f15391d865ab82350ec1275e5ed83bf16d1274e2c28c6e937f09441328032937b3c9c242911e8a9b0f3c1dc44258a9a10924ddc3bf17a526d609185169367007c01580d49363314c62e49a39faa149c7dc499f84ce1ba204bc635012d26762628c4486a71d041a949918f8e0cec2a3429b8fce1fc414d806c92ef04740ae495d8462509a49cd16f0ece45aa42cc3e507c6116a094c1290a851ede3c381a710b21eda497c32b068d24a608f8726922351942e1450b8372142a486cd2b08b5142628485c69217122c88d48ed886e3cf2475c6b908ed23962d787c891c308ec05d859b273d235e79080f11ce109ce030827291ab19a4ab7488b82b207fa443c6cf297905160a293fa90ef16d43e648758b5a4f2225ec4bd192921ce1188a3a90af448c429d0d723d520e691d85e0906348dc0cf482f8252146a40fc5ab0f910a160308284903b1ca434a481794de28e41bd8a5a902b10dc8e147fb902e02123ecce33087641023eac11f0a7d1ee600f802b019d1ece35492c68a1f3ac428791228f47414485e91c91f9a336c8f547a18e1a433a3c1c71717351e063f687f124511d8e353929c8ec3069c7fa472fa22a44bc21a9108889323542244707823e0572366c65d085d1a7e8b1870522c119f62458fba8a17142c2bd4677900630e2285c5790a16171a33ad1310e0a44ba32fc64b038d186e02f85e38076207a2c8c03b1036096a21cc5910bc6111421c8ea28bc73afc21d91be8b233ac48db843d23cd1596af8870d0e1248222a6c2350472))) (q (ReplayFast.packedGroup 6 0x47ea3efc6a90dc11f7657d8c730b3a31c23c9c0551f7d1dd6126808f101d1ab607885688cff13445c84653a87625b22fac52726aa4e6c59345c98c6631f459345ad8096551a2d3c729226644ac293852b22124ee47cf4501822214ac38a85008577169c2fa85f310fa0aea2d3c25f0b4e21942fc93de8b4f1ab412f41b5836a09042d681fa89bf1d3c2ab41bd8cb2109a0dcc1bd037111be054847a837f19fc26f413f8b8e52b2044c1bf0f360eda004c8690fbe12d42d385e90b524cc42e888f910d212d42d385f104361f7c2f485a90b564cc43c980091bba17442e4846f0e9e02243ba813f0ada1fdc5c688f70ca61f7247bc44f08011f762e88c028ca7377400487df10d212d42d385e911ee17c4122865288df1f7423784d5126523de2b588db277223da47ccc8b14fe135463045a78b4e12d43ef88690f261f9447c85d11232322c63084d520ae29fa48cc5d11bba21a4405880908de2464499cc9b0e5a326248cc5a710d220244058ddd0ba2135482b87dd95121cb454345a7896a1f7c43487930fca23e4404880b1bba17443ee89191fce169a48ccc511916133463047dd896a1f7c43487930fca1f7447cc5a928ca086c2f5479390d217442e789190f26202c6484793896a21a42e885cf266223e2329c6530f2635f248cc8690fbe37742e885cf096a246439689330bd216ac64949339bba246439688690ba2173c4048c92923312d443487df0ba2173c64485a90bd6091c47ccc8f1502135463148f79a2614ac6de48f580a610220dcc1b9006523ce16a8dcc91b73614293852d1b7a15ac6e648a7871e0672434c5d10b96305a410c37b2c1504fe09f874f21a120464048dec8fbf17442e68c148fbb002420047db837e4f923cbcf2924ce08423c9c4831b15194e2498527092e11fc2998da719ca342450b8d9e8b4f315c3968c5889c71e4c3cb861e89bf01f426f440780a6101a26fc37d09bd13863188daa89bf1f7410482130fae49ca192c01b064911be636872d18d50fbe03781cd11b624742d343158d661ad42b942d58a62344a10ac04300de4a4c1f941178dd21ad46d140178ba2173404d86af08e9002600b80090c72045c6e9420f88da24642d24117888a332a04ec86f09f5002600b8ddd022e188430286410012083c381804f1a660a4c16f809d0ba2172c26f84e30932120c0758dcd1b46029495e94f5019e16c46de85ad03e232842958d12841f18f46eb4025804a0572004c0090c8234ca004c00919d5045e00b86391ba500262e885cb0e1a002407a88f6813b21a412e40179b0a37747f38621002e027408b8dcd092614b41f788bf11ea375c2e885cb092a1c0c26f4117822e124c6e641179fce18fc1078d32813b005c7f386210ba2172c08b809d092e010c1f988bf11ea137c38182151bad027608b8ddd1fce188404e85271b5613f401e924f11860fbc24a8cbb0c7e334a04ec117013a085631f8d32813b37747f3801719d615f4302809d092a11fc678409d8ba2172c04e82152511027631085d10b9602741f78215917e23d410a409d8ba2172c04e821589be1c0c6eb409d8c0e181431085d10b9a23cc47a9257117e0fcc001846f0139045e00b86691bba3f9c12c8643022e085204ecde301390856375820f08fe01242e885cb0f8e0854075870d0526138ca8d88f8842b18840248dab0c0e08546728d9f01a6559c2d985bb0a35085631080491b56181c302821519d233842b58de91202336466f82d10a66306210ad4f5257a4604069420f8e1a38c208bcfe7092e03d46f5406f8ba217347dd40179bba3f9c30386051ba618dc31d8cef117a231c711925710de005c6698cbb092a11b40248fd5198a331c2b594f51bd232d40b38cb6802f22fc47a88bd24ae181431085d10b9600f46d58d3d092a11b427084df01e6005c66e8d2f29ea34a200bc01700de307204ecd0929ea343a00bc03d118e21bc408857d109218843ee820f04121f5c00b8961296230743688077182656047f540178b9e22f492a85d1083603ac92b846d0c4200f46d588c7105a181c00b88212966021413f8283013a1c5c6e38cfd1fea3fc405280a31a95027645685cf24aa174420d886f1022092408483db0c421f7c3ee87db041e084c04e957f05aa1b1c1d18861062a194c4538356813b173c92a85d1083621bc92b846d0c4236ac1ed957f04921f7c3ee820f0426085416a86c7013a218440781171265005e0758017104301dc60e40178b9e49542e8841b0492495c2368621007a36ac437882d07b6181c3ef87dd041e084ca59808504fe0a0c49a957f0d8e218438b8821002e022c67e8ff11feb33a46f08ce499fb34146808cfd25de33d27f8c1f127b1371e463886f1b8d3fae2998138862b1c5c18a4cef8c423fac01e896d1b564c446774feb99a632ec02493109c47230c48e8e2319a6333c24a852d0b49388e7118fe98a5a3732711c6211fd2125407b8e229fd3188401e8dab1a7b34f467780f71bd537a629c93589bc7147c2968dcd1b7a562c6d14de18a72562a2d2c5cd0b9616926e3c2d52afd33be2498cee9b57149c6d54d3d9a7a37a431f8d3899df125c23f8cee9b570fd498d84fc99df1814678863719de37846d494f51b8933c66f18cf11b5653d46e344fd8b9a173c38a84fc9a7b18dc31d8d3c9c4717442e584e11c460fba7f3cd850882) (q (ReplayFast.packedGroup 6 0xc0c072802d139e09d420093f10fda2d3a181c611134a27644ff86090c2e285421a89fd0dd21b4c1f38c5d140a1e744ec81c313fa118c181915b07c60f9c8c583e5236a03ac0168617059642ec1638eaf072a10dc02f803d078e020c41588b4886b285430889e90c12185c50f86e7139e26944ff89d90da209fc3fe86f707b2174407583e307ca0f9c1f4866d05c20f044f887db140a1e1483c857d13fa118c25d84b1236a462c254843511be3abc49b803d0e92255a336c9a513fe00b430b83e707d2456c86582c7277e1fb433689d4a19727fc0188027005a00841f383e90fb6432c50249d5a19a28124e7c9cf13b118464d280e5004e00b430889d504fa43961e693f093ab00b430b89d5217f0f34163507987ce41e44fe49d5934a0f9c1f493bf0fda19b450287e70fe228544ff829b143e42fc4ea806ca17f00c4013802d004219a485f50e386c609f22b9c3e707d2512c2b982230fda0bf2870c02d0c2e1fb43c882c705f9435e30486170dd1258e9e3941112c543461f283e90e821cfc4f4947b1405269650a89a5060a2762866c031004e00b401090cb88c627ea85fc4b113f542ce8fb919d0a4e481a857c1710ab1429618d89328beb18c42fa509f8e42145284ec93f06912cf6a6b8b3c83cb039478041c1803a006c0f281c0a1331f043dd87f6922324442e350979d1a146a224c8050cf21122849d18f23d614cc7e6459d8b3a08d49705083a1063bb40219030a10701040248f388d631ac435987f6a0ff05841bd94769feb18d47fa507d9e0241a60368400a0cf4ce430f86b705f940761b2901ca0a70c6c1ea50458ef62032821c751295540ce403877c98db31b47bb50178d621adc9df5009a04e0b747994d9b83e2366a0c7c18f2011405616186fb277d40267d782fa9feb01247fa4feb9fd61c34afb4ff5a97e0fd27f5d1930e1246aa7f3d5a724111a7e90f869e9f7f3f74299920c9f773d842938f689f4719843a7842e9ef34e7439c4f1b9e363c7e90585331fb53c6e19e912e9cc715ac2a1450b8a16170a718c091018526863189398860f284418389a09c47011c1f94ded8d6a44726f5d123092a44c26f1c7170631371e6db80d09b5736dc06a4da19b4211fc2458f589b43472424b8f4e9b170b8447b42bd872e55e415e4d7d9af6029c17f49e38c6a278a6a5d0510e1a417269ec8071b421f2a200c0e505fd0c462018311080112c625d84b099fb1adc6a04cf182de391a51fd3a5027101ee678807b147e01f451b407b80f601e454b4cf1961a292c03b8a9e99df1d6c84e48978ad620ba356d009299d160601b86ac8adf1aec2b7847c815302a423c447b8c1e181c34a40b58ade33ea038c4a321b6129403880b51f32343429e90f0816b1274874849121c601c47cc84a521e2114c9dc853d0c42181430386412b1643cc21880b507ba124432590ed21ee4034732847b0e2a0a5c0578f790b02423a05ac0710922129405a889702ca3e443d990e0912f43947c987b38a7a34320b2d597080a006400d9517085501c60388165016b362c05a41658922059400d8071080a438cacb90de80e30594038803f093a12446be853721ee225c806879319de1ecc3568e628f67192c31583dd0116044438a90e3015e3994847805f049a1eca44bd0f700e235f429b83dd02ca006c28f849d0492059c432886b11f6250469e889702221c5467e8cf1082e13fa44bd0e7112e43ba69ec3dd0c9643b4678c62b0e2a548c593416580e212946a580b521da399467886a1007e127424883e10222059402f8d3d0f2633bc87186230c961afc87b908f0e2a093404792c69a7b01c428f8d3c82cb437c67886050c1a11340b284049b17113486f4d3d9a7a43da6a5c53721e134f68068cfd82220f8401f824902ce49f4a9e886480e301c400e84090c0a00a467840b5893a43a2038c49d21d2352c67e80711cca34ac229844d21e600fc80690ed016a437a038cd2b025a1b0405993210802100c03890ec99fb33f424884a51a7935f625290f09a9733f424884a51a7a43b429590f6816b092417592d107c2044402f8cbb10ca02d44074d3da1c633a48784d11aa6e21b267ec6150c0e102400d8cf1892211ee23d90e299df43a422990f299d315ac28d4cd384ea0bfa1c2c24502de0e140cf487b85ae1b8443d931c99770a5c7d146e58c6e1b92137c10904961c5c0878861101e09bc6884cb79242070c06a4ca18c1e181c34d4c9b8bae502a64cc71f0655324631f82b2991f15542174c8b847e07ea644c6a709061b8263ec3d902c220f2636d05b0a62418218fc755063e0dca487c795121d238626988e0910f1ff444346fd81ca40b417e822d0dfa391a635d45b06ad31863a8877c93f727f44fd803298b3126c24c8f4298af1ad423e4c518d121a3c30f4c198fd60eda45dc8bb0459242e4858f1b1e4211fc78f490b9216441c24291049217125c485487d892a21f24edc25515ee276a60bc62d0c4e18c49084b9b8c4e2e6a60ad109225614a47cf4c03a5da127424a8f3c97a7300c5e991c909223d62601d1e91ece12148eb4a898c1a181434b4a87a31e47ac29391e29503184c305869694ff186430586e4926b1834302869492671d441b7431d863a0daa48cc7ed076d204e409827091f303c406148f7807e072c062487d87d6264c24b84931ed921a67ee91a10a52) (ReplayFast.packedGroup 6 0x123c240857d007204b41ef88250ba636d46768ddf09da50d431280eb0a8250e414e8d570106093c38b810f10461dfc431846b101d2bfe2c58da5091a37622c5ce2f0b1529fe31e86e8948b017402f95b2946b36542268d86946735441648d34946312046da4a2f80325592516ca2d093212346ce4a2d9b5a12046dc458b8baa4b9c6ec84a519d915ee2e985d50af62c1457f8587161115ee2e985d50b1615ec638440f845e09d4207826504ce05cc4db89ec944f1a4c3bd48a782aa229a512c7170c561eac354873912ce494c08482bc94470a9c98a4a218c6a01242938f7892f718c4296849f0f524a8c4bd4a1f86560cb470e4a1d8e9e1de250cc9a7033128560348d768d1b1a34343861e942345642469170941f27840fc43d183660f446454a09819638f2500c3bb05e208b2006c63d25310006000800d027527de76091a1088247a24fac04b014112ae56d8a9515da239c57840a1814212aa3edd2d70fb527ce3fe86cf28b127be2d485ed0436519232ec65d1ac10086010906693db0084a2649eb80423142271c02109c506e601081b893cf008497249e1804250624edc0211b3127460108e14939b008470c4141804205024e4c02127cd20c60108830937f00844df44b3804212ca4e3c0211b05038601080e0938b0084a4349c380424a5a4dbc021267126c6010941e935f008495a49ad80424cea4d5c021260526a601092d882ef00840bb49a7804248da377c0210ddd00ce01080328c3f008430f498f931e0b24784498f9ffe0b3477749639f5e11e44758e7492771c842b6851c922f1c5c75243a18c0e0e82336c5210cd921f625a887c842b122c10a48e58f1e2392139c04904e523fe1c190a491ab1984647431d8c6a2e6a0b9c173063922e63a58d30911b0f3c5fb488981463ad20b2c44d02c906c602a81b0801300246d94883804200ac9c4485d87b224ea3dbc3c30f6d20e611d88388743183c1d0483d897e26c23dcc53918611e2621892128de3200c44446ab8c1e223230cc6f711fd184e12688828af7168460f43d7852e2f62183c74b0d550aeeaed837b1402249a140c2450bdd06a6404940282d300ec45c40d98012359a030c48d1d2d00ae01580d9268e018451984c7135d036606c89cd0e461fc495b89e70056284440291c504a2094c1ba838b071a26dc50c95db124e0ab44bc88d4805700ac50440d9a68e0c1a030c02b01b201844d640d9805613742648a3080c313144d4402f8a3a1502015d3470e461f9c030802b264609442dc8a7f1dbe276a015c2530056063c391825304aa0be410e87e70bda4d1c391825304aa0be406c821d0fe24adc03081a904461fb411387e70afa095c12a83bb04a2094c2f88a21138627cc4d389eb09d617440d38233005e28942ae845105160ab44e8402f84ae09541dd89f307ae288c30e802f0a9205a49a5883d0af6245c4c78a2683531f9c2f687b904a216d453f89da80c3095412982f90e4608743f3934704a228543dc85ed00c216d40d44061a68e094c12a87230fce0be410e8a150bda1ee412880610b5606a653f8a0e80c3007c3058409268e0954391861d185628543dc802f04a2146c30c8af7185a27842e6801f0c1610249a3825304aa1c8c3f387ed05f2088c10e861d1856095c1dd8a150bda15f43dc87f1256e089c06c86f10c2612d42ad92f10f1206a427a806108c627b44d489f5138a0f640b48233034e21744c7406184a2094c12a90831e9a42dc823908523620b34047828100c20aea0d4c7b9138e26ac4f78a2d017608cc0b481a88f1327dc4e48a35145e1e242318962942b1f9c991825104aa16e453f8edf141d186630586190dd101de03b818c94271e3c3e64a0d842252549464241848216dc0fc4a059f5e40b2501c021166128060b0884d1142062c522821093ff07c44fec0a527b127ee167959093f317e45d149f19e62457c0e68fa693d308d42cd84d3017620e24ecc57b0aea1e3c2e349d58c620fd24e7c7ed0f99270638a85271d4926963a88370930b1fac3e649579a763d5c8c684911e8920864008679104123a67e885271f65237e14d8400916b08e4add45dfa75e177a38dc0e519a5184638d861089f30e440ce41a98352118c67184f8910f131437b8bde908b12bc0cf47878ea252a23c2c2c905ba3c2a3c0c2250fed19b602486350cd91d267dd8f3c8da3011c02290348cdb121cac78844850f0a3c1438fee8c2f18d44744611822a18261cb8319247a4c722cec24900820244a004573849218bc353948f04c512c631a93c4895337ac88443e3a8e60f8c8c384911e790f9e61a83e7230e123c79e4435aa8604f21f1c48907c50fa6824848b1de50f9e24384a11e9d0f9614d93be87c7128c7a743038c5a5722139c63504bd051624591d880631944139402da706468c7ef852923f9009e2dd87d080430f8c1f283e707d22694181843513fe270450f85d1142a1bdc3fe84b1004227c43c389fd1c5a168c36793c3110e12ec0a28a05130a167415a94c1141a434450e8c950ae64efc4fc85a90f02280450183ed081a460a010c4b1086a0c0c50f8a1513fe27040188027005a00841f383e90fb612a450244b1860610d450f89c1078a2762254d3c313f510d686b8303138227fc4d280e5005a00841f383e913b227f406a80bf142a1b4c7aa8463140a43845094303934a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1ca3446ed84ce1bb2522c21d27d528d60b7822c946738744174a31848603941164a2d857e06ec9fe82fc944318f40104a1580ce018c1164a01875a08b233fc4bb0cfd270e31893a8936b14cc490931713a9268e4d189b51fae14b47da49b58a42148c7de49a393463f92401c8031e5249bc83f49ab871a1dea4a8c8f12b8a2de2478cc4f18bd22ee07e85d490bf2ab47194007800e280242cc00714291976003865c8d63001c3584825800e425a3fbc00721311fd6003901c8fe7001c45d47ef800e326237ec0070df91fa600389b48283001c0a040f9800e03e23bcc0071d1913ce00384f28e3f001c78646c7800e3592357c0071b951a16003871e8d03001c42c45d7800e504a2eac0071385048e00381228ba7001c9574585800e4d4a2bfc00725f913d600389aa89d3001c92f44ad800e1fda116c007045910567558e8f094237ea206c0071d1a4c9a141c9d10ef108ae0038a150855087e035804d01460954a1080d501fa03ec0fcc9e7271906f61d382fc82d317fc39c410183e2034a061c7151441001e115821f037a041c08081bd0506361c6da840d199a001c69a803b0baa10540b48ced01e607e46d2950d1c5e11e457b8dd90116030ca6992a083f303cc20a8a771bbe12b43198abb2b6505a608081bd0506361c6da8ccd000e34d40fc8dcf009e56b467b8a791a3a369429e8ddf1b7e345438a81110c660f7c01d824903f205a46e74415807609240fc8dcf14f234746ef8dbf0c660f8438a841519da013cad68cf71b4a14f468a811102d3547ca108d6f1aa21abc04d895105a221940b48861101e105cad944158baa12742428dd91c423692141cdb5081a33340038d3507d618d422b840b2b660a0c55d8c1d01e613d467641bd99fe040466680071a6a03ac0de8d87146a114c1eb8dd4837b03ac2068ccd000e34d431a8abb2b66065e02f846a8203103466680071a6a10546ea81bd1b2a017c08081971b0e18d427480eb08d70a4440d41018ba636d490d8db5000e34d4666840d082a37540de8d950456087c0808dc91b0e13d42ea92e708d6311227ac5d508fe342a20ac5d3148a0a5c314881b01d61612206cccd0bae10c420692751ba910362188a31037a065c5168d9486e7115c114c6590d2d08963038696832f08ac2e9821f2766567a003c373044a001c0cb83730fd21fcc3bc840d045215fa206cccd000e065c14fc299153108a611487f3066e32ca003c7f506e6375447886810fe60dcc3f48777032e001c0c38ac0800f3754412826704fe001c28f8cd70c4a0a7cad983dd081a32f41278717281210544b3870510c254e466a440d853e3754ad98cd70c4a20943f983730fd21ddc13f80070a3e175c1898afd0e2a502460d8c2f12d21034921429f9baa335c31288250d021fcc1b987e90eee099c13f8197000e147c114826d04960dc44ee829f15fa0f8438a9409082a259c43086a10d8e1ba466a429f8e2e0d34a2788e32811065e1b98229043e067a003c3730452087c3f7885f000e065c68a857f1bbe333401c84f51baa1894478829f0d0a2b1c6ca852b195a36fa27ac2290fe613d4199836f13021fd63fa822b05460bfa27ac5d71bbe34542ea83431cbe36fc2958ab6800f217c3f7837303f2373c11485d7043e1fcc2ea8d07000e0cdc1b7819f130236fc6ab82a31a8a0d345df8bbd09ea2f0242fc3730fd21fcc3bc47ef86e608961158229043e08946ad43f1921e187a1b9c373054208ac3fa82fe86e74c546c383731baa189c1f893b5067a0ce498a8ced0baa388451986811ade33346d28443091602441f988c7106e362a1f8c33907e2087c19e822503ee217a1f8c3390fde1fa43e581f91b9e174c2ea85bd0b864c5419e85d70baa0fc472f854287e3070c28f85d525ce4c541b986811baa355c6668d871bb23694087844309120fc21b9c33d15fe0cbc31d8372960b18c421b939886e708a410f87f303320e4c9b6837295ff0e0c3fa822b26fe0bfa42fc1f91b9e1fbc3f485d30baa217a518c431037a28c46ca4afd8bae175465e8e5f19912bee17584a3012d28fe01482c6946728cc023803d197128ce6818039198515fe1158229043e08942bf4a31999a10dc6c34a2d999a10ec6da49d38cb61a620dec5d70379251e0238a3e87e3011c1f847cf80823a9230bc6331659162639c85ff261d161690d84ef1b69160e94480472a2515fe6ad8ccd030e34522bdc6170c6a4fbc753446b895a36920fcc46b0ba6302c0fc846b0baa161460441f983f215ec2c1815908d6174c2ea857f18f6320c2c48c708b0715ec0fc857d0fde1fa42ea83d302b21f3c8038e21272a361c6df89471b4915fe2c185950afe31fa2c1cc730b0631ba0b1c163116915ee2358ae483f311ac2be821f044a15ec0fc8ae50af634540e68cec8af711ac2e98c0b0afa15ec4e985d508d630442c18c0893a71fbc3f487c88af715f43f787e90dd61f341e9858b0afa175c2ea8b290a3a150423585d50af628b42cb89d2945b2bf42bf8afa8b17185430386e888d711ac2c58da488d7162c2e98481091e121c23584e7145a36044968ce688d7121c6c3846b08a628c2235c58b1b4a121c6c3858b1b4a12042358db50ba6139c2268d9488d733342058aff0c7a37542358d150d02080422e85d309da03ac69a8cbb1d9a28ca235cdd5087a017c57f858b1b4a) (ReplayFast.packedGroup 6 0x1b9a5eccbd905960b847824cc39af632f60db8bbe86370a7c18d8f009973061c7ee4abf94720c1455f4bdb95fe0c1440b431b825e0a7c02689df1b8d0a7e097829f063618ec151937f262a4ba4257936d03f623fc2cc934319322c965ed8b24995b3c6417291029933212c17294fc98331d6c2eb4bd99e320b3484845d7a71a116a18dc29f025e0c6c0fd8f3308cb0b948b64389a2da0b9479a8f2b1e5e1c1489b431b81ca00ac02685d70712119402693152102181400a8db7277e3504015842108b201ac91989c506363062232c04d13be53bc6d54389809a0a8484080151b6e1fd214fc12f05c60b84232863b05464dfc06b92e900a24db41c481fb0706381c793932f053d119609782e308ca2f6417081fb1ecd308640387ca97b30394015804d0baf03f42eb82a104ee277c6db93bf01aa00cc16d89e1045a04841a145d7809a039497486030c0a00546db93bf01aa0b1c0be80670bad1196081812f29de117c98a8465277e277e4ef806c977f0b041084465825e0fc60269484842300ac13383f083f718fc628417d84fa27840bb822c825f32b40be812f03f613ac5ec8637025e30240c8c97305f504be0be802b184204bc31b8acb12e64efc275412f984205f42758bbf261636dc61086eb096a05f4496812f0056039480b93bf01fa0b6c3748cfd0f2226c41088ebb03210846136817d2c2e09d41598375176e2b8c1c69013068e2ffc55883130422281c0b08231114a2fec427880927c611943e64c2197b205f45df892d025e00ac565930b277e402c61f40ef81de308471584452071308621f84411c6d30066008ae2983f1c345fe4bd9977e05f4496812f2016352c5fe4a6983da078c11647f581a253bc06a47db85ee30d20bec12f204e1f6c0be802b03f6162c78082ad0c6e1ba435b89ac83f7039480b8c9882fb2efc09781fb01d603940be804f05ee1f6c714902b059e3fdc05180d5047e041c16d93b3089a29a48149023007215a23edc12f17b10bde80b8a7e82fb05f460f42db81fa0b6a0bec12f17b22efc0fd80e526160bf467e90170dd218dc30186eb1b6e04bc01582f701fa13944d880d5165251a40258347075a1fd41168e47202605f43ed845a9363039406581b30612175c4d88a150dde269c5a747db91aa15443fb8543005a1f6c610905a85ef07ec80b82f6827320a493c813899670a949b641fb83f632b60978bd9204d29a60978f7b05c63dca0fdcbbf03f61bac0698737a77a13b2294c02d0e150bd6051873727b107ee5df81fb009e03446db806d05ea3c020fdcbbf01a607ec0978a6905960b8c82a90051c7240ec05182f101ee1cdc7bd8a6108fe124c82690650d7e4af46f385b120b214a43854a69977e034c0fd812f204a40ac5348495204129a60978e29177e07ec81582cf1fee0bc439b8f73204a03dc21890210c5a29a4808845f054a290251dca3b078a29c2617c70d01ee29b20fdcbbf03f61adc9858db7186a0bde09986e883f72efc9858db705ee03445df930b05fa08741119529025e36dc61a8c2f0096409c1658ffd1c4a11fc07b80d30dd629f497181fb0b7229ea641c7f10fce1ddc0364c7f81461afc9a187db08f931be1c68bfe98bf0a6c17f4acb8c6e1adc5654c1f825e409a16dc04b1176028450a412f85be0b6c097916c8e6f028c2e981e700ce1752097cc1f0d6e00ac09780e518de326439b86371597320c373473798de2efc4968c1f19fa04bc07286b705b61cdc37580fd0dd2180c63f82771176450c16d8acb1d06110c8b54acb85b6317a39bcc6f177e24b460f80a319fa04bc07286b705b632b413f86eb0f3a108408382b315964d3c11f86e901aa0cc43108035254a21ac4a0943313c645048a291490e6e17ec39c4cad925a2b2cb0b4c8385e6196c6414c6f825e039460f86b718de326696f82fe98df307c35b9541183e10c409780e50d6e0b6c5df8c6f04ee326437488bb0c7a450c62fc27f18bd326613c80e50056162c510845e98df307c5df8cfd025e039435b8c6f0dd603f4374860318ff31fc1108e470fea4d3a63fc0a30bae08b406a83ad00960d1a637c0a319fa039435b8421020e08fc375934f0dd20354a348603009656a41a4412f983e1adc16d8c6f177e24b463f84eb2a8204ba647d14d1cfe10dc8a0412f855a2b2c0974c7f98de307c35b802b05e631fc31b865b0dce320e34a89d193a213d263fcc6f177e307c67e82db125a30fc56586eb01a613c43c8934110121f32637cc1f0d6e55045df8c1f014630d467e82db0dd63c049c280d306120acc19891430862317ea1989e298a3405c3744c4f986a25cc6db4c35809e0342618c04f284130061e28c0087ff189c1ff4c2fa0420b2c7fc4c2b87ae455260fc2c905b6428260dc05d0c9a5542604c6371d992fdea98869497bf03e40684bd985c6417a5e0c32100652efe6bc9008973704740194b9193521f22596d22523d11e263c48b2c96e706e42bb4b4f824205f2598d4f904b512ae1ba84aa95ff537c55f47af8f5e1eb48fa47898f122bfc5b947898f12130c5c84b2da4d2294a584c0c705fd2bfe2638b7695fb18cc9ad4a9b85ba03d40208a9b15ed1d8e38482df0ec52bde0208e308acf1d3c2b34ac786462aee14d83d490f71aa443d4aada3c643a485e915d0c22472254cc1b7006529a60c3829914d115562aa942e94f3)) (q (ReplayFast.packedGroup 6 0x1f0c3e388f105fa08742f785ed09d917be4c785ef060123c631e8ecc902703c477947a1875202ac6bd46558caa04bc15982ad00420cec96587a105e2151c385878518d91e86010865505660e34036833b025e09fc17e80212596151c7d7870b07ce31b416e8c1d1e79195609782b30caa0084965833b0a8e2fd463682dd1ed23b742998f3c8cab04bc0109017055a09d413c86e90dd600543de87c31c2212b42c5802125960acc19d838d0eba116c2a3854f05c700b41f38c04825f04bc31e82f7189d04be985812f187e03941568277005600846db93bf111233f41d482e30dd64b2c07e88bb0f8626c42c58b29045a12b42a38bf5005a154c9a542e3825e30fc15680e5056609d413692ff27422ff45fd8bb7156231bc165c7a1140d04be010812f18a20b2a170c7bd0f8612b2097c021002a04bc165d51f08be1bac3e18ef901a504be6db93bf1af601d61e786ea80cb1814974402180ea04bc032863b25d2008434c865b19cd0196097807500ca204c98a82cb14c223c432a42cb825e008403a82cb262a4ba430180150caa274417f42cb825e01d498a80212c2e06de75d820280cb06dc409812f00ea4c54010865505c2080c9748603002a019417f41b780ea0084b0b8f0101ca0b8c409812f00ea4c5401582e10406013497482cb00d648cc30280a31a8205dc01981b7045a03f44fb4433991e2bbc73d84331cf12bbe21d84412279282e9ba838326fd27460328202902704bc03a81fb1e011ec614e83fe8cab01d4010961685c30b8c1708f431c0e110c7b7459992e60bfa259cecd05f50b2e50582cb05c64c1a0c7c9a71461049e4d39404814f0dec55e4075825e063c1538aef199227442cc8bdd054609940158655195a3ba4577812f031e0a8c664802b04ca0a9c5ee859913a219540938cd70496298402e8021187e09fc17f89ed043a029c0748065021632f42598bd926862afc1ee865100ea204c799809122ad195630686550d12303417f8bdb0d0708749794127825e063c1538aef19920a8c5ee826504ce00ac6568c210d06049c4db87b119ed308601589a9184133265ee812f031e0a8c13295be99171bec4db87b1058d2f76097818f054e0a8c551840097b345541728f2c95df04bc0c782a304ca099c015897308c91556034855495172bbc1df8bdc941733546648c8b0886338a4dcca8b02790e2672890c3088642aa0c7c12f00421e4c09780210712282c4ef840105fe0bec05389b909d621e40c78c2c941700ac4ef840104ca559c4f64389825e00843c9838891e3322c1728f3508863caa1c4c9b911e204bc505859905e209e413b8bd926860e22645d1750886451a505c021025e1e4c010812f137223c42cc82f104f209dc5ec82e305c2381c7b78a0b1e86110c61f4a0b9ede381c07f823f1416110c3c98f4291e304bc4ef8db704ca23c49df80d091e304bc4ef8db704ca0344097826504ee00ac13389df13720a8413c8db7137e0bc45ec8dab13c2051c16386bd0c2a008411f8d0b24ee08ac36a8c8b040623c265cccb91d81322e13b802b13c20bc413c8021047e322c091822b2bce21a42db8d1584062fd2685c277005627841788db704ea09e4a77823f13ce322c3ae95e71a0f17942564d03aa8a2ac25e3cb03040526e6015812f13be0994232812f0542320c0108bc7277e3aec3c9802113712f1e09782671d990d567b283551e790c2e75d8d5e83cb2f1c7924021825e008418581e519cf290401580e505fe00544db80d700364fc471d890e83cb0c2c09792e900420792671c2cf2145079600a81e505fd0c2e1858021025e09946718ce70d2601b40934cff828e0382093c02b024e051c4f64ce3825e099401095bf19ce1a4c6714939927243fa67bca5d060a31041e08bdc94bb29741e08a7099cf339c01082b099cf00841c6806d19ce0bea333c6671351235646a845a99cf0e34036812f067a0994185802119ce049a676ce3b1c79049e01582ff13da08740934ce788025082185c021025e0c2c153868b0d26339c51d8cad80da0bfc07482fb014e0874097802b04ca12cc4df8cad02e62f6c4e84ce780420c2c349906899ab3a241678e489993426c167914684230ee43cc821099333b0465c9130981b0bfc4f68227014e4f4c1634a619d120b946fa4a3b809a4afa508ccc91e610c2e010830b05611a0e51d83050d051b5661087eb20651a0e57783c5077e31045ee879118410c2e1c6806d025e0cbc19e8cd504ca09fc01084310056339c17f82fb13da088c113926502560c2c66b8faf10f23264695916d0a6e0b9436986d514221a0c6fa487994c20c14606430b85c60b847b78f711e06381c770862525a6017401c868310f20c141854ce7871a338e03680210801335e77f82e520f51bb69bb92610dd92c865908e3a99ab008466a82b088cb0bfc4f6822305f611946be832115e93356010812f071a0cbc03682ff05f6088c6be934f08c90a7e1ee83df22950086097829f00420a8c5204ccd9f5e0f8a664c0f501e239fa661c02b044608744e681f688cb18fca5d402180420a7c520431b8cc6438a010c31b0042330c232831b00423ccc661c2e305c23d9a5ecca2d197a26fa010c27704ea09e4097826504ce0a8418d829f00561ba430a86b700422f6410e80e709661dec5ed4cad998626fa4e8ccad05c60b8479346e793a2) (q (ReplayFast.packedGroup 6 0x12b428681b114561de430f82c3137e048c123877b0eba153c10181c0945701d409782670056008419c82b104f226a44ef821f05e209dc1e983cf04ca51fc28980ff048e16fa286c12f00ea099c015802106720ac413c89a913be087c3e284ad04ee0f3c1e9840f04ca14343bc84090ef6116c452c54f0eb919f633e8fc691473b5477084891db1143682b826528fe16fa10fc12f00ea099c015802106720ac413c89a9079e4d0c1e9840f13be0cfc23283bd0f92201c10f81b10a2626245728ab30a1a3012289c2651b55087e097807504ce00ac0108339056209e44d484650f92202440383cf26860f4c2078265081209b40108339067e0ef422d845f043e26245728ab314c21436577813508262bfa0fcc37b1771076e1328b2104ce00ac393861f058626fc0958b29095d04be01080750056277c19c82b104f209dc17881db0a1a07e4207833f033a04bc61f450d84ce0ccc19f802b114638ec07f84af28a6091c1ea82c1057e187c4df812b0a1a144c2e048a384ca36dc96a41db804201d419c833f033a008403a83390056103c0fc81db187e0ac4097c26d025d076e010807506720ac4178827704f200ac13389df06660cfc0ed8e3b01fe12bca29824707aa0b0415f861f137e04ac822877883b7008403a8339056209dc13c81f90056103c13389df04ca0cfc6db89bf1406076c01083390ef51bc61018ab08aab0ea445141db80420cfc0ed82f100420ccc19f81b10aaa091c0918ebb13a1155601088890056203425686f104062c0c2aa8c9b0a9e187c09582c1114707841ea46f19a061bc20fcc02100ea0ce43bd802100ea00ac4ef81f9114a0c1419c840f08ca28ac6238bdb114528ae01080750056277c0fc88a5069e0c1419c840f067e1194385872d033a2f6c51548a586720ac4178827704f21dec5db48a390f21b5c898484fa90622944278655114641fa5dbc26706660cfc01590571c7612bca29880d07aa0b0415f861f137e1de40954aef95de2edc297853122212ede885853322692bbe7d28f9d0a5a3e820fcc02100ea0ce4158827713be36dc4df8265067e50846db82b105e209dc0fc87f501aa34ac07e812303ea1502571c5330a624672486c65d0855119603a890d00420cfc015826513be0ce4207846504da2b8c9df82fd187e2914097c77b025d27460168d14921b27443bd807504ca008419989d1056209d413c8c83067e2b8c17e8223044e220c09586eb00561ef43e184ad0ef21d74283854f12192b8e03a8a718c7e3b324e8c075067200824c5c06d09651d663ac87550c3d221616386150655037e97180de8d571aec25640ef9fba0b7c7bb40df89a62a3203ac075245a0ab406f80751316034c3558c3f110a30c461f802103ea529427880ee8d57008406f898b01a607d4a5284ed01be0ab44c589d108ba4e34027802b0fea36dc00a89b70d5610224e8c02101a607d4a5294b493170ab415980df1315145e16f85470e16145c434498b80da36dc1a7827500420cec1c58abf1362034c0fa83d3186a0c141369483113e256401083bd10f21b5c72c895b8a8e1c2a182ca71060a3102451d483113a25d433b86552ade30bc50340ef81de216e16f89f68cab195461c466d90b657620dbd13105be406a06fc2ad00ea037c442843104ee00840db922d01ca00ac02780a3006619b411f81ef03ea100c0918540910b10c475d8ffa8cdb013ca4241b781be10c40db82ac8bdf3efc8d042ef8c0a350206fc9df00ea037c91641c197f62ac45ff898b17f9037e6db93bf03820ab413b802b009e00cc15980210676039417780fd1652048c1e681f51a82150406f42ef809e1fd20e0c2b307160084196833b071a36dc05993bf056a0dd4156827704ea09b4075807504fe0ef40e08bff156219b40658bf117fa1b4c400898b176e2b8c5fd948302c208c497f88a5113e228c25a8ebb17e6213c442895b0dee4f8c177870f13c617ba4c5c2cb176d19b6072802b004200cc4c58247024631fc5f88b2907a607d44a885452ac219b44e88bf493172ac41368bfb0fea12d45038bb68de32ac45ff8bfb01ca00841de8bf5005a1bc4af38123131603f484941c18566008403a838b06760e346db82ad04ee09d413f802b20ae07e401981c108b517be74d83d7230507060658021277e222413680e508be03f47d7938d14b617bc2a385430aa2140c11683a9038117be01085ef0b8e1f14256854f005a29865de8c27156e308c1658c2494b70b7c8d08fbf13c517beab085ef180927464e889a28cdb48048d791e121f619b490749d18a6614c48d341f988b636dc072802b08be03f40fc8b288f0b1e149658f4a825f0d3c55f8bdb13a101d6159838d05660dd4156827504da04bc03a82f714b501d61598375055a09d4136812f00ea296e1a789d107162afa4e8c9b10336520c0b08a6d114a213c6e142e38eba12b203ac02100da4efc159833b00ea1bac1e78d7b268600a4010806d277e1e8496587bd0af21f0c2a3882505c501d603a8cfc931f35f417d4785a43613bc4c741bd837a0d12166c7851de60b3480049b194b60c145e24655860a29aa2f7d0351eee14bc82d412f8caa04bc17b8c3e825f195431e812f055a09dc13c802105ee17bc37587c30f8e23c45a0802b09ea0bf47d1821d0bda13b422e48f180561adc17986e68bdf01b417b80210dd6) (ReplayFast.packedGroup 6 0x1b1c123880b26ba07d459494690dee1e84558838d004201d40fa8b2928d21bdc344869305520b7c13a804b01421fcc50b85668d8f01d40db869309ce01d40db86931b921a3c01594ef165251a437b86c715620e34a7782df00961fd46d590150fce0a0a37bc2a30fa626fa0dbc0e500ea01b420093bf05460a9413b81b720ae091c6e485d51d760b7c3bb8ab0836f01b4200827500ea0a9415193bf01ca1f6425a93b305b60b7c5598faf036e2b0433b80750cd22bfc36980a7156a1bdc38789651256176c8d0885b890e475a3ecc06d080209d403a82a5054636dc3fa804b009e0b7c55984a915fe029c2688b2c8f4301d46e480210eee4d74a8281f528d10b7e42f82df19310b9617288e68eef403c16f8d4c8ecf24fc1ea475b9a7e13d23acc4a70ab51bc60a4803288772cb43ec82df238210ec76046c381de1a04906905f21ea2bf408786c28d030b7c80690610d02416a363c85b20151a0608787171336238c6f142e5867e09a645c826905ca3f72331c47f1ea115e6965935c8a1703244f344598d6a0f9a1bcc0f901a90da67b287671ed10c5e06a804f08bd0b7642c842c85571a0422d42699172061c1728ec083cb1efc3c78cfb1311076e036880d095907060c7845c83671efc0ed418f81fa03ec11640758366063c03a8f01277e1fc43f3806d07061dda031c2fb05fa018c53041b380ea29040c780750056008407293bf205a4a0c3f680150032019c4db81b315761b1c0f09452836707040d98b2083830c8c1dd418f80ea3c0407281c127ba01d478081c104860084051818f01aa51a4027804b04d249640f2426980ea3c0412180e5004229d417f92510d9a080c18b9616831f00ac0f080cb031d079603a923301460354027820308b6585a0e0c0751e0203940e09453014607040f280751e020394872802083cb028c03a8f010382032c015823f01ca00840f0822d02ee391c30690be838307040f280751e020394134837920e607040f2857900ea3c04072829b05fe0aac98a922c855748cc22d426980ea3c0407281c120e601d413493150af2070422c806d20fa079459280211f5e26243df87c5183212b2134c1c10af248b20e0c1e500560084444946904d20aac3aa801503810aae03a81e528d2028c06a804d009e09a483e806d004222245928579079e4d0c155961704062c0c3ad84ad0f8a558416f8ec12342110c90442ab804207941e7934300ea41f4036946901460354026804f009609a44448b250af2116c2188021271a1d6c25687c52ac20b7c52d829105263b22134c0211112028c03a8f0101ca09a44038a6118bd09a603a802120fa09f43068ed283cb0da401083d507560afc1608075164a3c040728579005603fc257824703ca23fc036880d28ce198c7d7922d262a09a44c4850b0065079603a8f0101ca0da42bc845903ca48cc5a082fe83cb0084916833f06724c5422d96170de20aac0f282dd030e2eea22ccb25072626040d193151f5e06aa1b4c02107aa0eac1d482bf00ea3c0407280d528d20134027804b0eb2116407e822d06d20e0c49f436982f601d4780806d20fa0da4256880d09ca2f1cb0b445980ea3c0407284a708b24bfc47f806d101a12b43ad845f02951d6603a8f0101ca1d6417f8b4120f91d6603a9233040649acb0b43798ea20e0c81942dd85ba0b9410193151dee0de46f74755900e1c7a1b0c38306c22034123822c88b3357c22c96168cc700ac25682ff0eb2198c13e457980421e8403a86eb079e3c04766829b0af2180c5188d7c8af300841e78d7b00364d24014802326861e843de87c70af20f4c3e186b700560a6c6be84ad0b0a09f41b3831b0eb61d643aa83450c7a147429f8324946333c45184a618b0a09f2501c363095927a629789a293bf268c29991a888cb0e2c341440f865a0eea167cc9b0eae187a120c20d13d104be2998f68814f2f0c0538c3a819b08e451c407580ea04bc066802b00420cfc13289df0672103c1e993bf05f60bf4182826d0446039c522877b157e0d3c10f8bdb13621d040b08357113a25d43b4870b01a20902066c12f08ca01d4010833f04ca277c19c93bf05fa039c52280cd11ce280c17282cf1e1528ae3cc861e810f03c40434a038ef63f9c65c8ac091734cbc70041e583ca0b9498448a5809a5082255c4eb0a69070645c89b6825f0084097802b00ea0ce42078265067e11940e0819d00420f4c93283390955213e3bc851382464d2a255c77b17b6239a10fcabf069e2f6c42789b08383008403a833905620bc401589df04ca0cfc0e093dd1b6e280a0e0c02100ea0ce415882f1025e277c0e083d30a2641ca0edc7c5095907060e0851f004201d419c812f07a600ac20789df04ca0ccc19f846520ae1dec0ed88a51b56040c47384b5089a2bfc2558a2b043d2296010807506721dec133802b056209e44d4840f13be29843e2845b095a1de44524a6180420cfc2a341db8382008403a83390ef6415c09783d304ca2c8428f826700560ac413c89a904ee103c4ef8333067e11940ed87e50a2612bc081812b096a26fc80a861f19364e3410f88e715fe12ac515c6d3017e3dc47a48f171dc2381c7b780391a311436286932f1be5239e791850d85ca44c210fcab3181e2ee44738c0a838304bc03a82670056008419c82b104f226a4178827704da103c4ef821f0f8a)))) (q (q (ReplayFast.packedGroup 6 0x135c224487996962712063c007018d11fe884911d08fe448a43ad1231e46121488e485f980646847b3849723d114162828b0a900746748d185311f6d16c62a185470b6214723fac80f117a0fd2240c43b23963d6c2459190887710ec24046dbaaee1b6a3eec52513d2466a3eccb4b13911e6688a8e7300be1e623dad2b30db51e6689891091ce6406c88a862f086e178a3cad01b1fea4422092c12504591e1601580e08ef3017432689fa8eef123c20a43d7a2d6409c74183d722a11c9e779849120911bee1d783468def46a44ef919913451b0e2ec8b070d8506460c885468d9b048c41246c38fba16542cb8b008cc70a4483144818902462433142cf859e12b2340cc5d1749195612192588bd70d141e7832a815b02b423c45c39d7a0a4482d45838192032c019457589562e622b9ce730522406a2aac3c316ad145e11893e28a1b051c0ab80328a1305440a180328a0f013c089450596da0df454e44f99f9a41448f491e514364722277c3df0ae513165b48b6d153a2dbc3da8b62895749b45cf449b97ae0efc5744481a322462479f41b98a0a1b320bbc1b90ae902c611080b102ed11964f087f28877126c24084931e7101a60348171085d103e27481230a850ea60bb89a707250a361468c1a85cf3d7c82a82e722c50d8677782e91e610b4686082d122c50c167ff82d7204902860508add07822bca172c05f00ba41d216fc6bd09590b3662189bc859353f4248913e83f33b04904905f07ae47020edc1551a19064649d8542824f195c3ae40a1878a0efc5f040758c8249da036c0e128a5008655981f91799001e0038a41032201d4050863700420a941c8898a80430644050800700ea0084164806d0d2630fc093878505460cfc52282f8824f01d43498191014218dc00380212a3e049c62784eb1e960aa490d8ebb0fe901b6164819100da119417e419180ea0644349806d05be001c0108abf05920bf417d80e7054a09d45ed8fed1946076a0c8c2c900ea028431b82cd054a0642166c007059230fc16f82a91d7601d40508637000e0b3462784aa85bf0b240508075054618dc0c842c98142302403a421f82c253b4a4141dba12a0b2442f412b844e1b8c17f40a18142001c78040a1814248b409581db07221f6401040a1804204ac0ed84f903de0282093c02b0546013451d87d3024d076e095838d043e076c916421f800e2afc01080750256001c0ed868f00560b7c6518db70fce1bec14141db800e076c10f8abe83b7008403a82a302560cfc3498007147607d455f8007294a13bc90d850e8257076c1c5812b03b600843ec922c825704ac0ed824500da001c03a80211b6e328c0cc822705fe0a940ce41db83b6001c55f922d043f008419c82e483b70084003806d1b6e328c095807503b6087c15282ff05f6087411380e9004222240038075060a0d8422888791f5e559c069951f10ea4c8c3f2855d2766001c28b956086c3001c010951f0bd50c1600380752a0a30fc3bb93b30875087e00382df157d076e151804d03b504ae03a812b054e48b4036807502560a9417f80e7044e087401080071946066410f42698c2a350210fc00702560d3c32a8abf0cee0dfc00380750cd226c4794880312fa24acaed80f714c6131453641dba8420bea095c1db025648b20edc06d000e00840ed8db7194606720edc12b0552001c1368275043d04ae03a8021067e01b415182ff148a001c55f8269000e19541a7807500420cfc03682a305fe291455f80e705f63ad4074822714ea00ac1de804d14761bdc19983cd07a605cc0958d4103b620341828bdb0ef218343da875d0a0e1c2a179c5330b0509a6134850c82fb103c1ea40a181a6001e03a87a1000d005631b936d20f9001e00a8007014201d40108103095e03940be8453164a48b41f1833925ea0ccc7d78a05003224cc941417d800e0394050807511ce0bfc32d8dbb0d31005603a80a10d3a2a2403680070206114c75083e31649001e00a824305e601d40508021071e01b4544907d277e3504371888907520e9c00340ef894e066200ac0750f42008403a80a105e603bc00a817d05364efc444857e82fb01b454493bf1b6e3b4a077d34701ca05f200ad469268e0394179807501424bac01083d5065a0cec1b083950ee20e0c71382ff0fda00544db88e70e4e3254077436181ca01b483e8393277e0d8c444855506c212b2077c0ef0a12170a077c6c301de1a04760829120bd1d9e3cc87950d190bce07280a1005601d401082f302fb08fc06481e1019605f417f902d002a322a179c2f3202e550403a42f381ca028403a92eb11fe03f4a3491cd00ea4bac010888901461754476865b05e609f449f87550ecd23fe03a80a125d64bfc47f830123fd23fea3484a700ea028497580211112028c06a804b11fe196c179827d127e1d548298932927f01d40108a89127e0b1a47fc0a101ca01d4975802111db24fc837417d8cb628540be48e7802a4902471c0e1274122e6400876c90e718c431a887320d50eee1dd879514550286050838b01422f2c050838b0142090c01088b9067e0aa413b80e50baa2a8c9df48b9833a02823facff30592393a3ecc33f0339028603a80a10f4318dc628470f9c0223b47a346c793ea063a0dbc63717ed02860508075245a0394151840120e61a4c03640a180ea06dc34980e50042) (ReplayFast.packedGroup 6 0x12f625e8a8309762a32584c7ad0b912c1e7fa918e939f1f9c4e743a186620e8230bd2a90c66098ca62861695e304843f749858fca2612167c2cf0ab52bbe5788aef0a4e122c77d4afd83d2077c1164af38cae1fda55fcabf1c6d2bc6577848b1de12b6e56d8efa95df411c293904e95db47948f5852d231d2ba64d487cc95cb1e3c84f4ac3863a18cc31491ac8a4342cc290852d1585148629091a28e43387441783b507661c847484adda34a3dac24591da804b00640124adb8916413a167c7eb0fe20b3a568cef3206a122c8244ac38a46465a519ca3329cd2b064178346957f2d9c74c4abb8916128c8ef499381a6055c0f38bde8dbb264c36e4ab5a6263a6c2528df695670efc1e28be4947f1af41d78a3f0fdd2ac61578014937726ec5724aa395462da2557ca5301762b52551cc3d078a2bb254dc6d70e7128464d487ca81eb284407a80f71be92a669478f22952f30045ae4a8b800e277253dc0071611272e1bd8bbc8f6339cc4e591088e9b09fc00a473b88861ec22dec74d0e75022604485bc94eb2b441e18b5894c7128c74b4a3b9c3614cc761412f825e3b72500ce9501e23cf215dc239057527e61548014939710dc88a42df85be350205cc0b9134f2b6c54a837b15e1264e95983f28163089c0584933959e235e05d8a4891472d3c50043ff87e627e41ff47b58c5a2e8c9884787809a2d0a3becac307822aba2f5c5eb06911bc62a185510de11cbe2da87d081f303e4067460d81ee24ca2e9c3412a5e0d22282c793221113ce31687b507e90a6631c84068357442404b901a802b00543bd81ab122226d200ac01505310dde31e82008533244434e800705324c546b88b1b16322c3433c84f28357001c0d58377262a35c458544f38a0a44ba1bbc1ab0c1a0a6400ac015048a067c0b6868324f628d47808a5b0ba64a0a14cc015000e0a6440588a326521df41bb874f09e61cbc5ae4299800e141414c460d835600544c9845e8357005448881ab0c721a7434c8657295106ae00a89110d3a3ba40d5927b0d0609140cf8a3502da389c17f41ab92221a7400a800703561e1c1bb41ab802a244434e880b1e024d741238ee90c1a296c49f8ea111ae06ac00c811314292696248911a92230054488899389ca3c02488c01525fe3c0246bc7871c4d21e631c840890e34d5c346c8090dd50dc675d83708d0f4a0c52d406980d2116a00ac687002a49ec7808871048605bc37e4687802a3c042e9c2550d0606749ee8871009615ce05189a68953095402580a3134e174a00ac0150ef6001c00a8505180e2c2a14cce73225e4424221867a802b0a6400a86871dd24efc7804015802a0a6614c8f01095218ec34c865b14b512a6003828f16150a6614c845309524bac78080c7145624fa254c29908a2114c3348007051e272c58b8a9716323c040758799161e2c4430c80c70d9e2c74282837713b61d5214cc431000e0a6498a844f051e3c040758b3b1d6241448db805f12650a66003829925d6040c46b429988ae10c400384a9051e272c54b82991e02040c2538377134a226c035868d10f22cec025850e8533001c218850509510a3e2b9828f053215ca46bc85f1ad6293243ec4a31d2912a680d910909522d9a372d32b11ad1a1e774863704aa1a1a143c287163d1a1e37286b70d0d109e31c936c86e331542138d970cc20dc239dc74f08591446288873b1d7e10fc74a473b888a11048cf47358912474a378c5430a8e153c488400180020202372c69d0c1a1b922fbc73b0bee1cd2373c15b0de10a3e1478e328ccf196434c43b7876a0edc15f8a988903264c43e8480897b135425e448198b2469c24e8f3e887710ec2408a6314750d8669f866685cf0b9c1b082eb05da4092343c6370d0e1b9a536ca6d1e7e073c76a4a6d83a2072c7dc4a63894230a252dc0c70801291602393a6897312e45c9412580660486090812493472a2c5b547dd93f61baa37bc6f7134614c43ee48a39016318233dcb0d16f619ec5bc467d914619f424884a31f6129066f3861519d11ae635c86bb0afe2a224f4ce630a8d1aae35c86aa898f131c4f44a3b9e76123c8c244c7a5c629f42638c68933b12fc4ce471f8e3e2982518c02b09e904a608e812891173d648e4848f23c916de2db888a9443001c5ae46e594421b92516d15f1eb6072c7e74a2b999a4efa510c8070505286e0448900940b031c9df49fb85361fda1bbc3771615183630686050d3127ce7d793be90f31d4480a887886ef2d141bb8a9c8df71af475a86fb058d27b678f919e93d329ec63384c91901279e28f8d2a93c31fb414d817c93bf2e1c8178b8493933f347ac81cb22b926764ce8c48844b183c11249c584460bf2290c52123f926f68a18b67204d26d631b86990c1a55024d8cd7b277d26b68c78b6720a1262e1b283449303151c2a185a90a3925f68b78fa90a6245a24b2cc6d16ce200a170c29b05c124fe0038b5e87d32ea41f4493b927624fc81b848f1dd524fe243848b1de924ee77690310942412a3b1c4830ec522ee0158a20890b121454d423d81f622ea0a0c23d028124ce0038b96887712d421d492b808e26d22c6c58d13e51c8e39189ec91ff14cc6b443a18c2a0e82476c00729b1239e01589ac861b001c186488981ce28b223ec56b0a6e181423e80290c0e146a329c03d0ca516761ef859c8893)) (q (ReplayFast.packedGroup 6 0x6645e492770c0633c452d467f8716090c0cc816d27a24c7c51a868707f6090c0cc82551432028c25744b996fe19fc25c8baa846f1bd411b8a6a8e7740fc4f18fea8e6f126c4de46f5819a2af2379c4951c0d1bb6765849f1d8d1ac6735849f1ccd018674d80611d1d198e24f84891f85193674d8e8f092237da308c0c719a517c606384ac8baf1bdc2fa451d854a175a11dc23b1e020e34034833b0dd60f4c28e80690f8e10c4003870b159e25944018c6d0b422c6228ecf010dd60e34034833b0a3908ee780838d067201a2066c23b019916e62f88aa08b3f291c52b85b9146d12ae255859f175d17d65468aa48be32e245a48a07170916e65038a528a3b151c1d0c7c700d104a62a185af074204a428e4293800e0a4a2d1c3db07ba45ea2ccc05f0b21163e113889a84830904470454d8b461eda0cac1950096064c0a680f88a533a0c14e916a890f121c79942938cc624ec1498adc897f45ac3269076890f3c547858f610c223d3a1b7c28906dd115653c8a2e87cf12fc41e43b7901221da1bec2d71449095e12b8b9a861710c4185436f8e0a1de20f2c7bd03c908465df821082f305e446a4315807a1cea171c323076d074637986f510c104ce2eb82b0823b11442ae40c3928217da02bc34700ae2f0203bc37d00ed02c60208b30814f121c5164069814e3c0437595330b1600ac1c58c47033a05440a1939500d213b422f86371d9a1f62034c80926c60e143dd8068814f3c0408e813301860cdc19e8529014e4e5400380d3133e1ad45af83e713ba242a053c133023a030c29480d30c7e0cdc76686ed133e1ad419e82652a66162c375802b13e2037c05380b108aa07443dc843b004226ec87e41d181a61e745ed82e2814f54cc01586eb13e2047435a813301be034c76693b90a76261418a836f014e074222ac0b113ba448a058c0b1253e0dac15184548a5318fc19b8ecd133e1ad4375858b2796056462e935901be001c55640c3800e1bac2948a130266153408e8811064a315c404858b26b200aca998aa901a609fc3ce843101862d8a294c54d01a6047409986eb0a5226142c7863d00a64e5429d86e91d9a0c5435a800701be16644ee81d106622ab20e8d0fd1e42446c89281d122411666069802b06fe02c4ab8458f8a5209fc08e84310b1d14a62a680d304fe0474099858b0862560c00384d30a52463c4d68de11b41153613f811d02661bac21893cb02b24e542a6858f800e134c5768ada8a9b04cc0ac939502ae047437593cb04fe162c21887b9000e14a62698a8715b5126e4dd8b5e87cf18fc2cc436f81620dba0a2c58f15a904767808133028a18dc76683e704ca0a8c08e43e78dd604cc0a2802b0b164a9c39b80d32a6618dc229827f0f3a10c42768a1313e20f9a0a2c1332a66162c375802b09da20245098aa9028a18fc19b899f067a3b344d489f124c21f349ac85b9093638142cc80d3102e00844ee80bd0e910516276852901a61bac5098e21005654cc0998809155209fc3ce858b086205141f3d3590e16001c061c0c310262932061c0c3125229448c341458b6a001c06983e716bd030e57780c3028914a639b86ea82673c042fa8133096718fc1508973096504ce3758133101217d41bf95330b1600ac1a385290c7a1ba476689f114661024497854d0d620864110875d158617c2294c3470dd604cc50989050a5104ce2fa858b026618f476687a30542239a3d1c1330c7a1ba435a8ecd09da001c26987a2826717d42768ae9122204cc7664b258b5e1472574c2a508bd28feab380d3190a0caa4efca3f0959244606382fa89a7134c4ef45f5922254cc01586eb069218fc4d4834304ca17d4404887714261024294c82f0a51126e613893909362d8a2fac3490c7e3b342c585f509da037c4e3c857069d17d615188e685c74484894911b220e17d4790406980d248d44e382e2955318f49dc8ae8951b2e645a68a071739166613a836b044e1662509c8090b56284a269ca8d205e134c52a4a8d94a613545d547f196aa2aa490a8bac828b2a347fa81451f751f6644189b705f909eea33827b0fe21f62143cd7126da0a1a1b9c37308bd029e0538021102e269c2698b250b3613b47ad4b2d91120caa592c8170176269a034c24500d2067a590cedd1ed214ac7b0492f803a014c4974ac3889a15624f8c809135221da243c48713e1158e7ec92070a5647da0e8c1d10ac52a168f291eb0a46478a267c80926c10c76561831d207a189481c44b7899a12dc2678a84960f010459f4adb960e414255fd4eb04b91f56732853fa1b610dc86f432990124d720a5c4af0332050c0a88ada827314fc09c851c81d3052c074842885f3239c19482f8897b12f475d86031df91dde1c5815c890f073c0e88eda882b1f5420a8777090e37da3eac291127504e63ea8546810b04e404248139402025c4098e3285f3220c17c46638cc60a741498e348cc7198c55f446582ae119258fc51500592c6e20785b096333f646579206962f409c5d4914295a700f40238e08933b0e0c91940c39f76122c06191d0925328047dd848b01e23aa241ec83d133a134456944c7832a064c11644bd9d76239c6ac82f881bf131c06f84bc83ef088c10e81f6823b0bec47382f90fe21fb4441811d12512c4644182fc95b703849ee4a8d95b640f2541d0291752451248bd2a9122d) (q (ReplayFast.packedGroup 6 0x16441eb41b981d20cf4156826d034b0dfc2b84129848604a20bcc17906162dc2094c12901d200ac0dc823f034906e6074804b03721bac14d8daa837307e407489f502520cf4015804b01de129c0d28455047e0c9c06a8b2901460d84721845d277e06e43ec4361a39a0ab4136837f097a10e42d841f981d204a40158247034b012c253810719fe0de2094c0e90252296c07d82db02eb0f943754129848604a407480fb01fa13a419e833106fe00ac02580ef055a27d416d8a150066160c3f9832509ce390c9df81a50fb104a6074833106c227d409486eb05364d3c0ba412981d20cf41988361048627d427280fb01fa13a4015804b01de03ac1568a151d760b6c0198583239a0c9428f91b9025207e41eb8b6b16da19e43434361867603a215dc639080903a60748243854a296a090c48d230d03a602b94ef00ae040c12180e900ae0d84a1582bb1652162c196838d06fe0ab4596826d0fb62ba428881208577090c02b80e9065a0dfc3e8946916524e2c3e587e50576117422f8507009e035405183b929ce0cac3078759085d0aee12180e9065a0dfc1b0805728560e340778007055a09b42b285b117562ec45538b5302f20aea1d6c00701de2b5c56c8acd15260b2c56a430b96f213445bb424386c2015c1bf838d01d20cb413f82ad04da0c2ca7792ff0b8e03bc0038243097216444be430b8a3e090ea7781030dd6001c0638dab009e2dac288873a82f305e426584cd175505e65c284d7170d048600385b081d30d84156827700ae53bc081802b068e2ca42eb804f061609b497f838d06fe001c57485b0815714dc204405786c215141db829b02420e341bf80ab01d215441568e110b1609b41a3802b096a03bc0728277277e15cc596832b00ae0eb407e818f114605e43ee85472782090a2b9c029064235ea2a8c0ab09cd090e56082428a8b0bdc07443b78dd603a2090c0e90dd61f0c0908e3b06c20ab4136901714fe08bc96580ab096a03bc1c683cf05364efc9a182c726f600a42a388250487001c2a2412181d2090c37540ab86c20ab413b84e51d7603a42a8858b01ca54cc45d82472ab608bc375880901de0d1c14d812115e24efc9c580ab1146277c1db818f0aa627422a8c0e90dd61f0c2bc4243879e0a6c0baccfd277d05b61d8881b167903a61b082ad04da15d407d80fd06fe0e342b9806b0cca05d40748347024205b49c680fd01f612d40778007018e4efc055818f0aa200b42a185f482db013c226861d080903a6035866502ea03f407d826d04a612d4074938d0a1603bc00380c716d6090c2fa89ed02da1c147df42438de2150c121854682eb139421540e9809e1134aaf85d701d205d40c7461d84a6181c1958277111200ca2ebd55f0b0600cc6d580a313c115162a285d68ae70d84156826d06fe0e342b8827f0ae516c60778b4716f62ddc54f82cb16f1164654e8b6d1546281c5a2457586c20ab4136827f06fe0e34aad82470aea15c607780070ae22daa2bac26d096a15cc22685748487090c0d9457581de001c0638a2b0b7115ce21880eb000e15545b5457196da2d1454e819b16b915560fc8e5522721c142c8805f237d12ae5b08ae7077e2f5221fc59b028910a62a38a690dde2c6a206c55516dd0d861508a5a85bf1f249b483608487153c330871d0eb9052e2968fce81df391407780c90196090c0a6840c81130c2404441438f0a2bf2094c0eb12a22a5c16f902a81df00ac094810301de012c0a188e281df04a412180ee8253052c094819d0096031c6d5419985461f4a0b7c79110121f2a0a5cbcb025310a412181290296064c029837901fd052e09484290716090c0cc931f005605bc12193dd0dfa013c2b94129825210a49e880fb11ea182c0a54429887e37e421444458cba10b2214ce4501f610fc1c58243095651a42228243296e10a4101800721722c32255c24304a20cf40268a190146281221fc38b087e0e3c5408381029651a47138a5a888b064c4fa822c8297090c0a54291967a0a441d8443f8716116c1c0923314b510360158a188763224432642df9d1230ac8ba427d8f020ec416f41a190e606820b5c6d31ed9053e2ba86c309562e12055c0ab02420eb44424129848604a40a787490196032450c8a9102d619fca5b861d0b6104a60aa8655025109a660b8269235a18ac8d542698c4618948d7416d8d4a467a094c129151d054e28894cb0a6904a6015874904860e2c094804d01ae0cf450c8603004609f452d41298cfe0e2c094874928d249ac52d41298e92090c0948171296e054c1bc412982aa0e2c0b6867f0a3e0e3c6fc812914b648cc1018a97000e10320b6c15502d906460c88e69087e39720c8c445088243720b6c16d033905f624f885a82db05540b68227172905b60aa87490cfe090ca5b838b03324c7c0b5816d071e4bec2a1819102fa09a4083857114c2296a2b8c5e5101909a61e782690a862c942a343c18ae22acc57c83c115bd15c653a8b7c815b15c4056474982aa2f22164c2c9109519ee31892a2881b152c33d8a8282530d1c094854682fb05f44f087c50b5e103233fc749009e19fc3208c4701ad19fe33f80150e92090c33f819f094e4ecc1594749848619fc42242af96060aba33fc1550cfd178e31985e2828b2e940a28b848deb129424791d68d0f430c905837d21e519fe33f838b0486) (ReplayFast.packedGroup 6 0x2582254c6930ae90be607784a8846f202417c40cd819a08da2c2c057284115e61ef85a288cb053423243ff8c460ffa143c27f050d142e11f850a85b703ec16d425584aa2b2a10fc37b043d15d61c8877a85f31e3c40f428b846208cc51c40578ae61adcaa08ecd0c7a144431f80570dd603bc2108103094e0bdc0538cfd08aa1e4417c828b100e2d0438f4573806a3b32145c28b164515c61a2909d29cd15b628f802d0ab753d42b586150152146c6d78122899718ec26545538886189c2a94555a86a00bc37540c5894603122a9cd8d0016194a21fc48901890cde22984c4865315fc00a408f8652128c047430f8d6a15ac6f388eb0052146c41286070f825392103c637040e1a545799534828b2b3c0a2843f17050c2e06981dd03ce051c19b833f0056012c4e6830f0baa0c2a2a8c77d15390c3e50a830f12321c8a2a7c1f10fa1031601e80c48a3b4ef434044af839e14bc21cc047027a4c5c1fb401199da38ec257801087f7091c21c935c85c34e5ca6141fb809e2d0a0e0c7a118a2015e31e803508bd00be02b87a1005e0cfc19d80a6805f015c0fd83d3165214742c583fb2abe00349bd87a105c200bc2a0854f0aa6070217bc00f056507ee02b89910f4207ea02bc7a10aa20bdc2aa833d00ae4ed22aac2f72a66154428e87a10aaa003c52d80ef2b8e1b1c599455599b6245217bc7a105ee117a2a8c7a105c6029a2a2c6310e7114763d0851d03f707ec053451d94b61eec3e08585001e14745a087552bae18f44788a048a3b27ec07783630725141e01a8c50859b0b3489389a51e4113a65a7834489cb0c6c36a44d186920d04025810103e203bc4bb40c3a512030c46144cd8a66270a0d7c4a3035d132e15189d2898b0a9414944ab8c6600ec14a92a483f318a414b843d00be07e220ac8352599023e1f9808f11810f9634182fe87a3114c3c943158ad62402062c4430e0a188c00383150bf21b72047c08f10fe20cc9589337018a0f0c3ef43c1a346110c90543b3a6020e5c44088b307910ca602380431dc50c8639a9204863700ac40386890d1e284217cc07f07250ade24a87b485370adc58f42938c72274a140cea30cc63ee42468fb084473e4c2448f8e8293173c2e68c7482871f24065878d0f1627aa071c119031d032e99487c8806b00d40b680ca81af174c1a08321075e26ba065c6370c7e029a01ac6370c7e029c375800f14b6032c01a80d70636038ca34907281af032c14d87f70652139a065c0cb0c7a18fc31b860508b6003c06b8a5b24660d8c4fd40d794b603bc4c28d31001e0e4c218829b27222cd41f28ea1047a001c5858293082a2d7a065c63f0c6e1ef43e180cb071a42e40038b0a819703bc0078143072500d637580cb006a035a065c14901ae18fc31b860b0dd6032c06480a7044627d42d689851a62003c1d4818e8447035c375814907a233f4502414981ae18fc31b86030292078c0c780a7001e571c52d414981ae1bac01ac1491afe182c01a414981ae08fc6ba40d78c7a035c11d814881af1bac31b877b277a13c41e98068814f0acc00a407b802a0994171863f067a0cbc0b682a114e2035c98a801904760c6c75d807b171a0bf411181f70766029c6af83c105424c5475d8d5f000e03d452540a78542282a03dc2e305f20bf43fb81f7000e2b3c9b580a700f61e24404828085f318fc4b942658c7e09944b9898e84cb0be41328f0085f318fc76682f885c718fc01593b5009a1bac2558cfd0d6e028c3c883cf05c6237c06842e384ee09e4171861e8957013431f83e52ace25cc58844398ada1b32217c751288110ae38b810f137108e65138014831708e42ef818a87d30ef43b043d78c662afa18ec31d28d90ee6884901b0e9a3072157d4cb055d0ede315889511260424958860112ce1b641d6c66b0e650c7618e922f23410d8606382fc863b128424f8f66859f1964228842a848716a428189ef0bda1fac72041fd8e5a1dac75941f980761fea0dcc16d037107466258a73099231120dcc511187d06961c58f0082db13b4275806384761bac40495330b16018c96585ed043a22ea031c23b0dd6202453f86b70d662ed4034838d0706018a0a4c71909e1050e0638a0320f904a60278daa81d31a1c904400f871a003a070c1f319b6363a036c0530575003e1218129020603a40158129001e00d60a3815700d9003e003800f01d20cc409480ef006a0c94375829b1c762bd44d84035801e12d4074802b025205240ad80e1006a1bac14d879d2a66162c0a4802b02b6038428f833d06620dfc077840111764efc71d826d15ea16e49a181a508622b441f491a30c2e436a01ac24701fd003e074833b025238ec257800f002308fc0fe814702ae050a007c0e9067a0ab413681290676001c71d84b506620dfc096827f06ea03bc0dc843109ca16e40fc85f5018e0eb42d087f1059e1f4457a85bf06c20c7400789f313b1003e33b80ef084a03ac383856b006a0b240b68b3d12ae0ec412d84ab13ae268c007801100be016c395886503a236c21b0c43101d611342aa89a307ad0b3e2c884c483f312bc19e82ad067607e43e8959b0a7a14e42ad851c83f30cf4721815b029203bc19d800706fe0ab413684b509ca16e4257802b101a07e41b08539272214743739015059d0d864c48faf0617031c58841f989ca12d407780eb089a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f7c315800702621eac00180d5000a0fac0a584a3008625ec06881ad0dbe25544a988c512820fcc39984310ebe0894153863b0d3632841114225867a3f7c002814b094604c43d58007035a1b7c4aa88c501aa03441f589ed1dae386a0d6c33d0d82104c19e8fdf000a04c43d580d502960344021897b09460fac001862b054e18ec0d683f311862504399875f044a1a5c111c6570cb2147c7ef93831fb215ac14d41ad88621a6432c835081a318ac39c939b130d00160d6833d000a3b547ef8131065e3b4406882231d9d06b619e8e1b067a06b47db833d1fbe04c40688f8904473ebc00141ad81aa000c002833d1fbe04c4003832f00e23e3c0d68f9501e6040c52641ad8f5618ac0b287931f22114c1ee8f9b0c964d347d78f7e81ab0cf47ef832f01a9000e19e8fdf065e000c06ac7171f31000e19e86c1000a035433e8fdf02621eac003862b00061ce44b7896b118a4ac437086a71db2261c7d84003867a0ce47ef86c102621eac00280d50cfa000c2be852d03fe1f445368b0080070cf47e0833d0d82001406a867d1fbe04c43d580070c561a9c3708955106a000c76a809100ca384a001c33d1fbe18ac09887ab0d82001406a867d000e1a9c370895312821ccc3af894d24ae11b495883df065e0dd40a58043255610c40d68f9900063c6a0d6c32f067a0a9c31d869b26ea1914498824b049e3df20a5c33d000a3b7206ac005067a3f7c09887ab000e105c38b80d50d4e3f7c315814b1a56147c39c82d112d64ac437084911db61c141e88f64829718ac76e8c8912aa20d4a798e1a81ab0cf47e040d193ce0df2032c03711f1001619e8fdf02621eac003832f00ca0344002864117f2485c0da851f02960cac7c98f970d4e1c541684005857a0194026833d1fbe04c43d580070c560cbc00280130446093c38b81ad014622940da80d5001e18140e18d41072a0c241e48b1d13ca2ecc45886c50cdd06b638b87ab0c5606b47d88f81214e0e5c1408613129a259c1d68f0e835b12247c186a9050225343828f0e800b03442be8065067a3f7c09887ab000e18ac1978005076a06b43ef840912aa3e3c4628ed71c1906b667c8f7f1f06000c7c04005809a0cbc0da81131716181457a8d4080070f6c38b824f0f5618ac3539305076e49344a689530c8e192492b89410e721ccc29387650ce619ac33883ff0006001492d84731bc60f641cc8913035910263d5862b0d521f7c4a68281a4a6042414043b59f363f147c6839710f50e9e220896c857b0a9c97542818e2e0af2068c33900ca0cf47ef8131000e0cbc06886411a56147c0da828086571eac38b837d05a21a9c7c142819f320df47c441b5914a003c974414b8e0a1c240a5837d1f2a4ecc7cd414b9f0a4ecc7c640d18d821f447ef87ab05022e2a032c33d1fbe04c43d586c106720cbc1958d2b030a105c0da80650fa2102437b872102961c24068414b82963eca068cc8717de0e5c1d34065876a02940268065001e0342032c06529e9107e02693aa876b0cbc19c8185014a15bc1da81b5082e0cac695833d1fbe04c43d58007083e1aa41be8397085a3f2c7da84950e122f9a216cfdf0c5623a43c1870929c2225220fcd2b1fbe3e047c28f87092a149c5c041b5867a3f7c20b8717065e0ce40c2832b02621eac31581b5083e0df439c896711f6156c7c3957d0ac24b9a20fc33d067204c4195832f030a105c0da8d2b0ad906d66958fdf0f561b043e884090dee1c8420f8fb91f020e5c5f485930b42161c5f68ae1036a2faa20fc52d1fb110263d5837d18e60e9e7c5849f1f010cae28f8131000e0cf47ef8339065e06141d3841706fa0cac7c68709054e1ae42048f84882f0cf41978f9888134af49d989e8874f0cbc19e8fdf0262001c3828f990657147c3d5871705a21a8496b42d18c561b6c39c4249986a003c98a41858d7e286c6a0418190c2191434c4131867a0ce47d4411b8e724e6c4c1410b9cf20b5c72540e38416249496e895c81370b4482a409984020d2204ac47d0a6e102400d801d1481004e8ea84911eca4754244919f23aa120c00991e6808b028c96a40138b52013c08d920b00263f6c29e87b303e210c422680e31d7e46fc0ae805f02fe03bca598195225d004e08d85a9000e482c12491d507be01144b0886510da21ac92a88471056250420b91f90a6e4fcc9438431089a3afc8df805f00260254407809b08ce430cad1841b211215249a58daf05e2048a04acebf237e011412c813121725492009c11b0c5e46fc02f94b1225e47e492a80451ba2374c12491d507be004c407810b021e4d2c28d90f30a923794195841f143e0e9c2fd899922d5004e02f8013012a119c04c8ba7083610740c281810e8a4c3441d4417823647542ba852b08d21c54088804504920f7c4b084ef10ca191447d880f09fe01642a48417237e113421645a9a3aa1234901411ba3aa123408d92028b47043c38b8c8c82374754244811b233d16462dd85b3105d118e08787170c11046e8ea848323ce3afc08d853d1a56417208dd1d51fb6046c320905c823712447b2905d24ee11348df804f015649dc21884090a3e47e402f803907be0444905811b24aa23ec280846908c6203c2fe841c8237044401c883f12ce04ec64e818722d60ce489740e38236038cab145758c561c542958501120623ec43789671536) (ReplayFast.packedGroup 6 0x535439c8161073a0e6c3d2811b05b2075a08dc74710aa214445089370c9e0d5a085c1130672018472486a9021a1e4c73c8e8b0006011c038871712f63a14002832b065e125425184891cfe37d473e804d02163a049d58e8b1cf214cc1ed8717049e070c0f681e30296248441f88fb10c25324322854908220b7473d410b809a018419c810d0f2639e40898e8b0006011c038871712f63a1419e8251034e4eaa030c33d0672000c038810d0226018476187930e2e18ac3d5810b008e14cc47f837d007e15140e18df112de01344628ead27563932085c717021e392c085837d072e118c2988b2f2a0e3a3c74b856b25ce37da030c113021a1e4c0018071021e001419c832f067a046c124862b0f560a0447f80611d2e07fc1cc428183860fc49b542499d3a3b1c376862d095d046e7618113021a1e4c03880030e2e18ac3d5811b12ce1ce42998e948237044c086879300e20014001810911f653541ca8093023637dc59582491d25046e3d587170a66151406888ff12d60efc95893051bf6240418a85610a0237fa089c10d0f2601c4002800306723b2c7448e9b0236395c08988ff12421eb441f92791d8a042447d88c329aa4a241ca80930762240418a85610a023ae208dc0051d96000c08687931d3614cc038871706723a241cb824b29aa381c44c8109009a211c4b389210a8a070c1e2846327563aba089c1c303960fc4703410d800a3b0419c8e83086201c4002800306720cf40868ec30e2e18ac3d582290226046c6fb81cb05da00fc1d985311c963a5c124c31507620fcc747411b8f5618ac6958bf90a3e1f449b581ff06fa00fc5808df11c0612347d78dfa8227000c2188ec300e21c5c3d58229021a0ce408981c3039e0fc408d8d2b17f2147c1be8e528453011c299813082370fc4725810b08c6107c74741139d861eac086843100e2000c19c892b023601840898e4b021605a61cb84088227013412882bd014622941f8811303da039415540618f5618ac038800500060ce41978e970a620df472582bd030a01841da411b9d861eac31580710e2e04343208d2b17f206d428f837d0e72001c729896b2562498c72680a50491043603880031d863adc2958b2b193a0df470089671ca204240da80a329aa1814707403f807e072c215409385de06d2038c32f1cca0cbc0498071054e18ec21887930cce14fa049c0711446024a000c039108e20ac000409381260cbc86d40dd80be1944144827081270cbc19c90d500060cbc87b85330072024c31583f5117a037446092b11186250492a8071054e1eac09885fb021a533408d92eb1e25046e25183b6821b000c19790f701261eac609875f00e218ec153822881bb0cbc0018071054e03740b481cb25d63c5206ec0030072024c0388669065e43dc19c837521aa18ac2998a45021a251c1fa88c710924a1445b87ab182604c439f94990bfe1c4c4848907115625d445c84f305ae0e941e34093865e001487a4071865e001487a832f1cca046c3208055080a0374226809301560cbc0b490f321da190419790f70f5618ac00183e10e2a2cac86f80711e2a192c9a681b5211d046e19790f3065e046c73241a783da02942b594f50ab602a430a842882370cbc86d8443065e43dc0018533007218ac1fa88bf128a05a43d5811b032317ec0e34093865e0ce404990d482d30cbc19c90d4812703741978003000a43dc8798169012601543208405089a3994038c64100aa1014218832f21ee001487a90df00e2192c78a81b5211e001c38281c70d52253c78740938322436c312844321ea024c87841918d6239720b4c32f21e20cbc87b8625067200143e88003067a14c43d681cf18e62c040ff804d0a8e1904202844d036a10c487a8e6521be423c32580070e0a55a44a781c681bb0cbc879832f01ba43c419790f70672001406e90f521aa1eac8748339000a1f443818499190d024e24f809281bb0cbc00290f501ba0cbc874832f21ee18ac001833921aa436c87987ab00aa190469580ab0e06147c8768b27165625ac78a92b1036a423c003955681bb0cbc00280030672037487a90e921ee133446189410a66305c02381690f5643520b4c70902d103761f5819121d60fac22181911cc1024e2998e231186250446092b1000e0a0202dc92b134208c408494d5034e513c38b810f049e011c1ed80dd07461aa4430805b06a2191c42e405b80b6024c40740dd8e820f640b0810f049e011c1ed88ad115e22ac4bc8217127a3ca406e86470dfe1a8c37c4409a16253521ffc10929a90fce17686a701224c3ca0688f687bf0a8491943c985424c5215bc0f714a905a60b482b6844b14cc11241cd839a073c0e58f6c839b3cdc0e69172876f0bb414043998a620e643d4842b21a63c441768ace876b23fc215871700721ce474d8e8f1d3225ac35392b111d903a6074916a873300fc1cc43ada3d642f487491e906fa45721ccc039008e37da047c62d011d0d4663e897f1e510cae3158631228d0c262b185310a4a47f214dc80315c614bc90342818f5618ac2c4424b839600fc0878717072e1b2c09e42258c62043c38b95868447436c8d1918708c642aa0d6d1a105ae42aa0a5ce8b1cf224ac72d41318cf6275206ac62501a9000e19e8003000a3f7206ac7ad0a5a046a002c4b3000a01ee02b8a04800b0ce403d4003867a)) (q (ReplayFast.packedGroup 6 0x43c2998a450872092c2218abb1f5e4322060c7170072043c7b78f430a66110c06a8a4507ea023c0e488bd0f4e26341ff408d800a0204134807100b21c5c0008003067a1eac01f835504523cf201fc7ab03960bb401f83b3011a23fc14d802d230e0c54855408f888608a2046c49107e50206001807100b202043158d2b0a3e018401c80010f5610ac38b873912ce0424a6a83bf12d64ac44b48945007e190402a840508623d9438281c70bf23c3a040c64100aa101421880590002000c0308039000a02045fc808d1ece47ec0e58fc910862104419877f000e03c414e80c100163eaa046c00524110206695851f00b200040018061007201c40028339039a48143d6842b0c4a482202dca1b2685016600180610072016402d91a300aa19042028431011a0a84153908d2416020431187051ed203c4146408d80b24c548d1408180b2468c32081b5218e34ac28f8055080a10c402d8061000601c4087824f000a0ce4197920b0102470c22683ad01ee0dbc1e4908c8103192c02f83dd007216042b481c71ed203ac4a18949101e211c045843480b700149064059800a48341f5806100b210c41e08815054e18ec333405986ea0cf419c800300e201840008059054e18b4087805b148a072c9758f6880b7016c1ba833d0672000c0388061000201641f58039021e093c14d802d026a023445e88c7010220dc86382bd062a3da48ec82ed16e9023631683eb12da4c4418184a323d602348ec405b867a000c0388061000218b41f58039021e4d9c14d802d00b6476418a90c7010220fc45e81372622072c8f5808d8ada04ba040c6a9072e0b5c92982b880b7000c038810f0c5a4d9c1ba833d06720184000805900720c0c4638849026e072c15e812e80b30fac02c8f1b0536016c21f91d880b70fac016851f062a431c39082d7072e016c2b6808f1ed1016e1f5845f23d612545f140598c5a00e40878a4507ea070c0e588bd117e482c7b48109128a0fc4863839703220c62000c33922de016c19c8059000601c40308001000a0cac8a187170072043c29984a3130e03441798439117a230c3d281091282513ca6a94c302160f6c22180731e521dd4626405b800a0ce48b64059800a0ce48b68a230c820154202800100c20ce402c844d22d616048a8405986724574511800100c2001419c849d01e64c54007869f14f9000619c800522da0ce40018071022600041e8806100b2023409a8081057a33847958f2d086e016a040c63b054e1964228869880b3044c00083d1054e02340e1862b00e2000c0308039021e0ce419e80d90236016432c845102190166084944f06960f4431d8039021e093c067808100b1046e087875f28660b8409d40818072020441494332a15036641f94330275033e7958b051e5901660268058810303ac9b6869d05ca10c40404059819e53fc04580a51c4e15e4172880e8003000419c915c8003018407b8339000601c4030808d02260364000813500b2288c08d40598882016a000c339000601c4087806102260a9c31d862b00720cf400080590cb250cc09d884712de530c3af83730219016600084331342450a000c63b0072043c02a84051a56113c218851f0276000442088990efe513c040834b00b2389c17241138262044c695851f011a070c0028339065e3ccc1f880e9067201848ae90a101ee0f241b790768263044c04681c306723ccc1f890a10c820154202844d086218ac0388717000601840028339065e04c44cd8969128a45ac8a885292a9904c635482b50c820154202844d1a56147c21881c501d218ac38b824f030a528a089c339067a50cc038800300c20ce408d854b021735b402dc62b0e2e00e409884cd14ca1e943cf88bd00b622fa046c339011a1aa4089810b0f26450a085c08d0d52044c31580710006018401c83390296042c215414b811a1aa40d3814b08ba18ac3d4845f00e21c5c00180610072043c12783391a56147c93f813d069620fc1ef84bf10c20f848b48bf922cd052e511814a838b0f741f0829f22a602548a741a7811a1aa40898339034e0a9c1e892eb1e55069e046800300c200e4038810f0672052c02a8641080a34ac226851f027a20fc0d383dd22a1069e354862b0e2e093c4308185a2a2192c8b5414b811a1aa4089811b8672450a089c62b00e21c5c0018061049e0ce41ed8533124224ac41f88470862110c430896f0c8a530c3af916b021b0a9ca0e408d8c5601c438b800300c200e4087833906ea0434299927f08720f64244808d1a8e3ebc6b1410d8006018401c8071021e043409e883f021253541ca83392142024c799410d8672042e28f8d2b2285023631587170072043c12783db0a6623fc490892b24fe10e43d2879f107e49e442384430d920424300896f29aa1d1ca61950f0eda193c4ba889d115231aa030c00300e2043c0028339065e0dd40868793022601847458cc1197e0cac73c853302160ad40468df5030a0fc473e81c3091210e2046c533008e0f6c38b810f094603444c382f308721e943cf88bd118608c40e281091282513ca6a94c302c24fec3a088ad115e22ac4508217127a0d5c04686a304dd042e08687930672018473c81131d16000c02380710e2e25ec29983db000a0cac65f8cc1021e093c1ba8e490d52042c94482f3087222f4461823124a604244308941289e) (q (ReplayFast.packedGroup 6 0x45e2e685cf0b9631dc2818c7a808701bc6ee851f022e010c7f488f31a1a3622021c51f011201bc6ee81a9008602062e88d8503621ecc04a8d331a26368c04081668087147c2998d13023e06b4251804307d618ac2e881b50bca07149258da30ad623ac41241c58a3e17443ce87ab1ada07cc19f85c51a66236c95080811b4506d628f862b0ba217342e58c7b11b6368c23888dd106e492ca78879d2a4d06b617582ed1a660cfc6b641a9835236140218dbd09463f520d4c51f062236f20d3c5d10b9e0a120d2d4cf1b21045e6ee806f0a5a147c16a8d0d1b0902de29d840680df005c0378dd68113005c6eb406f80de11342298088813b12942d240899b2602246e9406f80de3612048cd291a6e025469740898b02332a037c06f0862377431882150112005c6ee85d10b9a3fa46eb8da30ad6128c63240899bba18c410a8043002e17442e689d51186375c6d1891d094616946e6856b18c901be2188ddd008613846de4017811233ac00481a51bba005c6c2863100de10c410a8da2802f002431e806f022e114c22684311b2617442e780170832106c02f8cd0802f18f446588d9002e3b346a7406f80de3614044809119d6122c49f4091834e368a037cddd011201bc0d38091025a2ed47438793003a027469c95410dd624d42c586b30afe410c2f5409d813a001c4b0409d90d625044329257279a147c31e8a7f0dd63b343ce85f70ebe24d46d480171aa50246048837719b1024631e85d10b9a1e4c1008d1b1a1233ccaa089b5012218cc76686a104fe33e423a82d3160e2372037c3771a2602240d393cd0a3e1e4c31e85cd0b96027405b81ad00de34a40d48d36835b17342e58cc5199e06a624783ee80df13ec6d1886524ae01bc2478dcc816f339466e8cb509f6219492b80171d9a337a04ec089034e1e4c7438e6f19d618f46ee85cd016e36f428081a91206027469441a98b9a140448188fd109221bc46c8fc909f6005c69188c91a41069e00481a58d6a00d437440b7816e331a0d1c86f123d05d64058a1c8113068c0448174805f50d4017892c83471baca94800701a617342e5851c8113001c2e58b690e3202220c8c489127d05f6244846c824305f409091a0830b0c848ce400b834606043728431030a113c49f8191001639dc738849d1be5064680c8ee7093a407a005c00b0b324462005c03b0c5e11ac12f800b00be21b488984151e3906162188c3707710606218845302d30e7c1dc414b80be06ba09ec95110d104ee0518360826f05340ce80ef034904c62859452824b08fc2868a09024a021a08dc989127d044e1cf893e8223003c34e410d800e2d8a05cc9dd0172205a085cb6d153a2dac4108b4482132b3c1198a4881f30c242b18fdf0a463f4a07bc4fb00763442079c1dd0a1a079c42c40d9a3ca474c902876320b501f6297807c8143028406c40e99c3a06a494580d9881a2b3a06ac9b7277d03461188742819f136c2608a76818314240ce408d82aa06c2044c05701a5021e1a3800106850206adb886480fb14b47ef4071886e186a030c04f01f1016661389cb156d00fe145875315290016043882700c9000e1f0811121b100060408a23000200fc0464001807e020431d82a700b200040018061007201c400283eb00fa14cc3188e9e80fb10c434c86591a9900fe040863b054e01c402c87170002093c001862b0f5601f401f896712de2314060808907b608a494484310d8a0602060c081054e4bac001807100b218ac00087ab00c200e4695851f085602041e8807d06720cf438489c8807f01c400080590c561eac38b87390a3e34ac02c80030a6600fc038408f87b2546203ec00300e2018402c862b00021eac38b8039011e022429982290a8a168c03c807d12e2024e447830c811f288c0404089800601c402c803f8002020419e82bd0c5600fc79e4081819e000c030805900e21c5c00080c10f560344047803901aa02040028339065e0cf48ce80d90a3e00b407481c303c603cc45280930112488c2af80e50fda0fea079d0ab035a05a2074c3f1083e06b411140d98f5618ac1be842b2156070c1f840d1819e000402c80c10f560204038871700060344299822911fe0df40e183f1071103563d5862b0a62073c21540d1819e000402c80c1010201c400180d129aa225443f87ab000e10240e183f1215a1aa415c40d1819e02040008071072a0e5c04990ac819f000402c80c10f5618ac040804d00e21c5c00180610072001419c832f0c82101469581b50a3e10ac39c8967021253541df80e90f5618ac695851f0e7225a44a284310e0a071c2fc82d0818302040008071000a030432081b5019e0e5c86240cf818234ac28f80810c8206d403880590e2e000400180610072043c00294d5113204244238967027a070c90486250e720f1486284631c2e475a060c081009a01640388005000609a404680c10116033ca6a8899108e32da067c08100e2016438b800100c200140018395072e024c8648443011e0f0c49540c180b2000c299800100c200e4038810f049e001406080cf00ba0344084944f29aa0d2c1cb80d5072a024a06ad0b507be41b2068c533007220fc45e813b00e61332067c3db021e093c4078819107e259c449822481830f6c02f84370fe9023600291a081030014046800300e201840008059010209a48d080c10396) (ReplayFast.packedGroup 6 0x97c88485f3089e114c88a912300be107425d893e832f10c4003827f0e12448c2298451221239cc88a862d007a01c402f901b01060a8c4118f5320e1063602b93be830b114434e417d801e0aa20b3c24702ce0434207898082cf147c289802c82af06cc013414ba7661dea023c047127d05263f5874f0889050e1ed83dd22fd050627380ad0bce08aa092c03b148504860389114822f39cc88a84370402442207ad22d01ea3bcc719903520be4104078814a81eb025c74a91a1140245fc317819681c30d7c1b382a8811f00ac4db40098012023a06bc0092941022600489368103114c1594027900e050a008c08101120f4c77289cf0022099c171922701e90046013808901020f4c4e7898528823b94008802b06920d044e6814702ae4e2c17f82fd122a09e413b80d70c0e01a46a44081a77a004427680c7010202241e98027005603841a4811703e2053440387c1288e001c49f89dd0599045e1a48341139a055c57e868505fe0bf4033827501ad0386040801101120f4c2dd8d2b01c2099c07e8cc301eb3b3417e40e1809a559c17188a51106081417e40818b66258a013c3d3004e038404081ff03ee24fc07a83611aaa2f4a07ad3bd002213b2070c027010207fc2dd8125002201a410393cd0371009e04083d3010e02241bf801101c2013c07a8117004d038600880e1024216ec385412181c20204008895a81c302041e9808701120dfc008851f01ea01f404083d301c2021a07ac04f28424a1c51f40e18b2200b2040c121011200ac04080f51a7a00ac04481210102038407ac31b0d1e1a243b881f30eb5020607a812107a608143e88081028e055c49f8b111aaa0f8a07ac12107a61f440ef81e9011200ac19e94fb055a285407a8193028103d609083d30fa253ec044833d055a09b400893bd0102001c26993b90c4209fc3ce81c3045e167c27680f52bba097443588b307950486044838d029204840008011047602240db82ac82930484008823b01120a940dc4125871a0222090c1592729045e2c2858b147d0226780801180220f4c03d87d0802353bc00881f5019200ac07d8a6903c604940338a5a8023045c04481f3002102260449452822f0f4c67640fd985a24fa044c3d3244d02060f7854e80fb200c14d807d1fb101d6040807506fe3c0203ac089026a08c40408375000e0dfc1c180b30b2e1774493884d031a01d45b68b0b053a07f45b7407581120dd404080b301b6082c1188597026a147c0bf85dd124a4b740ea83bd14b60d6c502805703861f44043832500e902ce0038b6880eb15f4040837f01120e0c5028001026a08c41ba80db0bba082c49292dd03a602cc71d807f058e01d454490b8811302040038091011102760038a9c81130e0451b4081810202247808091800e03bc54e4089800e0dd45b480071c7e036a040c0890102001c1ba80db02c2003c5234081826a08c4063800714a62d441c68081175902261c58007001e28da040c40104da087a03ac00706fe2c2a037cf5d0e0a3d7a023c1210309010e5be8a5900f22aaa020c44d24ed005e05a8d068013010467580470012013c9d980170a3e010a00bc009008e4ecc02780170087100c695844d0ba2374c6658d330086364a00bc047002e377403a85370102375c6e6806f1b46332c004804702ca364c32580171bae1744ad5843d24aa250c0e34075808e00249d98ccb1ba6011c0048ddd0b9a173c6de871509fa1ab44818d9310de113427d80751a65020600480472766374a037c48d041d011e0238d850112373424f893e808f361403780091bba332c01e8081008e02442708dbd0ad64b9a048c431086e110c6c980911ba50206665803d002e375c0048ddd022e10c421b84431b26374c32c81491b7a149c0408da313fe03f404e41498cb2285c6b980ef1bf213c42f3819e822f37742708dbd142e03bc080409d815a08aa048c2cf015a139c2f38858808f005c6ee8dd71a26368c0238533010305f49498eac80df01046754043996213ea020c00901120104251893e808301046c28043011201bc6ee87930102024408b8cf31a2e02741fe891e822f377404480430352361403787930082020404881491b9a010c04480171bba173c2e587a9094a027448f891d10de254c0b389971a4224040d68237022d05266948da71a1202740d18166812314ec68640818a6e0202020cd850352010c044806f1bba01046cf84fd120623f4437891b013a369c3d987931a12059c69440419b0a06a4021808900de37742e785cb02ca024402081a50292069c63b84a51b9a173c2e585af0361069e3c98dbd0ab2155c0df82210fd615dc3d98d12829305940d38148834b173c99083111b8a069466341a7a8e21f941214149802e08dc04485d10b9e318c64986d7171d01062e685cf0082052465286d3174101060b285d10b9a06d402090af158901066de87930e2a13f4481886f0ab2155c10d87e50eae17b43d981bf19e634140208261192e069c680827f2b8e33d20dfc4fd120621bc0b38d3281231e4c46888cd10de493c48e84fd013a02446e081670f66343a0dad47b0f2617342e58c5b179e137c65590af159206fc6c981b511a22334437924f192e13f469741b586f6082410987d70b9e069c4ca9483299e515a0d8cca90d9e329a0d6cc730a0631e208bc11718e106a60448491127d)))) (q (q (ReplayFast.packedGroup 6 0x44c4884805f00663c8c3a681ae806700dc22991090a0e44c43168e7308a2445402f8143086203ac49f849f091244b488e80ad25ae3ebc973818f0d4242542b58033049a44ac838828901ba1944467953f248e13dc43140379ce610c4075912f002a09fc589803d0a0e00dc89880fb05660ac449f8045221204cc9c88489026244741f88c5305f9011638287290082445432f8093129500f600a82b308be4ae4791803d0aaa44c201ed123000e00f4a1584b8807b44cc89791230e1a001c5d992b91e461ca422e801505621994210845f00aa2c4c3d487ab225a43fc199804503ea0eec1ea40379e4644bc7398507226200dc0629108806f44bc739803701d6141c22691310ad24452019c033007a019c3718065009e262c274404f822e013c01982270dc63ba40bd82fd144e019432d85710acd02860508348820f52a43a7874b02cd013e08b827f0dc60194113821b0cb6013c08380ff000e20749d980eb0a0e11443cc404f8dc601940b4811908a6113c218804e8233045c0b4843104fe1b8c03280330cb6057c003834902324b2c0a041698dc6196c40e415f800e0d24218951f028301f43ca411984fe002c40e41178dc60052032c2a30029013e739901b222a448c02f860c80671b8c00a803d0dc619a413f82a3000e00cc0278453094e019400586e50d82018c52a8a3714a61864527404f809e01960338227043617541b0404f80661a4c00382a304fe04b401e86e3044e086c0af80ff0016018c02784ed0dc9013e031843114aa28dc52b8a53100222d40c59109092606aa019c6e3226601b400382a304fe04640338253009e00cc02586e30cb639cc80d9109022e01946b98e050961045e739901b22122a6488a863300e1013e03382270436013c2ea80b1844e0d82027c06d054609fc01e86e3044e086c07f804f1e4602c4736849709d639c2058c6e304fe0a8c036803d009e001c88480658dc63c8c32d84a10916125c0328437224644b488e8141222901963718f230946122c25091310f2a44b488e851f061e3812027cf230116001c80d92a90c6602c412d81c310da0c9441a88c50a3e01941fb8e6c807b069c371865b19e20a8c0b880ef00ce089c06382fd05ea00f4a658255009e05a43948116807b001c13f800b0ae61b9401e8a54834f1b8c0ce411d80922b4a02ec05d2372086c211802b102216d440480630e5e0cfc5c89369023a390a02ed1b90436108c01585b51012018c02e8904833306649d9900308a613aa0ccc45309cd05f61c6807a81ab114c31c8405003e162c2b980d509d5058e0e0806309d90516007807a81b31abc32e845a80c721c403180d90ef621c43758809014617b42f480ab8ae602aa06cc6370d1a3b3406c868d26ae028c082c69300f503662f680ab843a0d82051c3a10dd5021631b8c90809f055414c402f8c72485c082802f262a0664b07402f810a00bc02781052766129c1bc82472c1e028ca3489b31c2e18e406c93b90a7605dc18091ff028a02aa06cc085020a51a40b1801501b2389c1c1842682c70214082960f014626cc31c800f06920d149df8ac701a904169d994ef010903660be807a805f00bc37540ab8b860362042c07b29c604146e494e3034e058c349806902c64ecc8f580871b92147c345827f089e10c4027863922ba46dc8f48eb11f9a017c3d58039010a297c82882e90b92478c055910d0e4a539c27c86bb26ca327a042ceb11f9a00e413f80010a1e034c0e18084834f18e490b93b301be5124069416380f630c406981f50c720f340f581ef12220a8c1528345242e013c2a08bdf06ca539a095c7a922bd04460038709056d02860de83d480ff127449f407b800e01ec00a800121722c2a03dcf01002a281452d802b018e04ac03f877306521dc435e807b1a8209f43b3818f14420a4c4ce853480f73c0400a807f0ee2031c194875f14b6000450282f100f603ac01580070206556ca2984b5066e091c56780750222058c0508767075e288475d87d5201e245c40a40a19e02296c50282f128a601ec0509343059224fa0b1cf01018e0ca4081955b048e00ac4ed84e68223031c75a83ab015e0f540d9811a80ff3c04077801514b6000450282f1018e04441c9905706c601fc40684ad02c61bec5998db7057e514c1ea4163818e3c0452d80ef002a0e4c1b1811120ae01fc40684ad28ce2a242138a050056058c08194ef1b6e350402586e70f361c1c08681858b8214820b1c12d1e0203bc00a8a5b0222415c059807f0ffe0e4c04880c728ce109c000837500f6281400384b5030a08f40b1893f1f5e37941488b1480ff3c04077801514b60e4c544807b084e0004502807f034e24fc7d783bd16660b6c1f1407f8206108403f8d40834f001c0088acf1e02296c077801507260d8c0889057086201ec2138001140a03ac06384b500ea3ebc02381b3162d06961f6893e8347135c3f0419f814206ec487861f058a501a0cbd1ed0f5647ba04cc7930131020e1c888ef01de289c275405d87f22e4201ec1972262067c838827f1ce60aa402e803d104620b491f88c71c1609c488a85f3089e1144884912303460e9a01ec43101063eac01c803d1e463e7c88485550615067e0cb9131086209fc151901b1ce600ec0cf808300be445422784510772068e953847e833f00ec218800710461dfc92a886704e6) (q (ReplayFast.packedGroup 6 0x179442c890c80ab08ec0dc4051859e022200fc63500e1006e0ad807b00a20154156826d014202641a7822f00ce001c00f801b003204b4284850d013a042410f405581420264049837500f6001c025801f00360064334870b069e015c19d837f00aa14240338acf013a05843a092710a2d02860be809281330514049c01d0142014403d82a904da0acc33480b304ea019c0498693069e433c04c409380f601441548275000e007c00d8019000602f40508c3f00a6024c03d805105661a3c38580a1016630fc00387890552196c33480c7003e102c581874f143a13d43fc804d0b2a176c49388d3034a111a050c07b00a20aa40298019003a09d405d80c5187e02840ba8152818b01ec02882b304fe001c025801f003600643498063017a002a05dc07b00a20aa415980190036007c025801d04ea001c05d84eb0d26060405ec50913b902ee03184ea814301ec02882b3055209d4033826d0cd2001c1a78057132a02660a8809c812713c429a409190161a3c1414089890224fa03fc1d1019e31a42618a7c80eb00ac00d8db7141d019600e807b00ca0e341a74065800e015c00e80b300f60e2c1bf8001019a02740338a4916d613743f082cb124e09b44bc82ad0cd23ca200ec07b001e031c03d871b012201ec00e8693001e1dea00eca21003a031c03d806500ea004403f4075803a019403d82470862004406384010e3603bc00389dd1d76556c00781290f61019603d800f08620074008879d00ca0f6403d80c7080209dc072871b031a03bc015827f000e1094049937f00ea1d7c403831b02ae1cf40a48b6b16d220140d18923011237248394089800e403c40a8d4d07ae1c04389808880eb01ec0638074812303bc0038090812701ec063871b01de001c3bd809193ba000a00ec07b001e031c03d801d00eb001c048871b281e000a00ec0ef000e2a7403d80c7003a01d4a53807f871a091c2008277277e0394aad85d50252041a03ac07b001e01ec03a826b00fe1dea03ac0750ef601ec03fc69309cd01d600e823f00ea01ec063840104ee00ac0818db70dce143a03ac0c700f6001c25a81031b6e05e43498316803b01ec063840104ee039438d802b00ea007411f813108c9007603a80ef064e031c03d871b021a03949df840104ee01d4077807f048e08641c68279031a024c00e811f01320acc19f82111a564ca49a1947f0b82046a04cc38d26fe1a4c14c8b3707aa04fc0c2409381de0574029893f0b8e0c7203fc5d501fd01d608680c7031a001c03a807f1672001c0a78acf026a01ec2e38fe312a21a4ca6d8fe080ff01ec06380e529de514c03f800f029501fe11f80e5080209dc01594530b06048c098810d04f2063409e8693270d01d6086807f08620394af38007127e10c40bc80eb159e171c03a895f1a56031c050407f848e10c403f93f32ab501fe03d838d021a202c12380c701ca05d4427802c80cf001c5a24065800e031c03d871b1689015e4008b6a80ab031c1528cc305fd013e5af8a4909aa2daa026c00716dd01163fe86cf0a9900f602489c0807302ec05e8ace806f1f0401c81b7143a18dc76687c7013200dc61f891104ee13ac0a94039800600e43bd8a8a8073021437486b7287d00de01b8ee9031900de07780031516070401b85b5279a00f449a8371000e080c5ae4037807a070449a80030f8e015c01b84e700220f9c01c8853111a4d4201ec0030f8e1ba431b863f13f600dc1a08367156100e6180915c806f03bc54540338416060c69240039ce6011488480372262000c7d781912239000e0638039000644bc01984cb05f500de01c82e3006d00ce01c803700660b8c8984033927e1b0401b8039009a01148848deb091200cc5a1911c807324fc3948003225e00dc1478007008a013c01c803d222a196475d82a90d3100f680d80452212013c8988635051e001c21b807101d600f2027c04f224615cc022910900aa10c421b84bd222901568998037008a4424003901b051e3fd428f852d225a4b2c268404f808a4424003901b051e09cc43688c50c6a00dc25a8441074e3fd4249847f225a1ad4a7a85a6808b000c897802f006d00f601b8489093e447489689ff1f3e32bc8994039a21244c421887950356147c6f58489093e00cc01c911c806f001c01b901b000644bc00a827f15320aa40229131007a18bc0c0819922123aec0904045800644bc49f8f23254e447443a80d5186500de0228003225e00dc89880150546040c1324045800644bc1e89109000644bc01b91311e464a9c960893e807b448c0818110806f3c8c001912f006e0f4403f9122806f1b040894003800600f433480a7006e110c28240378cea001c5bc40038cd200dc022804f223a19a401b803d2262029c0018165221203143c38f22809f00f48988669009e029c001844d087e4422001c03d226219a488a845b0b02000c791404f8cd200dc022d123007a044489840419a56029a01ec669007a2f448918007183e00dc03184d2807b0104884803d008a0b8c7914045800e005413f872901e2154c2458ded0dd1010601e81630f2500f633480a6807344b42ad89ff1829000e360872924ee010490b8037222a147c18588a500be3e7c84a8039049a07ec61a80d3223a022c0e18003225614dc8968ee5226612343d48c10806700dc739843101d611442838453222a) (ReplayFast.packedGroup 6 0x2361de80e8811708d4049407f877a052a037c0bf0289018e14b80f6803b184403d400580f60e2c0028a2100f6018c00382b3033a05340a3808d159e0d540a2893e800b01ec06383e504ee09e434182fd00de018c13f800702fe10c401a819d24f60acc0a6833f028e050c108808b015e01fc9a880c5003a2dac06a80051ca901fe03d827f000e3ccc741893901320012037c77b00c71a0c03d80c706c20bfc1518277033a01bc0a180af00c501be03d8361018e0bfc0ce82f9029a006c13b82a304f2095403780910d1e01fc05182af0b7a01447d68a310a72171a051c07b018e0d8417f819d0036024413c807f00de0332048c07b018e0bfc13c819d00de0d8412a8a21000e05340848acf05f209dc151861108f6024429a80c10ba6036c07783d4812301ec090847b1442001c5b5840b055e014491a857d016605e422481150182174c07883e880ff091404882c3023d01be037811280c701ec1b0819d05f209fc01a806301020f8c05b4063800e35ac08a403980fe0544510403580c6003200ec3691e450036375801101a600340798039014624fc00384b9003a00d422c86e8803b034c02a80031eb2029404c92a710a50036375801101e600e400e800d02c6034c49f80a3111503ce03d803900aa289a01cc6eb002200e41f380db036e034c49f800714423d645b590a9013100e602a877b00221b0433483e701b6034c49f800716d63d64567813b007208d42cd8887020d033651080db0a6902de21880fd08a203d2044c089019a127474d4089819a125c6fe4049823a0124079407581a602243f381e103ea011c0f5921900ea04a42a3807d0219022606981f52646019200ec01d011100ae01580b6818300ac0604151803a12da06ec02b01b9029600e80a4829f0074ae54099803a0262048c02b0121013e00e804e81470074051414b8056067a021c01d0085042600e81088173007405c414980560b7a013c02b004d00fe00e803e80c30074030407f803a01fa0a3c01d0615051600e88d6828700ac284414180562e42080c01d020104fe00e8992827b00ac373413b803a2aba099c01d126504c600e89fc82570074a224129803a30d2093c01d14b9049600e9420824700ac4ed4121803a0d3a08fc02b1061046e00e875282330074a8f40d3803a034a08bc01d146d045600e8a48822300ac30f4107803a293a081c01d09d503b600e84ec81bf3a0c8b58297204d036e00e84f081af1b4c9224089896a1bac06f806310224f32037c38f033a014c3bd88a710f101a62f0892525ba249c4268079006601a40c480ed01ad01a641c820d1a3d015e51d8e94806310c403882028053015c5b6401380264822007d18f0062017c06d806900f6003c01482f6801f463c018805f00d2036c007959b2066271a014d45d0fa1003e03d87d10a7a014c007808900523fc4037408980221dda037c33d01122dac0a38acf00de235c49f40db820e01a60e08055047201a2053c0db006255ac08180a702564592081c0a722c5036e8c780db2b0647a206dd18f0062017c068958301b60444081844f229a1eac8de410382064582088d1f1089e46ea081c7ab23e5036e20594fb08b9017e8c7807b00da017c3c982ac8113015404480db05cd029e3d7819680bf01ec02f8055054a001c081405f80a604443c9807b022a0aca018d18f017a00c402f833b23d6343428f853d0a7647948f18715014e045c49691e90e6225c4437833f23d647a43159051000e097208bd1eb23c61c547ac8007067e1f3c82840a78ebe045a02fc33b231e02f402f833f014d017e19f9051000e3ac422791b700be10c48f585e3005f00bc6b5411790ae045631c8d5c822718e434a411185761dea05bc4e316e500c605e918f067e00c419d8ab0806319a431c833f06760cd4017908700063ac48f590e920a212ac7a0834d10ca561491f81150062478c8db844f016d041ea7d87d080131e7c00440c1857e0302081c56516d5002e143800a81ef10f407b404183320102077c0ef09d6133a07fc04904c503ee349801481e71b447ba40eb93ba1b4c57f40e5871a000a071c0711a99015603280e3028a18f431b805481c705140b68ecd06c21bac404942281bb1e343c589eb2651036e023944480b30164077870a81ab004c068c705019f001c5b540cd9bee1bcc6fe40c986f60342052c0d30875027e55a80cc808f07c40f3809f0bda1f9c02381dd142a00ac6db850c813f0514276809e808f027c025814516860c2c03d81f100220ab437593b3008d027e0ac807b071a027c0f381dd029a012c052802b0a1a285419880c907260ea418f8cef0a3103260f380a5023e00ac0ee804b01921bbc441822c8193079c052802b03ba03cc067850d142a000428c847b0559029601581dd0096051c05280c9001e160c1d48454814b000401580a5013e03cc067409f813e04ea052cd9b005607c402580db004602940bb80d481b7366c0f7802b03e207740f3850d142a486c575905122ba3ac48f291eb150a478c01d8b0881ab029490d840306b1033e22b802f08b903367018a631d89032e30a81270d5503167f380028187006413d40498092049205ec27f00f502ee29980c2816b201c06540a18862054a04dc0ef0329026601c8a57017e28f2049c59701b6038c2ee408981360c14174942880e3139c05680b50bce))) (q (ReplayFast.packedGroup 6 0xb60038259001e0ab4136837f071a00a4068809901360482010c53129a1006e03d801b0042031c6db81288043006c007825905660e3401082ad06b609b41ba80070626048401380650132019c1a98741144209e4009889d009a25d43b4810d0b6e0fe45678047141a2d5a010c01b001e0964ad0401b817a01ec01686690626006c1c6837f000e00a403380990f2e048200dc259055209d413c8021003600340578a29010a011c2e9401b804209641a482a904ee00dc444801b04ad00de0028259055209d4a7380210ba6001c0d0825d10d625040168037086203ec4ee803c806f001c23d8b5d0ebe00dc0248551011601e401c8e948093001c741803180620262016c07b0042096411782b3055a015419882790c86011ca738543005a0432023c3230222023c16089c5280d00f601082590ba6539c38890ff1c0a3fd48878999222100e6761803d1d6d008619a802100ea096401c8035034210c400380ff10da23140248ba90a3e015c03e802d0bde0c0c44b8fc1099a476201cc0210092288449f83ed0232151c0864021865a00840248035000e10c4023803880933a545378098808f2d9c5d48047052a000a01cc4310071011e28f809f0762225c597402180420964024828f127e000c023876f030e0262024c19d1d2a29bc5008018807300e44f1404784b201240d092a510da231402b857b13c6027c1d8804100e235344c38e00808302246fe4039825e2bec2f74025804a00be06d83e700bd003e0238301007204140078639196600e4229800f000200d421891e91d624144843802f1571003e02383010072114c020803908a60fac053800f0099011e01c845300f6001c5b58013009a02641f5811516c21324053850f054a29ec07381291ad500e60028a2100f600e4003838d06fe024201cc79313f2066401c40418a1e026201cc03900da13140ce850f005e0062018c0790229009e5b580670242066c04c4021801a02bc3754019800e045a00bc047028e07bc1a04015a0be025c8d04013815e202402e802100320054009833b0f961e3400b85ab00620cc402093bd064a0404003893f159e0b1c0378486802700641c580210032005402785ab004a009c0098431000e4ef4000833b00821cdc24d8b0f0332037a013c0a9015a131a00cc02100ba005400c804f1a5601ec04087b2803301ec00a804f004216ac2f3880900b202a400b87bf00c20094254838524f6006492884770196009a030c059004201742d58015277a0c9423c4017815e005a02cc0af0105010605783cf02dd00c66f4878b0f95005649f801500aa4ef4404804f00ba00842f385ab00620164030808702de20bc10280411642001c0994061877a001c49f800500d20262020cb2900c20d743f7403180b2001400a80210b5601749de802d105e021c1de80070062026200ac19d009e017401085e7008216ac00a80a1005a0162050c82f253e1fa42c78514802b013c02e8021008216ac02c802d000620bc04387c70bde005449f80eb02ea0c1c28a4083a77a24fc06983e2804f202406c9386802f008402780a12b36005a010c021004e1f4202cc05d021900860108027809e202405585ec804302d401093bd1012034c3e481e5127d0086010805d10120cec027844d0bda086c9b487c90aba2b9407c810c80434d8c02c805d009e0084695819915610086041800300b2017440493bd004e008462a80a50219009e013807a8107000c02c805d277a0cd49b4836d2956008202cc05d10124ef405b80b526be020c001802181a601644d38aff0042277405c85a102d502de13a807a80bb16d440480af0f921e2c472804f016a017409c8199089a0fe40a4814104f201ea05ac103009d02be0278035020502963e48ae50ded013e9de80d3127e001c02781331eb1028e003846113b9008e2b0896280330064011811e814323ac2d580ec81372654033408b824e045203bc04701a5018e003800513b900c6034893e8027009404d803507c62f4c229844d00263aa48458e008027004c04d83e302fe00c47a38f671e9e12347b1853d1a56018c393403180260f8c37a8031240a470429e8d2b00c6417a018c49123a646cc29e8d2b0e4e0bac0fc4025804a24fc018809b03b601541f140319442091401888ef1e0e1ecc29a85110cb224d46a1822a806300940c981370262288449f81db01160154122803100ee0c72018cf4b0062031c2bf4077806224d403b408b848a1f8c35d935f00ef350c237822c804b055409b802503b648d408180a1144101a65b58acf026a01a456781350b4200fc1ba804f022a04cc04581d916d2215442692c916ca028c5b680770192387c58540a390120454008874f1a622d7409185f080d3034c02a813301ae3cdc19d8ee0804b00640118025048a047a008c09900f6001c00880b3018e033c04e8067071a05d4019cb651a5a2d82008c037000e53a403d85d9001a136403c8011023600dc1de875f0f3a03941ba8033004e1dec2be86690bba249c469844b00d22014067406989b201e412080690176376a019c5d9001a00dc1de8375004e15f42ee8927124a213496e80330311020e40387c9024602d201bc03700aa566c03d831b1a6100de03d880709ca037400680350f9a020c01b409d870e10ba01bc055006d0266002809c810b015404240938046030a048c10b0229) (q (ReplayFast.packedGroup 5 0x2c334800d001e1c04004400b8006000402a800700162daa001c0110006031c031802d003a05cca208093044e039c1b589bf01c10046063809d00ce005407d8a21000e04540088175000e00cc5b54011800e2dac00a80fb1442031c04e81150022019c04c8b6f0ffa136c0188161016619b409684e70a1d005600189ab0145002e0059138801f002c830400da0be002e03d800b0036034c00b802a8017009c007800b001a02bc31b94bb006a12f400a400b804e003c005801f00321144020893e8033007c00c82591d760aa200fc027003e006407d8259055200b4001401f8016009c007893f1442353443e870e8017007c005800d015e009c31b94bb006a12f200fc00b004e003c01a80159442040c29a400b8056006400d82590682053c01380230016005442f84510205002e015801f0096002c0118d4d007609fc00d82590342005c952886d105646844f1851f14ce1c1c0bf95252381007e005802304fe3d9c8d0800701e2007c8e040158016006413f8259000e0acc00780150042006412c82b3001e00ac005801b0862349c25e80170255008613f800700320964159800f00160054010801904b20acc007800b055201ac028803b04fe001c12d886d106a10c44fb80711ece03c457b91d6804309fc00c82590566003c0058d4d01e9002e015800b009604fc09280b08017006412c82b3127e002c2518003000e2dac36782a9004600ac0108a2101f600b2010c3ed0049002e49f800716d61b3c00c8259056600ac01080fb0d22002c00c8259056603ec154802d84ea018a012c01b04b20d040a78f150c2e3da2010c025004100ae00c825900360d12013c25900320aca011c01904b2003c1594019927e008c00c80550036001c013833b00ee01941f1916d00b602344b14027800e24fc13f80270046006402a801b010e17bc03a8ff510be0f8c18e843101c5009e011805500324682011c00716d624fc367806500260132010c02f0026010a00cc259001e0ab400c805500a60cec096826d000e003c1bf838b071a0dd45b580990242009c033806504f209dca4187411442004c44f889d009a25644ba8769021a14ec0ac853d027a390c015803f159e24fc444807f008a16345ad401980320154760801901a2003c75f40198036006403a80868033003c02a802d241200843148055005a001c1c5827f003600dc011803901e232ec00c90f52382475c08784850b3a47a4039844d1441008e003827f0076096c43288fb00aa025490691fb0046140201cc0551ecd008602a802d000e09fc01d825b10da211c00d8037007243d49069205021e008201cc055005a3d9a01bc0551fba) (ReplayFast.packedGroup 0 0x1ec002800716d6000c1ba8055071a00041bf8029024201940338013009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37465 : (runProg 6 (evenMask 217) (s37465,get4 s37465 0) p37465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h68 h86 h87 h88 h90 h96 h102 h103 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s37465 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3269 63),(R (R Z7197 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z723,(R (R Z4528 u32 32) u96 96),(R Z7842 u122 122),Z723⟩,⟨(R Z1759 u102 102),(R (R Z5716 u32 32) u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2524 49),(R (R (R Z6726 u44 44) u68 68) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z163,Z3522,Z7360,Z163⟩,⟨(R u24 Z971 24),(R Z4877 u103 103),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1926,(R (R Z5811 u102 102) u120 120),Z1926,Z1926⟩,⟨Z2669,(R Z6833 u68 68),Z2669,Z2669⟩⟩,⟨⟨(R Z401 u68 68),Z3704,Z7640,(R Z401 u68 68)⟩,⟨(R u24 Z1194 24),(R Z5164 u102 102),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2108,Z6123,Z2108,Z2108⟩,⟨(R u24 Z2863 24),Z6929,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z567,Z3866,Z7738,Z567⟩,⟨(R u90 Z1423 90),(R (R Z5383 u86 86) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2350,Z6544,Z2350,Z2350⟩,⟨(R u63 Z3125 63),Z7072,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3327,Z7238,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),(R (R Z4590 u102 102) u103 103),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1791,(R (R Z5733 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2541,(R Z6746 u68 68),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z225 65),Z3575,(R (R Z7439 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z998,(R (R Z4943 u86 86) u102 102),Z998,Z998⟩,⟨Z1942,(R Z5847 u120 120),Z1942,Z1942⟩,⟨Z2700,(R Z6849 u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z446 65),Z3756,Z7667,(R u65 Z446 65)⟩,⟨(R u90 Z1267 90),(R (R Z5247 u32 32) u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2141,Z6175,Z2141,Z2141⟩,⟨(R u113 Z2955 113),Z6975,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R Z4006 u32 32) u96 96),(R (R Z7761 u44 44) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1470,(R Z5403 u86 86),Z1470,Z1470⟩,⟨Z2366,Z6608,Z2366,Z2366⟩,⟨Z3183,Z7114,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R (R Z7260 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R (R Z4773 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1831,(R (R (R Z5751 u32 32) u96 96) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2577 113),(R Z6772 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z268,Z3635,Z7472,Z268⟩,⟨(R u87 Z1064 87),(R (R Z5010 u32 32) u96 96),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2036,(R Z5987 u68 68),Z2036,Z2036⟩,⟨Z2753,(R (R (R Z6876 u44 44) u68 68) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z486,Z3792,Z7690,Z486⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5310 u120 120),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6232 u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3025 63),Z6998,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,(R (R Z4148 u32 32) u96 96),(R (R Z7789 u44 44) u108 108),Z669⟩,⟨Z1509,(R (R Z5603 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2397,Z6659,Z2397,Z2397⟩,⟨Z3217,(R (R Z7147 u44 44) u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R (R (R Z7286 u44 44) u108 108) u122 122),(R u1 Z104 1)⟩,⟨(R Z888 u26 26),(R (R (R Z4850 u32 32) u96 96) u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1871,(R (R Z5789 u102 102) u103 103),Z1871,Z1871⟩,⟨(R u113 Z2634 113),(R Z6811 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3672,Z7601,(R u79 Z328 79)⟩,⟨(R u24 Z1090 24),Z5137,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2052,Z6059,Z2052,Z2052⟩,⟨Z2778,Z6899,Z2778,Z2778⟩⟩,⟨⟨(R u15 Z518 15),Z3829,Z7715,(R u15 Z518 15)⟩,⟨Z1375,(R (R (R (R Z5365 u32 32) u86 86) u96 96) u103 103),Z1375,Z1375⟩,⟨Z2295,Z6500,Z2295,Z2295⟩,⟨Z3073,(R (R Z7022 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨Z705,(R Z4294 u86 86),(R Z7817 u122 122),Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5662 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6691,Z2478,Z2478⟩,⟨(R u63 Z3247 63),Z7167,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3293 127),Z7219,(R u1 Z7 1)⟩,⟨(R u15 Z730 15),(R (R Z4538 u32 32) u96 96),(R (R Z7846 u44 44) u108 108),(R u15 Z730 15)⟩,⟨(R Z1763 u102 102),(R (R (R Z5720 u32 32) u96 96) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2528 113),(R Z6731 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z167,Z3546,(R (R Z7389 u44 44) u108 108),Z167⟩,⟨(R u24 Z976 24),(R Z4882 u103 103),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1930,(R Z5817 u103 103),Z1930,Z1930⟩,⟨Z2682,(R Z6837 u68 68),Z2682,Z2682⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3718,(R (R Z7647 u44 44) u108 108),(R (R Z405 u68 68) u88 88)⟩,⟨(R (R u24 (R Z1203 u23 23) 24) u32 32),Z5183,(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R u24 (R Z1203 u23 23) 24) u32 32)⟩,⟨Z2115,Z6139,Z2115,Z2115⟩,⟨(R u24 Z2875 24),Z6939,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z587 u44 44),Z3875,Z7744,(R Z587 u44 44)⟩,⟨Z1430,(R (R Z5388 u86 86) u102 102),Z1430,Z1430⟩,⟨Z2354,Z6555,Z2354,Z2354⟩,⟨(R u63 Z3140 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,Z7245,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),(R Z4617 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u103 103),(R (R Z5737 u32 32) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2545 49),(R Z6753 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3589,Z7446,(R u65 Z233 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4950 u86 86),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1948,Z5859,Z1948,Z1948⟩,⟨(R u49 Z2707 49),(R (R (R Z6858 u44 44) u68 68) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3761,(R Z7672 u122 122),(R u65 Z452 65)⟩,⟨Z1280,(R (R Z5261 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2145,Z6203,Z2145,Z2145⟩,⟨Z2966,(R Z6981 u122 122),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z622 15),(R Z4018 u103 103),(R Z7765 u122 122),(R u15 Z622 15)⟩,⟨Z1481,(R Z5411 u86 86),Z1481,Z1481⟩,⟨Z2375,Z6619,Z2375,Z2375⟩,⟨Z3194,(R (R Z7123 u44 44) u108 108),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3420,(R (R Z7267 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4788 u32 32) u86 86) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1843 u44 44),(R Z5757 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u49 Z2596 49),(R Z6782 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z275,Z3642,Z7486,Z275⟩,⟨(R u24 Z1077 24),Z5047,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2040,(R Z6008 u68 68),Z2040,Z2040⟩,⟨Z2761,(R Z6881 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u90 Z495 90),Z3799,(R Z7696 u122 122),(R u90 Z495 90)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5343 u86 86) u102 102),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2189,Z6308,Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z7007,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z683,Z4166,(R (R Z7798 u44 44) u108 108),Z683⟩,⟨(R Z1525 u26 26),(R (R Z5607 u32 32) u96 96),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2401,Z6668,Z2401,Z2401⟩,⟨(R Z3224 u122 122),(R Z7151 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R Z7291 u122 122),(R u65 Z129 65)⟩,⟨(R u90 Z910 90),(R (R Z4854 u32 32) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1880,(R (R (R Z5793 u102 102) u103 103) u120 120),Z1880,Z1880⟩,⟨Z2647,(R Z6815 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3682,(R (R Z7613 u44 44) u108 108),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1094,(R (R Z5141 u32 32) u96 96),Z1094,Z1094⟩,⟨(R (R Z2078 u102 102) u103 103),Z6079,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6906,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z3843,(R (R Z7723 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1387,(R (R (R Z5369 u32 32) u86 86) u96 96),Z1387,Z1387⟩,⟨Z2319,Z6508,Z2319,Z2319⟩,⟨(R Z3094 u44 44),(R (R (R Z7030 u44 44) u108 108) u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z710,(R (R Z4428 u32 32) u96 96),(R (R Z7825 u44 44) u108 108),Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5679 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2501 u108 108),Z6703,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3251 127),(R Z7172 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3318,Z7227,(R u1 Z11 1)⟩,⟨(R u15 Z735 15),(R (R (R Z4542 u32 32) u96 96) u120 120),(R Z7852 u122 122),(R u15 Z735 15)⟩,⟨Z1773,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1773,Z1773⟩,⟨(R u113 Z2532 113),(R Z6737 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3553,Z7423,(R u1 Z201 1)⟩,⟨(R u24 Z982 24),(R Z4901 u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1934,(R Z5826 u103 103),Z1934,Z1934⟩,⟨Z2689,(R Z6841 u68 68),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z415 1),Z3724,(R Z7651 u122 122),(R u1 Z415 1)⟩,⟨(R (R u24 Z1208 24) u32 32),(R (R Z5200 u86 86) u103 103),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2125,Z6148,Z2125,Z2125⟩,⟨Z2912,Z6961,Z2912,Z2912⟩⟩,⟨⟨(R Z591 u44 44),Z3881,Z7750,(R Z591 u44 44)⟩,⟨Z1440,(R (R Z5393 u86 86) u103 103),Z1440,Z1440⟩,⟨Z2358,Z6579,Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z7098,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,Z7249,(R u65 Z32 65)⟩,⟨(R u15 Z759 15),(R Z4634 u103 103),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,(R (R Z5742 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u49 Z2549 49),(R Z6757 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z244,Z3598,Z7454,Z244⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5002 u32 32) u96 96),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2001,(R Z5870 u120 120),Z2001,Z2001⟩,⟨(R u113 Z2727 113),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z463,Z3765,(R (R Z7680 u44 44) u108 108),Z463⟩,⟨(R u90 Z1317 90),(R (R (R Z5265 u32 32) u96 96) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2155,Z6212,Z2155,Z2155⟩,⟨Z2986,Z6985,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z646 79),(R Z4058 u86 86),Z7770,(R u79 Z646 79)⟩,⟨Z1493,(R (R Z5415 u86 86) u120 120),Z1493,Z1493⟩,⟨Z2381,Z6632,Z2381,Z2381⟩,⟨Z3198,Z7129,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,(R (R Z7273 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4794 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1850,(R Z5761 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2610 49),(R (R (R Z6788 u44 44) u68 68) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3651,Z7575,(R (R Z296 u86 86) u102 102)⟩,⟨Z1081,(R Z5078 u86 86),Z1081,Z1081⟩,⟨Z2044,(R Z6019 u68 68),Z2044,Z2044⟩,⟨Z2768,Z6888,Z2768,Z2768⟩⟩,⟨⟨(R u90 Z499 90),Z3813,(R (R Z7700 u44 44) u108 108),(R u90 Z499 90)⟩,⟨Z1362,(R Z5348 u86 86),Z1362,Z1362⟩,⟨Z2230,(R (R Z6332 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u127 Z3051 127),Z7012,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z691,(R Z4218 u102 102),(R (R Z7803 u44 44) u108 108),Z691⟩,⟨Z1536,(R (R Z5653 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6677 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u122 122),(R Z7157 u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨Z148,Z3498,(R (R Z7338 u44 44) u108 108),Z148⟩,⟨(R Z940 u23 23),(R (R Z4858 u32 32) u96 96),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1894,(R Z5798 u102 102),Z1894,Z1894⟩,⟨Z2655,(R Z6822 u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u24 Z365 24),Z3688,(R (R Z7623 u44 44) u108 108),(R u24 Z365 24)⟩,⟨(R u87 Z1167 87),(R (R Z5146 u32 32) u96 96),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6095,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2806,Z6911,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z545 79),Z3849,Z7727,(R u79 Z545 79)⟩,⟨(R Z1392 u95 95),(R (R Z5373 u86 86) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2330,Z6520,Z2330,Z2330⟩,⟨Z3106,(R Z7036 u122 122),Z3106,Z3106⟩⟩,⟨⟨Z715,(R (R Z4472 u32 32) u96 96),Z7830,Z715⟩,⟨Z1734,(R (R (R Z5708 u32 32) u96 96) u102 102),Z1734,Z1734⟩,⟨(R Z2505 u108 108),(R Z6716 u68 68),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3257 127),Z7185,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3323,Z7231,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R (R Z4546 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1786,(R (R (R (R Z5729 u32 32) u96 96) u103 103) u120 120),Z1786,Z1786⟩,⟨(R u113 Z2536 113),(R Z6742 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3560,Z7432,(R u1 Z212 1)⟩,⟨(R u24 Z987 24),(R (R Z4926 u32 32) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1938,(R (R Z5835 u103 103) u120 120),Z1938,Z1938⟩,⟨(R Z2696 u120 120),(R Z6845 u68 68),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3742,Z7658,(R u65 Z434 65)⟩,⟨(R Z1260 u26 26),(R (R Z5205 u86 86) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2133,Z6156,Z2133,Z2133⟩,⟨(R u49 Z2930 49),Z6971,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3885,Z7755,(R (R Z613 u68 68) u108 108)⟩,⟨Z1454,(R Z5399 u86 86),Z1454,Z1454⟩,⟨Z2362,Z6593,Z2362,Z2362⟩,⟨(R u127 Z3165 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,Z7254,(R u1 Z37 1)⟩,⟨(R u15 Z765 15),(R (R Z4740 u32 32) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1824,(R (R (R Z5747 u32 32) u96 96) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2570 113),(R Z6762 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z261,Z3613,Z7465,Z261⟩,⟨(R Z1045 u23 23),(R (R Z5006 u32 32) u96 96),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2032,(R Z5960 u68 68),Z2032,Z2032⟩,⟨(R u113 Z2738 113),(R Z6872 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3773,(R Z7686 u122 122),(R Z482 u26 26)⟩,⟨(R u90 Z1325 90),(R (R Z5282 u102 102) u120 120),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2169,Z6223,Z2169,Z2169⟩,⟨(R Z2990 u26 26),Z6993,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4079 u32 32) u96 96),Z7779,(R u79 Z657 79)⟩,⟨(R Z1497 u95 95),(R (R (R Z5599 u32 32) u96 96) u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2390,Z6648,Z2390,Z2390⟩,⟨Z3203,Z7133,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z88,Z3458,Z7281,Z88⟩,⟨Z864,(R Z4798 u86 86),Z864,Z864⟩,⟨(R Z1867 u68 68),(R Z5767 u103 103),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2623 113),(R (R Z6792 u68 68) u122 122),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z300,Z3665,Z7586,Z300⟩,⟨Z1086,(R Z5086 u86 86),Z1086,Z1086⟩,⟨Z2048,Z6031,Z2048,Z2048⟩,⟨Z2774,Z6893,Z2774,Z2774⟩⟩,⟨⟨(R u90 Z504 90),Z3820,Z7709,(R u90 Z504 90)⟩,⟨Z1367,(R Z5353 u86 86),Z1367,Z1367⟩,⟨(R Z2237 u108 108),Z6456,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z7017 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z696,(R (R (R Z4272 u32 32) u86 86) u96 96),(R (R (R Z7811 u44 44) u108 108) u122 122),Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5657 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,(R (R Z6684 u44 44) u108 108),Z2454,Z2454⟩,⟨(R u63 Z3237 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z159,Z3505,Z7350,Z159⟩,⟨(R u87 Z950 87),(R Z4870 u102 102),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5806 u102 102),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2664,(R Z6829 u68 68),Z2664,Z2664⟩⟩,⟨⟨Z375,Z3696,Z7630,Z375⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5156,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2096,Z6111,Z2096,Z2096⟩,⟨(R Z2829 u23 23),Z6915,(R Z2829 u23 23),(R Z2829 u23 23)⟩⟩,⟨⟨(R u79 Z556 79),Z3860,(R Z7732 u122 122),(R u79 Z556 79)⟩,⟨Z1403,(R (R Z5379 u86 86) u120 120),Z1403,Z1403⟩,⟨Z2345,(R Z6532 u122 122),Z2345,Z2345⟩,⟨(R (R Z3120 u108 108) u122 122),Z7050,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z719,(R (R Z4516 u32 32) u96 96),(R (R Z7834 u44 44) u108 108),Z719⟩,⟨Z1752,(R (R Z5712 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u49 Z2514 49),(R Z6722 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z7192,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3270 63),Z7199,(R u1 Z4 1)⟩,⟨(R u15 Z726 15),(R (R Z4532 u32 32) u96 96),(R (R Z7843 u44 44) u108 108),(R u15 Z726 15)⟩,⟨(R Z1760 u102 102),(R (R (R (R Z5717 u32 32) u96 96) u102 102) u103 103),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2525 113),(R Z6727 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z164,Z3525,Z7368,Z164⟩,⟨Z973,(R Z4879 u103 103),Z973,Z973⟩,⟨Z1927,(R Z5813 u102 102),Z1927,Z1927⟩,⟨Z2670,(R (R (R Z6834 u44 44) u68 68) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3706,Z7641,(R (R Z402 u68 68) u88 88)⟩,⟨(R u24 Z1195 24),(R (R Z5169 u103 103) u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2110,Z6132,Z2110,Z2110⟩,⟨Z2871,Z6930,Z2871,Z2871⟩⟩,⟨⟨Z568,Z3868,Z7739,Z568⟩,⟨(R u90 Z1424 90),(R (R Z5385 u86 86) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2351,Z6548,Z2351,Z2351⟩,⟨(R u63 Z3126 63),Z7074,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3351,Z7239,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R Z4594 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1799,(R (R Z5734 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u49 Z2542 49),(R (R Z6747 u68 68) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3577,Z7441,(R u65 Z226 65)⟩,⟨Z1000,(R (R Z4944 u86 86) u103 103),Z1000,Z1000⟩,⟨Z1943,Z5848,Z1943,Z1943⟩,⟨(R u49 Z2701 49),(R (R (R Z6851 u44 44) u68 68) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3758,(R (R Z7668 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u90 Z1268 90),(R (R Z5258 u32 32) u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2142,Z6191,Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z618,(R (R Z4007 u32 32) u96 96),(R (R (R Z7762 u44 44) u108 108) u122 122),Z618⟩,⟨Z1471,(R (R Z5405 u86 86) u120 120),Z1471,Z1471⟩,⟨Z2368,(R (R Z6611 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3184,Z7115,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3415,Z7262,(R u1 Z42 1)⟩,⟨(R u79 Z789 79),Z4774,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1834,(R (R Z5752 u32 32) u96 96),Z1834,Z1834⟩,⟨(R Z2593 u122 122),(R (R (R Z6774 u44 44) u68 68) u108 108),(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨Z270,Z3637,(R (R Z7480 u44 44) u108 108),Z270⟩,⟨(R u87 Z1065 87),(R (R Z5011 u32 32) u96 96),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2037,(R Z5992 u68 68),Z2037,Z2037⟩,⟨Z2755,(R (R (R (R Z6877 u44 44) u68 68) u108 108) u122 122),Z2755,Z2755⟩⟩,⟨⟨(R u90 Z488 90),Z3793,(R (R Z7692 u44 44) u108 108),(R u90 Z488 90)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5311 u120 120),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6256,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u63 Z3031 63),Z6999,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z671,(R Z4154 u102 102),(R (R (R Z7790 u44 44) u108 108) u122 122),Z671⟩,⟨Z1510,(R (R Z5604 u32 32) u96 96),Z1510,Z1510⟩,⟨(R Z2398 u102 102),Z6660,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3218,Z7148,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,Z7287,(R u65 Z126 65)⟩,⟨(R Z889 u26 26),(R (R (R Z4851 u32 32) u96 96) u103 103),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1873,(R (R Z5790 u102 102) u103 103),Z1873,Z1873⟩,⟨(R u113 Z2635 113),(R Z6812 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3675,(R (R Z7607 u44 44) u108 108),(R u79 Z331 79)⟩,⟨(R u24 Z1091 24),(R (R Z5138 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2055,Z6069,Z2055,Z2055⟩,⟨Z2779,(R Z6900 u122 122),Z2779,Z2779⟩⟩,⟨⟨(R u15 Z519 15),Z3830,Z7716,(R u15 Z519 15)⟩,⟨Z1376,(R (R (R Z5366 u32 32) u86 86) u96 96),Z1376,Z1376⟩,⟨Z2300,Z6503,Z2300,Z2300⟩,⟨Z3080,(R (R Z7027 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z706,(R (R Z4303 u86 86) u120 120),(R (R Z7818 u44 44) u108 108),Z706⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5663 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2479 u44 44),Z6695,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3248 127),Z7168,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3296 127),Z7220,(R u1 Z8 1)⟩,⟨(R u15 Z731 15),(R (R Z4539 u32 32) u96 96),(R (R (R Z7847 u44 44) u108 108) u122 122),(R u15 Z731 15)⟩,⟨Z1765,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2529 113),(R Z6733 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z194,Z3547,(R (R Z7390 u44 44) u108 108),Z194⟩,⟨(R u24 Z977 24),Z4890,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1931,(R (R Z5820 u103 103) u120 120),Z1931,Z1931⟩,⟨Z2683,(R (R Z6838 u68 68) u122 122),Z2683,Z2683⟩⟩,⟨⟨Z406,Z3719,Z7648,Z406⟩,⟨(R (R u24 (R Z1204 u23 23) 24) u32 32),(R (R (R Z5197 u32 32) u86 86) u96 96),(R (R u24 (R Z1204 u23 23) 24) u32 32),(R (R u24 (R Z1204 u23 23) 24) u32 32)⟩,⟨Z2116,Z6140,Z2116,Z2116⟩,⟨(R u24 Z2877 24),(R (R Z6941 u44 44) u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z588 u44 44),Z3878,Z7746,(R Z588 u44 44)⟩,⟨(R u90 Z1434 90),(R (R Z5389 u86 86) u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2355,Z6563,Z2355,Z2355⟩,⟨(R u127 Z3151 127),Z7078,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7246,(R u65 Z29 65)⟩,⟨(R u79 Z755 79),(R Z4620 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1814 u103 103),(R (R Z5739 u32 32) u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2546 49),(R Z6754 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3591,(R (R Z7448 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R Z1018 u88 88),(R Z4951 u86 86),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1950,Z5864,Z1950,Z1950⟩,⟨(R u49 Z2717 49),(R Z6859 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z455,Z3762,(R (R Z7673 u44 44) u108 108),Z455⟩,⟨Z1287,(R (R Z5262 u32 32) u96 96),Z1287,Z1287⟩,⟨Z2146,Z6204,Z2146,Z2146⟩,⟨Z2968,Z6982,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z630 15),Z4022,Z7766,(R u15 Z630 15)⟩,⟨Z1482,(R (R Z5412 u86 86) u120 120),Z1482,Z1482⟩,⟨Z2377,Z6623,Z2377,Z2377⟩,⟨Z3195,Z7125,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,Z7268,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4789 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1844 u44 44),(R (R Z5758 u102 102) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2597 49),(R Z6783 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z284,Z3645,(R Z7487 u122 122),Z284⟩,⟨(R u24 Z1078 24),(R (R Z5062 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2041,(R (R (R Z6011 u44 44) u68 68) u108 108),Z2041,Z2041⟩,⟨Z2762,(R (R Z6883 u68 68) u122 122),Z2762,Z2762⟩⟩,⟨⟨Z496,Z3800,Z7697,Z496⟩,⟨Z1341,(R (R Z5344 u86 86) u103 103),Z1341,Z1341⟩,⟨(R Z2212 u44 44),Z6319,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z7009,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z688,(R Z4190 u86 86),Z7799,Z688⟩,⟨(R (R Z1526 u26 26) u32 32),(R Z5614 u120 120),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6672 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u122 122),Z7152,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R Z7292 u122 122),(R u65 Z130 65)⟩,⟨(R Z913 u86 86),(R (R Z4855 u32 32) u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1881,(R (R Z5794 u102 102) u103 103),Z1881,Z1881⟩,⟨Z2652,(R Z6816 u68 68),Z2652,Z2652⟩⟩,⟨⟨Z353,Z3683,Z7615,Z353⟩,⟨Z1095,(R (R Z5142 u32 32) u96 96),Z1095,Z1095⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z6083 u44 44) u108 108),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6907,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z539 79),Z3845,(R (R Z7724 u44 44) u108 108),(R u79 Z539 79)⟩,⟨(R Z1388 u95 95),(R (R (R (R Z5370 u32 32) u86 86) u96 96) u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2326,Z6512,Z2326,Z2326⟩,⟨(R Z3095 u44 44),Z7031,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z711,(R Z4434 u102 102),(R (R (R Z7826 u44 44) u108 108) u122 122),Z711⟩,⟨Z1712,Z5701,Z1712,Z1712⟩,⟨(R Z2502 u108 108),(R Z6712 u122 122),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3253 127),Z7177,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z7228,(R u1 Z12 1)⟩,⟨(R u15 Z737 15),(R (R (R Z4543 u32 32) u96 96) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1782,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1782,Z1782⟩,⟨(R u113 Z2533 113),(R Z6738 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3555,Z7424,(R u1 Z206 1)⟩,⟨(R u24 Z983 24),(R Z4905 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1935,(R Z5827 u103 103),Z1935,Z1935⟩,⟨Z2693,(R Z6842 u68 68),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z423 1),Z3735,Z7653,(R u1 Z423 1)⟩,⟨Z1235,(R Z5201 u86 86),Z1235,Z1235⟩,⟨Z2128,(R (R Z6151 u44 44) u108 108),Z2128,Z2128⟩,⟨(R u49 Z2917 49),Z6962,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z594,Z3882,Z7751,Z594⟩,⟨(R Z1445 u96 96),(R (R (R Z5394 u86 86) u103 103) u120 120),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2359,(R (R Z6583 u44 44) u108 108),Z2359,Z2359⟩,⟨(R u127 Z3162 127),Z7099,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z7250,(R u65 Z34 65)⟩,⟨(R u15 Z760 15),(R (R Z4638 u103 103) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1819,(R (R Z5743 u32 32) u96 96),Z1819,Z1819⟩,⟨(R u49 Z2550 49),(R (R (R Z6759 u44 44) u68 68) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z247,Z3602,Z7458,Z247⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R (R Z5003 u32 32) u96 96) u102 102),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2002,(R Z5872 u120 120),Z2002,Z2002⟩,⟨(R u113 Z2731 113),(R Z6866 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z470,Z3767,(R (R (R Z7681 u44 44) u108 108) u122 122),Z470⟩,⟨(R u90 Z1319 90),(R (R Z5266 u32 32) u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2156,(R (R Z6215 u44 44) u108 108),Z2156,Z2156⟩,⟨(R Z2987 u26 26),(R (R Z6987 u44 44) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4060 u86 86),(R (R Z7771 u44 44) u108 108),(R u79 Z647 79)⟩,⟨(R Z1494 u95 95),(R (R Z5416 u86 86) u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2384,(R (R Z6635 u44 44) u108 108),Z2384,Z2384⟩,⟨Z3199,Z7130,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,Z7275,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4795 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1856,(R Z5764 u103 103),Z1856,Z1856⟩,⟨Z2619,(R Z6789 u68 68),Z2619,Z2619⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3654,Z7578,(R (R Z297 u86 86) u102 102)⟩,⟨Z1082,(R (R Z5080 u86 86) u103 103),Z1082,Z1082⟩,⟨Z2045,(R Z6023 u68 68),Z2045,Z2045⟩,⟨Z2769,Z6890,Z2769,Z2769⟩⟩,⟨⟨Z500,Z3814,Z7701,Z500⟩,⟨Z1363,(R (R Z5349 u86 86) u120 120),Z1363,Z1363⟩,⟨Z2231,Z6339,Z2231,Z2231⟩,⟨(R u127 Z3056 127),Z7013,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z693,(R (R (R Z4269 u32 32) u86 86) u96 96),(R (R Z7808 u44 44) u108 108),Z693⟩,⟨(R u90 Z1545 90),(R (R (R Z5654 u32 32) u96 96) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6679 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u122 122),(R (R Z7158 u44 44) u108 108),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨Z150,Z3500,Z7341,Z150⟩,⟨Z941,(R Z4859 u102 102),Z941,Z941⟩,⟨Z1896,(R Z5801 u102 102),Z1896,Z1896⟩,⟨Z2656,(R (R (R Z6824 u44 44) u68 68) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z366,Z3689,(R (R Z7624 u44 44) u108 108),Z366⟩,⟨(R u87 Z1168 87),(R (R Z5147 u32 32) u96 96),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2083,Z6103,Z2083,Z2083⟩,⟨(R u63 Z2808 63),(R (R Z6912 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3854,Z7728,(R u79 Z550 79)⟩,⟨(R Z1393 u95 95),(R (R Z5374 u86 86) u103 103),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2342,Z6525,Z2342,Z2342⟩,⟨Z3115,Z7042,Z3115,Z3115⟩⟩,⟨⟨Z716,(R Z4478 u102 102),(R Z7831 u122 122),Z716⟩,⟨Z1735,(R (R (R Z5709 u32 32) u96 96) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2509 49),(R Z6719 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z7186,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,(R (R Z7233 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R (R Z4547 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1787,Z1787⟩,⟨(R u113 Z2537 113),(R (R (R Z6743 u44 44) u68 68) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3561,Z7434,(R u1 Z213 1)⟩,⟨(R u24 Z988 24),(R Z4934 u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1939,(R (R Z5836 u103 103) u120 120),Z1939,Z1939⟩,⟨Z2697,(R Z6846 u68 68),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z437 65),Z3745,Z7660,(R u65 Z437 65)⟩,⟨(R u90 Z1262 90),(R Z5206 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2134,Z6159,Z2134,Z2134⟩,⟨(R u49 Z2932 49),Z6972,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z614 u108 108),Z3886,(R Z7758 u122 122),(R Z614 u108 108)⟩,⟨Z1464,(R (R Z5400 u86 86) u120 120),Z1464,Z1464⟩,⟨Z2363,Z6596,Z2363,Z2363⟩,⟨(R u127 Z3166 127),Z7104,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3405,Z7255,(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R (R Z4757 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1825,(R (R Z5748 u32 32) u96 96),Z1825,Z1825⟩,⟨(R u113 Z2571 113),(R (R Z6763 u68 68) u122 122),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z262,Z3620,Z7466,Z262⟩,⟨(R Z1046 u23 23),(R (R Z5007 u32 32) u96 96),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2033,(R Z5963 u68 68),Z2033,Z2033⟩,⟨(R u113 Z2743 113),(R (R Z6873 u68 68) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3774,(R Z7687 u122 122),(R Z483 u26 26)⟩,⟨(R u90 Z1326 90),(R (R Z5289 u103 103) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2171,Z6225,Z2171,Z2171⟩,⟨(R Z2991 u26 26),Z6994,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4080 u32 32) u96 96),Z7780,(R u79 Z658 79)⟩,⟨(R Z1499 u95 95),(R (R (R Z5600 u32 32) u96 96) u103 103),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2393,(R Z6652 u122 122),Z2393,Z2393⟩,⟨Z3211,Z7135,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R (R Z7283 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R Z885 u26 26),(R (R Z4827 u32 32) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5779,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2624 113),(R Z6807 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3666,(R (R Z7592 u44 44) u108 108),(R u15 Z309 15)⟩,⟨(R u24 Z1087 24),(R (R Z5116 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2049,Z6032,Z2049,Z2049⟩,⟨Z2775,Z6894,Z2775,Z2775⟩⟩,⟨⟨(R u90 Z505 90),Z3823,Z7710,(R u90 Z505 90)⟩,⟨Z1369,(R Z5358 u86 86),Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R (R Z6476 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),Z7018,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z697,(R (R Z4278 u86 86) u102 102),Z7812,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5659 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2475 u44 44),(R (R (R Z6685 u44 44) u108 108) u122 122),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3239 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z160,Z3517,Z7351,Z160⟩,⟨(R u87 Z960 87),(R Z4872 u102 102),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5807 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2665,(R Z6830 u68 68),Z2665,Z2665⟩⟩,⟨⟨Z383,Z3697,(R Z7632 u122 122),Z383⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5158 u102 102),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2102,Z6112,Z2102,Z2102⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z6916 u122 122),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3861,Z7733,(R u79 Z557 79)⟩,⟨Z1404,(R Z5380 u86 86),Z1404,Z1404⟩,⟨Z2347,Z6536,Z2347,Z2347⟩,⟨(R (R Z3121 u108 108) u122 122),Z7051,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z720,(R (R (R Z4518 u32 32) u96 96) u102 102),(R (R Z7835 u44 44) u108 108),Z720⟩,⟨Z1753,(R (R Z5713 u32 32) u96 96),Z1753,Z1753⟩,⟨(R u49 Z2515 49),(R Z6723 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),Z7193,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3272 63),Z7200,(R u1 Z5 1)⟩,⟨(R u15 Z727 15),(R (R Z4536 u32 32) u96 96),(R (R Z7844 u44 44) u108 108),(R u15 Z727 15)⟩,⟨(R Z1761 u102 102),(R (R (R Z5718 u32 32) u96 96) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2526 113),(R Z6728 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z165,Z3528,Z7371,Z165⟩,⟨Z974,(R (R Z4880 u103 103) u120 120),Z974,Z974⟩,⟨Z1928,(R (R Z5814 u102 102) u120 120),Z1928,Z1928⟩,⟨Z2671,(R Z6835 u68 68),Z2671,Z2671⟩⟩,⟨⟨(R Z403 u88 88),Z3710,Z7644,(R Z403 u88 88)⟩,⟨(R u24 Z1198 24),Z5174,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2112,Z6135,Z2112,Z2112⟩,⟨(R u24 Z2872 24),Z6934,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z576,Z3873,Z7741,Z576⟩,⟨Z1428,(R (R Z5386 u86 86) u102 102),Z1428,Z1428⟩,⟨Z2352,(R (R Z6551 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u63 Z3127 63),Z7075,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3352,Z7241,(R u65 Z25 65)⟩,⟨(R u79 Z750 79),(R Z4598 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1800,(R (R (R Z5735 u32 32) u96 96) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2543 49),(R Z6749 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3578,Z7442,(R u65 Z227 65)⟩,⟨Z1005,(R Z4945 u86 86),Z1005,Z1005⟩,⟨Z1944,(R Z5854 u120 120),Z1944,Z1944⟩,⟨(R u49 Z2705 49),(R Z6853 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3759,Z7669,(R u65 Z449 65)⟩,⟨Z1273,(R (R (R Z5259 u32 32) u96 96) u102 102),Z1273,Z1273⟩,⟨Z2143,Z6192,Z2143,Z2143⟩,⟨(R u113 Z2958 113),Z6979,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4008 u32 32) u96 96),Z7763,(R u15 Z620 15)⟩,⟨Z1473,(R Z5408 u86 86),Z1473,Z1473⟩,⟨Z2369,(R (R Z6612 u44 44) u108 108),Z2369,Z2369⟩,⟨Z3188,(R Z7117 u122 122),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,Z7263,(R u1 Z43 1)⟩,⟨(R u79 Z791 79),(R Z4781 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1837,(R (R Z5753 u102 102) u103 103),Z1837,Z1837⟩,⟨Z2594,(R Z6777 u68 68),Z2594,Z2594⟩⟩,⟨⟨Z272,Z3639,(R (R Z7481 u44 44) u108 108),Z272⟩,⟨Z1069,(R Z5031 u103 103),Z1069,Z1069⟩,⟨Z2038,(R Z5999 u68 68),Z2038,Z2038⟩,⟨Z2756,(R Z6879 u68 68),Z2756,Z2756⟩⟩,⟨⟨Z489,Z3794,Z7694,Z489⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5341 u32 32) u86 86) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2187 u122 122),(R (R Z6276 u44 44) u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3035 63),(R Z7000 u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z676,(R Z4158 u103 103),Z7792,Z676⟩,⟨Z1520,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1520,Z1520⟩,⟨(R Z2399 u102 102),Z6663,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3219,Z7149,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,Z7288,(R u65 Z127 65)⟩,⟨(R u90 Z904 90),(R (R Z4852 u32 32) u96 96),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1874,(R (R Z5791 u102 102) u103 103),Z1874,Z1874⟩,⟨(R u113 Z2636 113),(R (R (R Z6813 u44 44) u68 68) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3677,Z7608,(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 Z1092 24),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2074,Z6071,Z2074,Z2074⟩,⟨(R (R Z2800 u102 102) u120 120),Z6902,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z524 15),Z3831,(R Z7717 u122 122),(R u15 Z524 15)⟩,⟨Z1381,(R (R (R Z5367 u32 32) u86 86) u96 96),Z1381,Z1381⟩,⟨Z2315,Z6504,Z2315,Z2315⟩,⟨Z3082,(R (R Z7028 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨Z707,(R Z4311 u86 86),(R (R Z7823 u44 44) u108 108),Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5671,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2494,Z6696,Z2494,Z2494⟩,⟨(R u127 Z3249 127),(R Z7169 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3316 u96 96) u120 120),(R (R Z7222 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z732 15),(R (R Z4540 u32 32) u96 96),(R (R (R Z7848 u44 44) u108 108) u122 122),(R u15 Z732 15)⟩,⟨Z1770,(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2530 113),(R Z6735 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3550,(R (R (R Z7391 u44 44) u108 108) u122 122),(R u1 Z195 1)⟩,⟨Z980,(R Z4898 u120 120),Z980,Z980⟩,⟨Z1932,(R Z5824 u103 103),Z1932,Z1932⟩,⟨Z2687,(R Z6839 u68 68),Z2687,Z2687⟩⟩,⟨⟨(R u1 Z411 1),Z3721,Z7649,(R u1 Z411 1)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5198 u86 86),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2119,Z6144,Z2119,Z2119⟩,⟨(R u24 Z2878 24),Z6943,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z589 u44 44),Z3879,(R Z7747 u122 122),(R Z589 u44 44)⟩,⟨(R u90 Z1435 90),(R (R Z5390 u86 86) u103 103),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2356,Z6564,Z2356,Z2356⟩,⟨(R u127 Z3152 127),Z7079,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7247 u122 122),(R u65 Z30 65)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4622 u103 103),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1815,(R (R (R Z5740 u32 32) u96 96) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2547 49),(R Z6755 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3593,Z7450,(R u65 Z238 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z4980 u32 32) u96 96),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1978,(R Z5867 u120 120),Z1978,Z1978⟩,⟨(R u49 Z2718 49),(R Z6860 u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z459,Z3763,(R (R Z7678 u44 44) u108 108),Z459⟩,⟨(R u90 Z1315 90),(R (R Z5263 u32 32) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2153,Z6208,Z2153,Z2153⟩,⟨Z2977,Z6983,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z634 15),Z4034,(R Z7767 u122 122),(R u15 Z634 15)⟩,⟨Z1490,(R Z5413 u86 86),Z1490,Z1490⟩,⟨Z2378,Z6624,Z2378,Z2378⟩,⟨Z3196,Z7126,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,Z7270,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4790 u86 86) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1845,(R Z5759 u102 102),Z1845,Z1845⟩,⟨(R u49 Z2598 49),(R Z6785 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3647,(R Z7488 u122 122),(R Z294 u86 86)⟩,⟨(R u24 Z1079 24),(R Z5075 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2042,(R (R (R Z6012 u44 44) u68 68) u108 108),Z2042,Z2042⟩,⟨Z2765,Z6884,Z2765,Z2765⟩⟩,⟨⟨(R u90 Z497 90),Z3810,Z7698,(R u90 Z497 90)⟩,⟨Z1343,(R Z5345 u86 86),Z1343,Z1343⟩,⟨(R Z2214 u44 44),Z6320,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z7010,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z689,(R (R Z4210 u32 32) u96 96),Z7800,Z689⟩,⟨(R u90 Z1532 90),(R Z5623 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6675 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u122 122),(R (R Z7153 u44 44) u108 108),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨Z146,Z3495,Z7305,Z146⟩,⟨Z917,(R (R (R Z4856 u32 32) u96 96) u120 120),Z917,Z917⟩,⟨Z1892,(R (R Z5795 u102 102) u103 103),Z1892,Z1892⟩,⟨Z2653,(R Z6819 u68 68),Z2653,Z2653⟩⟩,⟨⟨(R u24 Z356 24),Z3684,(R (R Z7618 u44 44) u108 108),(R u24 Z356 24)⟩,⟨Z1096,(R (R Z5144 u32 32) u96 96),Z1096,Z1096⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z6084 u44 44) u108 108),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6909,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z543 79),Z3847,(R (R Z7725 u44 44) u108 108),(R u79 Z543 79)⟩,⟨(R Z1389 u95 95),(R (R (R Z5371 u32 32) u86 86) u96 96),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2327,(R (R Z6515 u44 44) u108 108),Z2327,Z2327⟩,⟨(R Z3096 u44 44),Z7032,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z712,(R Z4438 u103 103),Z7828,Z712⟩,⟨Z1723,Z5704,Z1723,Z1723⟩,⟨(R Z2503 u108 108),(R Z6713 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3254 127),Z7181,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3320,Z7229,(R u1 Z14 1)⟩,⟨(R u15 Z739 15),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1783,(R (R (R Z5727 u32 32) u96 96) u103 103),Z1783,Z1783⟩,⟨(R u113 Z2534 113),(R Z6739 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3557,(R (R Z7429 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z984,(R (R Z4910 u32 32) u96 96),Z984,Z984⟩,⟨Z1936,(R (R Z5832 u103 103) u120 120),Z1936,Z1936⟩,⟨(R Z2694 u120 120),(R (R (R Z6843 u44 44) u68 68) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u1 Z426 1),Z3739,(R (R Z7655 u44 44) u108 108),(R u1 Z426 1)⟩,⟨(R Z1257 u26 26),(R Z5202 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2130,(R (R Z6152 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R (R Z6966 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z603,Z3883,Z7752,Z603⟩,⟨Z1447,(R (R Z5395 u86 86) u103 103),Z1447,Z1447⟩,⟨Z2360,(R (R Z6584 u44 44) u108 108),Z2360,Z2360⟩,⟨(R u127 Z3163 127),Z7100,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z35,Z3378,(R (R Z7252 u44 44) u108 108),Z35⟩,⟨(R u15 Z762 15),(R Z4682 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2551 49),(R Z6760 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z251,Z3603,Z7459,Z251⟩,⟨Z1023,(R (R (R Z5004 u32 32) u96 96) u103 103),Z1023,Z1023⟩,⟨Z2030,(R Z5955 u68 68),Z2030,Z2030⟩,⟨(R u113 Z2732 113),(R Z6867 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z472,Z3769,(R Z7684 u122 122),Z472⟩,⟨(R u90 Z1320 90),(R (R Z5267 u32 32) u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2159 u44 44),(R (R Z6216 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2988 u26 26),Z6989,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4077 u32 32) u96 96),Z7774,(R u79 Z648 79)⟩,⟨(R Z1495 u95 95),(R (R Z5587 u32 32) u96 96),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2386,(R (R Z6636 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3200,Z7131,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,Z7276,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4796 u86 86) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1865 u108 108),(R (R Z5765 u103 103) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2621 113),(R Z6790 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3656,(R (R Z7583 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1083,(R Z5084 u86 86),Z1083,Z1083⟩,⟨Z2046,(R Z6024 u68 68),Z2046,Z2046⟩,⟨Z2772,Z6891,Z2772,Z2772⟩⟩,⟨⟨(R u90 Z501 90),Z3816,Z7703,(R u90 Z501 90)⟩,⟨Z1364,(R Z5350 u86 86),Z1364,Z1364⟩,⟨Z2235,Z6424,Z2235,Z2235⟩,⟨(R u127 Z3057 127),Z7014,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z694,(R (R (R Z4270 u32 32) u86 86) u96 96),(R (R Z7809 u44 44) u108 108),Z694⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z5655 u32 32) u96 96) u103 103),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6680 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),Z7159,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z156,Z3501,Z7344,Z156⟩,⟨(R u87 Z948 87),(R Z4865 u120 120),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1897,(R Z5802 u102 102),Z1897,Z1897⟩,⟨Z2658,(R Z6826 u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u24 Z369 24),Z3690,(R (R Z7625 u44 44) u108 108),(R u24 Z369 24)⟩,⟨(R u87 Z1171 87),(R Z5149 u103 103),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2084,Z6107,Z2084,Z2084⟩,⟨(R u63 Z2811 63),Z6913,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3858,Z7730,(R u79 Z551 79)⟩,⟨Z1394,(R Z5375 u86 86),Z1394,Z1394⟩,⟨Z2343,Z6527,Z2343,Z2343⟩,⟨(R (R Z3118 u108 108) u122 122),Z7043,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z717,(R Z4482 u103 103),(R Z7832 u122 122),Z717⟩,⟨Z1736,(R (R Z5710 u32 32) u96 96),Z1736,Z1736⟩,⟨(R u49 Z2510 49),(R Z6720 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),Z7190,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z7235,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R (R Z4548 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,(R (R (R Z5731 u32 32) u96 96) u103 103),Z1788,Z1788⟩,⟨(R u113 Z2538 113),(R Z6744 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z218,Z3572,Z7436,Z218⟩,⟨(R u24 Z989 24),(R (R (R Z4941 u32 32) u86 86) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1940,Z5843,Z1940,Z1940⟩,⟨(R Z2698 u120 120),(R (R Z6847 u68 68) u122 122),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3746,(R (R Z7662 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u90 Z1264 90),(R Z5207 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2135,Z6164,Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6973,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z3987 u86 86),(R (R Z7759 u44 44) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1465,(R Z5401 u86 86),Z1465,Z1465⟩,⟨Z2364,Z6604,Z2364,Z2364⟩,⟨Z3177,Z7108,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3408,(R Z7256 u122 122),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z4766,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1828,(R (R Z5749 u32 32) u96 96),Z1828,Z1828⟩,⟨(R u113 Z2573 113),(R Z6768 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z263,Z3632,(R (R Z7469 u44 44) u108 108),Z263⟩,⟨Z1048,(R (R Z5008 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2034,(R Z5980 u68 68),Z2034,Z2034⟩,⟨(R u113 Z2744 113),(R (R (R Z6874 u44 44) u68 68) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3787,Z7688,(R Z484 u26 26)⟩,⟨(R u90 Z1328 90),(R Z5304 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2180,Z6227,Z2180,Z2180⟩,⟨Z3018,(R (R Z6996 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4145 u32 32) u96 96),(R Z7781 u122 122),(R u79 Z659 79)⟩,⟨Z1500,(R (R Z5601 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2395 u102 102),(R (R Z6655 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3212,(R Z7136 u122 122),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R (R Z7284 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R Z886 u26 26),(R (R Z4838 u32 32) u96 96),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5783 u120 120),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2632 113),(R Z6808 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3670,Z7594,(R u15 Z315 15)⟩,⟨(R u24 Z1088 24),(R (R Z5127 u32 32) u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2050,Z6035,Z2050,Z2050⟩,⟨Z2776,(R (R Z6896 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z507,Z3826,(R (R Z7713 u44 44) u108 108),Z507⟩,⟨Z1370,(R (R (R Z5363 u32 32) u86 86) u96 96),Z1370,Z1370⟩,⟨(R Z2240 u108 108),Z6480,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,Z7019,Z3068,Z3068⟩⟩,⟨⟨Z702,(R (R Z4282 u86 86) u103 103),Z7813,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5660 u32 32) u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2476 u44 44),(R (R (R Z6687 u44 44) u108 108) u122 122),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3242 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z161,Z3519,Z7355,Z161⟩,⟨Z967,(R (R Z4873 u102 102) u120 120),Z967,Z967⟩,⟨(R Z1922 u102 102),(R (R Z5808 u102 102) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2666,(R Z6831 u68 68),Z2666,Z2666⟩⟩,⟨⟨Z394,Z3701,Z7636,Z394⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5160 u102 102),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2104,Z6119,Z2104,Z2104⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6920,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z562,Z3863,Z7734,Z562⟩,⟨Z1414,(R Z5381 u86 86),Z1414,Z1414⟩,⟨Z2348,Z6539,Z2348,Z2348⟩,⟨(R Z3122 u108 108),Z7055,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z721,(R (R (R Z4520 u32 32) u96 96) u102 102),(R (R (R Z7836 u44 44) u108 108) u122 122),Z721⟩,⟨Z1754,(R (R (R Z5714 u32 32) u96 96) u120 120),Z1754,Z1754⟩,⟨(R u49 Z2517 49),(R Z6724 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3266 63),Z7194,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3291 127),Z7218,(R u1 Z6 1)⟩,⟨(R u15 Z728 15),(R (R Z4537 u32 32) u96 96),(R (R (R Z7845 u44 44) u108 108) u122 122),(R u15 Z728 15)⟩,⟨Z1762,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1762,Z1762⟩,⟨(R u113 Z2527 113),(R Z6729 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z166,Z3545,(R (R Z7378 u44 44) u108 108),Z166⟩,⟨(R u24 Z975 24),(R Z4881 u103 103),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1929,(R (R Z5815 u102 102) u120 120),Z1929,Z1929⟩,⟨Z2681,(R Z6836 u68 68),Z2681,Z2681⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3716,Z7645,(R (R Z404 u68 68) u88 88)⟩,⟨(R u24 Z1201 24),Z5177,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2113,Z6136,Z2113,Z2113⟩,⟨(R u24 Z2874 24),Z6935,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z579,Z3874,(R (R Z7743 u44 44) u108 108),Z579⟩,⟨Z1429,(R (R (R Z5387 u86 86) u102 102) u120 120),Z1429,Z1429⟩,⟨Z2353,(R (R Z6552 u44 44) u108 108),Z2353,Z2353⟩,⟨(R u63 Z3128 63),Z7076,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R (R Z7243 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R Z4602 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1812 u103 103),(R (R Z5736 u32 32) u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2544 49),(R Z6752 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3579,Z7445,(R u65 Z232 65)⟩,⟨Z1011,(R (R Z4949 u86 86) u120 120),Z1011,Z1011⟩,⟨Z1947,(R Z5857 u120 120),Z1947,Z1947⟩,⟨(R u49 Z2706 49),(R Z6854 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3760,Z7671,(R u65 Z450 65)⟩,⟨Z1274,(R (R (R Z5260 u32 32) u96 96) u103 103),Z1274,Z1274⟩,⟨Z2144,Z6196,Z2144,Z2144⟩,⟨(R Z2961 u122 122),Z6980,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4014 u102 102),Z7764,(R u15 Z621 15)⟩,⟨Z1478,(R (R Z5409 u86 86) u120 120),Z1478,Z1478⟩,⟨Z2370,Z6615,Z2370,Z2370⟩,⟨Z3190,Z7121,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3418,Z7266,(R u1 Z44 1)⟩,⟨(R u79 Z793 79),(R Z4786 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1839 u44 44),(R Z5754 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2595 49),(R Z6781 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z273,Z3641,(R (R (R Z7482 u44 44) u108 108) u122 122),Z273⟩,⟨(R Z1074 u86 86),Z5040,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2039,(R Z6007 u68 68),Z2039,Z2039⟩,⟨Z2757,(R (R Z6880 u68 68) u122 122),Z2757,Z2757⟩⟩,⟨⟨(R u90 Z491 90),Z3797,Z7695,(R u90 Z491 90)⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z5342 u86 86),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6307,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u63 Z3036 63),(R (R Z7004 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z682,Z4162,Z7794,Z682⟩,⟨(R (R Z1523 u26 26) u32 32),(R (R Z5606 u32 32) u96 96),(R (R Z1523 u26 26) u32 32),(R (R Z1523 u26 26) u32 32)⟩,⟨(R Z2400 u102 102),Z6667,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3223,Z7150,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z7290,(R u65 Z128 65)⟩,⟨(R u90 Z905 90),(R (R Z4853 u32 32) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1875,(R (R Z5792 u102 102) u103 103),Z1875,Z1875⟩,⟨Z2645,(R Z6814 u68 68),Z2645,Z2645⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3680,Z7612,(R u87 (R u79 Z340 79) 87)⟩,⟨Z1093,(R (R (R Z5140 u32 32) u96 96) u103 103),Z1093,Z1093⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6076,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6905,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u15 Z530 15),Z3842,(R (R Z7718 u44 44) u108 108),(R u15 Z530 15)⟩,⟨Z1382,(R (R (R Z5368 u32 32) u86 86) u96 96),Z1382,Z1382⟩,⟨Z2318,Z6507,Z2318,Z2318⟩,⟨Z3086,(R (R Z7029 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z708,(R (R Z4426 u32 32) u96 96),(R (R Z7824 u44 44) u108 108),Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5677 u102 102) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2495,(R Z6700 u122 122),Z2495,Z2495⟩,⟨(R u127 Z3250 127),Z7170,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3317,Z7225,(R u1 Z10 1)⟩,⟨(R u15 Z734 15),(R (R (R Z4541 u32 32) u96 96) u120 120),(R Z7851 u122 122),(R u15 Z734 15)⟩,⟨Z1772,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1772,Z1772⟩,⟨(R u113 Z2531 113),(R Z6736 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3551,(R (R Z7418 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R u24 Z981 24),Z4899,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1933,(R (R Z5825 u103 103) u120 120),Z1933,Z1933⟩,⟨Z2688,(R Z6840 u68 68),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z414 1),Z3722,Z7650,(R u1 Z414 1)⟩,⟨(R (R u24 (R Z1207 u23 23) 24) u32 32),(R (R Z5199 u86 86) u102 102),(R (R u24 (R Z1207 u23 23) 24) u32 32),(R (R u24 (R Z1207 u23 23) 24) u32 32)⟩,⟨Z2121,Z6147,Z2121,Z2121⟩,⟨Z2880,Z6944,Z2880,Z2880⟩⟩,⟨⟨(R Z590 u44 44),Z3880,(R (R Z7749 u44 44) u108 108),(R Z590 u44 44)⟩,⟨(R u90 Z1436 90),(R (R Z5391 u86 86) u103 103),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2357,(R Z6568 u122 122),Z2357,Z2357⟩,⟨(R u127 Z3153 127),Z7097,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3365,Z7248,(R u65 Z31 65)⟩,⟨Z758,(R Z4626 u103 103),Z758,Z758⟩,⟨(R Z1817 u103 103),(R (R Z5741 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2548 49),(R Z6756 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3595,Z7451,(R u65 Z239 65)⟩,⟨(R Z1020 u68 68),(R (R Z4991 u32 32) u96 96),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z1998,(R Z5869 u120 120),Z1998,Z1998⟩,⟨(R u49 Z2719 49),(R Z6861 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z460,Z3764,(R (R Z7679 u44 44) u108 108),Z460⟩,⟨(R u90 Z1316 90),(R (R Z5264 u32 32) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2154,Z6211,Z2154,Z2154⟩,⟨Z2979,Z6984,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z645 79),(R Z4038 u120 120),(R Z7768 u122 122),(R u79 Z645 79)⟩,⟨Z1491,(R Z5414 u86 86),Z1491,Z1491⟩,⟨Z2380,(R Z6628 u122 122),Z2380,Z2380⟩,⟨Z3197,(R Z7127 u122 122),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3437,(R Z7271 u122 122),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4791 u86 86) u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1847,(R Z5760 u102 102),Z1847,Z1847⟩,⟨(R u49 Z2607 49),(R Z6786 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3649,(R (R Z7573 u44 44) u108 108),(R Z295 u102 102)⟩,⟨(R u24 Z1080 24),(R (R (R Z5077 u32 32) u86 86) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2043,(R Z6015 u68 68),Z2043,Z2043⟩,⟨Z2767,Z6886,Z2767,Z2767⟩⟩,⟨⟨Z498,Z3811,Z7699,Z498⟩,⟨Z1356,(R Z5346 u86 86),Z1356,Z1356⟩,⟨Z2229,(R (R Z6331 u44 44) u108 108),Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z690,(R (R Z4212 u32 32) u96 96),Z7801,Z690⟩,⟨(R u90 Z1533 90),Z5643,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6676 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3227,Z7154,Z3227,Z3227⟩⟩⟩,⟨⟨⟨Z147,Z3496,Z7332,Z147⟩,⟨Z937,(R (R Z4857 u32 32) u96 96),Z937,Z937⟩,⟨Z1893,(R Z5797 u102 102),Z1893,Z1893⟩,⟨Z2654,(R Z6821 u68 68),Z2654,Z2654⟩⟩,⟨⟨(R u24 Z359 24),Z3686,Z7620,(R u24 Z359 24)⟩,⟨Z1101,(R (R (R Z5145 u32 32) u96 96) u120 120),Z1101,Z1101⟩,⟨(R (R Z2081 u103 103) u120 120),Z6091,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6910,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z544 79),Z3848,(R (R (R Z7726 u44 44) u108 108) u122 122),(R u79 Z544 79)⟩,⟨(R Z1390 u95 95),(R (R (R Z5372 u32 32) u86 86) u96 96),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2329,(R (R Z6516 u44 44) u108 108),Z2329,Z2329⟩,⟨(R Z3097 u44 44),Z7034,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z714,Z4442,(R Z7829 u122 122),Z714⟩,⟨Z1733,(R Z5706 u120 120),Z1733,Z1733⟩,⟨Z2504,(R Z6714 u68 68),Z2504,Z2504⟩,⟨(R u127 Z3255 127),(R (R Z7183 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3322,Z7230,(R u1 Z18 1)⟩,⟨(R u15 Z741 15),(R (R Z4545 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1785,(R (R (R Z5728 u32 32) u96 96) u103 103),Z1785,Z1785⟩,⟨(R u113 Z2535 113),(R Z6740 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3559,Z7431,(R u1 Z211 1)⟩,⟨Z986,(R Z4921 u86 86),Z986,Z986⟩,⟨Z1937,(R Z5833 u103 103),Z1937,Z1937⟩,⟨(R Z2695 u120 120),(R Z6844 u68 68),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z429,Z3741,Z7657,Z429⟩,⟨(R Z1259 u26 26),(R Z5204 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2131,Z6155,Z2131,Z2131⟩,⟨(R u49 Z2921 49),Z6969,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z612 u68 68),Z3884,(R (R Z7754 u44 44) u108 108),(R Z612 u68 68)⟩,⟨Z1452,(R (R Z5396 u86 86) u103 103),Z1452,Z1452⟩,⟨Z2361,Z6588,Z2361,Z2361⟩,⟨(R u127 Z3164 127),Z7101,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,Z7253,(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R Z4735 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,(R (R Z5745 u32 32) u96 96),Z1822,Z1822⟩,⟨(R u113 Z2568 113),(R Z6761 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z256,Z3604,Z7462,Z256⟩,⟨(R Z1044 u23 23),(R (R Z5005 u32 32) u96 96),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2031,(R Z5959 u68 68),Z2031,Z2031⟩,⟨(R u113 Z2733 113),(R (R (R Z6869 u44 44) u68 68) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3771,Z7685,(R Z480 u26 26)⟩,⟨(R u90 Z1322 90),(R Z5274 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2167,Z6219,Z2167,Z2167⟩,⟨(R Z2989 u26 26),Z6990,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4078 u32 32) u96 96),(R (R Z7777 u44 44) u108 108),(R u79 Z656 79)⟩,⟨(R Z1496 u95 95),(R (R Z5598 u32 32) u96 96),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2387,Z6640,Z2387,Z2387⟩,⟨Z3201,(R (R Z7132 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3455,(R Z7277 u122 122),(R Z87 u68 68)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4797 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5766 u103 103),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2622 113),(R Z6791 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3661,Z7585,(R (R Z299 u86 86) u102 102)⟩,⟨Z1085,(R (R Z5085 u86 86) u120 120),Z1085,Z1085⟩,⟨Z2047,(R (R Z6028 u68 68) u122 122),Z2047,Z2047⟩,⟨Z2773,Z6892,Z2773,Z2773⟩⟩,⟨⟨(R u90 Z502 90),Z3817,(R (R Z7707 u44 44) u108 108),(R u90 Z502 90)⟩,⟨Z1366,(R (R (R Z5352 u32 32) u86 86) u96 96),Z1366,Z1366⟩,⟨(R Z2236 u108 108),(R (R Z6432 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R Z7015 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z695,(R (R (R Z4271 u32 32) u86 86) u96 96),(R (R Z7810 u44 44) u108 108),Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5656 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6683 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7162 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z158,Z3503,(R (R Z7348 u44 44) u108 108),Z158⟩,⟨(R u87 Z949 87),(R (R Z4868 u102 102) u103 103),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z5803 u102 102),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2661,(R Z6827 u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u24 Z372 24),Z3691,(R (R (R Z7626 u44 44) u108 108) u122 122),(R u24 Z372 24)⟩,⟨(R u87 Z1174 87),(R Z5154 u120 120),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2086,Z6108,Z2086,Z2086⟩,⟨(R u63 Z2814 63),Z6914,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3859,(R Z7731 u122 122),(R u79 Z555 79)⟩,⟨Z1402,(R Z5378 u86 86),Z1402,Z1402⟩,⟨Z2344,Z6528,Z2344,Z2344⟩,⟨(R Z3119 u122 122),(R (R Z7048 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z718,Z4490,(R (R Z7833 u44 44) u108 108),Z718⟩,⟨Z1737,(R (R Z5711 u32 32) u96 96),Z1737,Z1737⟩,⟨(R u49 Z2511 49),(R Z6721 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7191,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,Z7236,(R u65 Z22 65)⟩,⟨(R u79 Z746 79),(R (R Z4552 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1789,(R (R Z5732 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2540 113),(R Z6745 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3574,Z7437,(R u65 Z221 65)⟩,⟨Z990,(R Z4942 u86 86),Z990,Z990⟩,⟨Z1941,Z5845,Z1941,Z1941⟩,⟨(R Z2699 u120 120),(R Z6848 u68 68),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3749,Z7665,(R u65 Z441 65)⟩,⟨(R u90 Z1265 90),(R (R Z5236 u32 32) u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2136,(R Z6168 u122 122),Z2136,Z2136⟩,⟨(R u113 Z2953 113),Z6974,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z4005 u32 32) u96 96),(R (R Z7760 u44 44) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1466,(R Z5402 u86 86),Z1466,Z1466⟩,⟨Z2365,Z6607,Z2365,Z2365⟩,⟨Z3182,(R (R Z7113 u44 44) u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z7258,(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R Z4768 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1830,(R (R (R Z5750 u32 32) u96 96) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2574 113),(R Z6769 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z267,Z3633,Z7471,Z267⟩,⟨(R u87 Z1063 87),(R (R (R Z5009 u32 32) u96 96) u120 120),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2035,(R Z5985 u68 68),Z2035,Z2035⟩,⟨(R u113 Z2745 113),(R (R (R Z6875 u44 44) u68 68) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3791,Z7689,(R Z485 u26 26)⟩,⟨(R u90 Z1331 90),(R Z5307 u120 120),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6228,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3024 63),Z6997,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4147 u32 32) u96 96),(R (R Z7788 u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1508,(R (R Z5602 u32 32) u96 96),Z1508,Z1508⟩,⟨(R Z2396 u102 102),(R (R Z6656 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3213,(R (R Z7140 u44 44) u108 108),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3463,(R (R Z7285 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z887,(R (R Z4849 u32 32) u96 96),Z887,Z887⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5787 u120 120),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2633 113),(R Z6810 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3671,(R (R Z7600 u44 44) u108 108),(R u15 Z318 15)⟩,⟨(R u24 Z1089 24),Z5128,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2051,Z6043,Z2051,Z2051⟩,⟨Z2777,Z6898,Z2777,Z2777⟩⟩,⟨⟨Z512,Z3828,Z7714,Z512⟩,⟨Z1371,(R (R (R (R Z5364 u32 32) u86 86) u96 96) u102 102),Z1371,Z1371⟩,⟨Z2241,Z6488,Z2241,Z2241⟩,⟨Z3071,Z7020,Z3071,Z3071⟩⟩,⟨⟨Z704,(R (R Z4284 u86 86) u103 103),Z7815,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5661 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2477 u44 44),(R (R (R Z6688 u44 44) u108 108) u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3244 63),(R (R (R Z7166 u44 44) u108 108) u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z162,Z3521,(R (R Z7357 u44 44) u108 108),Z162⟩,⟨Z970,(R Z4876 u103 103),Z970,Z970⟩,⟨Z1925,(R Z5810 u102 102),Z1925,Z1925⟩,⟨Z2667,(R Z6832 u68 68),Z2667,Z2667⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3703,(R (R Z7638 u44 44) u108 108),(R (R Z400 u68 68) u88 88)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5161 u102 102),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2107,Z6120,Z2107,Z2107⟩,⟨Z2860,Z6921,Z2860,Z2860⟩⟩,⟨⟨Z565,Z3864,(R (R Z7736 u44 44) u108 108),Z565⟩,⟨(R u90 Z1422 90),(R (R (R Z5382 u86 86) u102 102) u103 103),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2349,Z6540,Z2349,Z2349⟩,⟨(R (R Z3123 u108 108) u122 122),Z7069,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z722,(R (R (R Z4524 u32 32) u96 96) u103 103),(R Z7839 u122 122),Z722⟩,⟨Z1758,(R (R Z5715 u32 32) u96 96),Z1758,Z1758⟩,⟨(R u49 Z2518 49),(R Z6725 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z7195,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37465 ok37465)
