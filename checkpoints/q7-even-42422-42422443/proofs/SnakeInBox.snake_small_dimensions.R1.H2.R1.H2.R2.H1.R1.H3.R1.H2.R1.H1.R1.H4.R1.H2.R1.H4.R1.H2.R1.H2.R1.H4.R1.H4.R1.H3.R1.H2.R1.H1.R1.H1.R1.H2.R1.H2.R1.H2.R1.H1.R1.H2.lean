import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s19545 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 116557896908816) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 1135026961187029068) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135158341) (lf 13288505414) (lf 64327135158341) (lf 64327135158341)) (lf 68727329366077)) (node (node (lf 9597722763) (lf 6715371533333206204444) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299827) (lf 111057050353712) (lf 64325524299827) (lf 64325524299827)) (lf 53332555767885) (lf 3326251)) (node (node (lf 10403094675) (lf 837761894768394280) (lf 10403094675) (lf 10403094675)) (node (lf 614467) (lf 882780301540491272) (lf 614467) (lf 614467)) (lf 1892455) (lf 3195235)) (node (node (lf 103914386186389) (lf 119852807847988) (lf 103914386186389) (lf 103914386186389)) (node (lf 100949364644900102929465358) (lf 7748542319452104507412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8855513644349823500462) (lf 548916))) (node (node (node (lf 1597587) (lf 9298167898639304491024) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 9298239994716249522262) (lf 1400875) (lf 1400875)) (node (lf 990909030104334484) (lf 15570206824) (lf 990909030104334484) (lf 990909030104334484)) (lf 2056431)) (node (node (lf 86321394720901) (lf 1080949679992504348) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617327796375) (lf 1062958370959122502) (lf 100617327796375) (lf 100617327796375)) (lf 139103322218709) (lf 3506491)) (node (node (lf 83418980732527781374738436) (lf 1080956277062467624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1026937276495052932) (lf 107761535320076) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13282160193960349040680) (lf 3506545)) (node (node (lf 221199) (lf 954863182198439990) (lf 221199) (lf 221199)) (node (lf 53331750412365) (lf 129753513033766) (lf 53331750412365) (lf 53331750412365)) (lf 132507124957392) (lf 16107462768))) (node (node (node (lf 1543577607) (lf 1134999473395925016) (lf 1543577607) (lf 1543577607)) (node (lf 15839232170) (lf 1044912086343999500) (lf 15839232170) (lf 15839232170)) (node (lf 5839167513) (lf 1062960569982206000) (lf 5839167513) (lf 5839167513)) (lf 3211529)) (node (node (lf 11745222791) (lf 954848888547278876) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550600218) (lf 7674476113383164837896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 106390194929471084095471648) (lf 3244363)) (node (node (lf 14429905047) (lf 102266258800686) (lf 14429905047) (lf 14429905047)) (node (lf 99740291179273090748661770) (lf 8707745985290935238668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906726059) (lf 3383707)) (node (node (lf 6509830173) (lf 8265105217603160948794) (lf 6509830173) (lf 6509830173)) (node (lf 132506252353681) (lf 14093533232) (lf 132506252353681) (lf 132506252353681)) (lf 2023543) (lf 1008885487810838544))) (node (node (node (lf 13745036271621) (lf 15033171992) (lf 13745036271621) (lf 13745036271621)) (node (lf 62125695688745) (lf 13288333382) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510733373595) (lf 7453376426261984362564) (lf 121510733373595) (lf 121510733373595)) (lf 3391773)) (node (node (lf 114908697059465) (lf 95668786282536) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091067) (lf 120955406614536) (lf 16980091067) (lf 16980091067)) (lf 1925283) (lf 3342675)) (node (node (lf 14698373275) (lf 8265123225404600696878) (lf 14698373275) (lf 14698373275)) (node (lf 59929625469003) (lf 111060607123476) (lf 59929625469003) (lf 59929625469003)) (lf 16980484325) (lf 131952334995480)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (node (lf 133605361361107) (lf 114361557975096) (lf 133605361361107) (lf 133605361361107)) (lf 1900728) (lf 783705503489703952)))) (node (node (node (node (lf 1138821) (lf 131951059927056) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 8043744299713359953998) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852499029) (lf 129755928952906) (lf 7852499029) (lf 7852499029)) (lf 114852675792886373586534460)) (node (node (lf 11476787339) (lf 8264898035527627112476) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299797) (lf 828760194346844210) (lf 64325524299797) (lf 64325524299797)) (lf 53332555702301) (lf 3162419)) (node (node (lf 14161207443) (lf 11274911784) (lf 14161207443) (lf 14161207443)) (node (lf 1663171) (lf 8707800026287440527368) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 3342691)) (node (node (lf 88521223348365) (lf 1080980466318344244) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912858300559) (lf 990873289667346452) (lf 114912858300559) (lf 114912858300559)) (lf 62129722499121) (lf 1080966176089964602))) (node (node (node (lf 1409359877) (lf 837755296490422296) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 9127583752) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120960574849172) (lf 8707745999584586399782) (lf 120960574849172) (lf 120960574849172)) (lf 137455464202462)) (node (node (lf 702640716170477700) (lf 102265050841116) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1107986125593821334) (lf 1062960569982378058) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1135028616763703452) (lf 3178821)) (node (node (lf 954848892909928580) (lf 8265096200508301541416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12027664488512300269574) (lf 115458116829196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15638257833) (lf 3309941)) (node (node (lf 1319063) (lf 8855401025763917086774) (lf 1319063) (lf 1319063)) (node (lf 53331750412305) (lf 101166478721066) (lf 53331750412305) (lf 53331750412305)) (lf 7718199347) (lf 131952334995532))) (node (node (node (lf 9597689991) (lf 5100699672) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 14966489108) (lf 1433647) (lf 1433647)) (node (lf 1549291054145634328) (lf 120954064437296) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3375377)) (node (node (lf 26939175854093) (lf 1134992876326453276) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001394393259) (lf 666607514862911496) (lf 138001394393259) (lf 138001394393259)) (lf 106994141370981130044981282) (lf 3359055)) (node (node (lf 3825410069) (lf 116559910174766) (lf 3825410069) (lf 3825410069)) (node (lf 120410416439435) (lf 8707773006888699510796) (lf 120410416439435) (lf 120410416439435)) (lf 16846250155) (lf 837759150552727568)) (node (node (lf 10805813393) (lf 14227767372) (lf 10805813393) (lf 10805813393)) (node (lf 1080987069898670224) (lf 950320) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023655) (lf 702640711807500304))) (node (node (node (lf 9740061028098481635332) (lf 116553870311448) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 13959422032) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 8117504248913009967172) (lf 138003407790235) (lf 138003407790235)) (lf 3522845)) (node (node (lf 114909770817673) (lf 92364077432872) (lf 114909770817673) (lf 114909770817673)) (node (lf 2072765) (lf 747672308155727880) (lf 2072765) (lf 2072765)) (lf 8929278100447367282850) (lf 3359067)) (node (node (lf 51129505521685) (lf 12482723892) (lf 51129505521685) (lf 51129505521685)) (node (lf 59928820162629) (lf 9933062164) (lf 59928820162629) (lf 59928820162629)) (lf 7584210991) (lf 92369915904040)) (node (node (lf 56628540137479) (lf 123159932829786) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605092909203) (lf 114361826410556) (lf 133605092909203) (lf 133605092909203)) (lf 8255135803) (lf 79169937899536)))) (node (node (node (node (lf 1138823) (lf 1080943082922934288) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 8855401042256591503444) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327672045637) (lf 129756331606096) (lf 64327672045637) (lf 64327672045637)) (lf 139105000063196)) (node (node (lf 13624500363) (lf 7822203199355556839452) (lf 13624500363) (lf 13624500363)) (node (lf 93694038668630720082395158) (lf 1004417079266902084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 68725718556701) (lf 3424565)) (node (node (lf 1220629) (lf 119858042454056) (lf 1220629) (lf 1220629)) (node (lf 11953868503918561476612) (lf 7674512144379207122956) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16040911047) (lf 3309929)) (node (node (lf 103914386137229) (lf 837769591349788726) (lf 103914386137229) (lf 103914386137229)) (node (lf 113813078204559) (lf 101166210285606) (lf 113813078204559) (lf 113813078204559)) (lf 111225898279995991730552880) (lf 14227767331))) (node (node (node (lf 4630683653) (lf 1134992876326060056) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 1044909887320743944) (lf 15772016811) (lf 15772016811)) (node (lf 118211661586583) (lf 909834881834975280) (lf 118211661586583) (lf 118211661586583)) (lf 3162371)) (node (node (lf 5301739535) (lf 10469605404) (lf 5301739535) (lf 5301739535)) (node (lf 31339772715033) (lf 1062972121565462608) (lf 31339772715033) (lf 31339772715033)) (lf 778331) (lf 3293509)) (node (node (lf 1237015) (lf 8265123222106065813544) (lf 1237015) (lf 1237015)) (node (lf 1035945575865442498) (lf 882782497342357516) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1080992019110461608) (lf 3219847)) (node (node (lf 1269903) (lf 131953878499386) (lf 1269903) (lf 1269903)) (node (lf 62127843418129) (lf 11409457194) (lf 62127843418129) (lf 62127843418129)) (lf 16846315699) (lf 1008923975214694486))) (node (node (node (lf 11208351879) (lf 1080963973643681816) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 14966636582) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 936846586813218866) (lf 51133398278219) (lf 51133398278219)) (lf 3195157)) (node (node (lf 44533509398541) (lf 9298113862040845713436) (lf 44533509398541) (lf 44533509398541)) (node (lf 1126003273486385306) (lf 97865662087176) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1876163) (lf 3211601)) (node (node (lf 1946378259) (lf 954858784151928878) (lf 1946378259) (lf 1946378259)) (node (lf 1053962173196812426) (lf 91269397528596) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 62129722712141) (lf 1008895936393117712)) (node (node (lf 15100813457) (lf 16107044940) (lf 15100813457) (lf 15100813457)) (node (lf 50033618231379) (lf 111062620389426) (lf 50033618231379) (lf 50033618231379)) (lf 16577880247) (lf 756683905725431824))) (node (node (node (lf 92368171745412) (lf 1008919572671741976) (lf 92368171745412) (lf 92368171745412)) (node (lf 92487031319405306755432466) (lf 14967079004) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956382669815962) (lf 990899677946413124) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473695)) (node (node (lf 936836693155233932) (lf 1134999473396023336) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 516143) (lf 990866690986606600) (lf 516143) (lf 516143)) (lf 7047258181) (lf 3318163)) (node (node (lf 51131384569869) (lf 13825065012) (lf 51131384569869) (lf 51131384569869)) (node (lf 59928820162573) (lf 990873288056373268) (lf 59928820162573) (lf 59928820162573)) (lf 16175194343) (lf 11274838056)) (node (node (lf 127005875298439) (lf 138554572243056) (lf 127005875298439) (lf 127005875298439)) (node (lf 8929206032956583854226) (lf 114362363281476) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16980598971) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 9298113855443775946768) (lf 1204363) (lf 1204363)) (node (lf 128105521160329) (lf 8855419057754612645974) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330785989) (lf 14093811794) (lf 121510330785989) (lf 121510330785989)) (lf 1056863)) (node (node (lf 9887797105876965343236) (lf 85767007666204) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957911) (lf 909835982755938374) (lf 101717107957911) (lf 101717107957911)) (lf 139103322218715) (lf 3522871)) (node (node (lf 29139004497941) (lf 927833887450169384) (lf 29139004497941) (lf 29139004497941)) (node (lf 125908377182341) (lf 9395634188) (lf 125908377182341) (lf 125908377182341)) (lf 15503777959) (lf 3260781)) (node (node (lf 8117288054694580748428) (lf 117659958689846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8781650092566125297806) (lf 111061815083046) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507057856721) (lf 14362894422))) (node (node (node (lf 10000375941) (lf 92364077334552) (lf 10000375941) (lf 10000375941)) (node (lf 15906349227) (lf 1004410478438940684) (lf 15906349227) (lf 15906349227)) (node (lf 1108007568553951382) (lf 107759924707376) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293443)) (node (node (lf 11745239183) (lf 119857237147676) (lf 11745239183) (lf 11745239183)) (node (lf 12416639145) (lf 1062970465587028060) (lf 12416639145) (lf 12416639145)) (lf 1827035) (lf 3260743)) (node (node (lf 12282159251) (lf 954858784151732270) (lf 12282159251) (lf 12282159251)) (node (lf 8486466157489704943750) (lf 1062926485121531916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7181262891) (lf 3441021)) (node (node (lf 999887088542466190) (lf 1080966172667117626) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12396716473473078771728) (lf 13153894448) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 68727329169461) (lf 79168327057424))) (node (node (node (lf 13356032135) (lf 622616) (lf 13356032135) (lf 13356032135)) (node (lf 130853629149326) (lf 12617244732) (lf 130853629149326) (lf 130853629149326)) (node (lf 121510733439179) (lf 7674755365147364638780) (lf 121510733439179) (lf 121510733439179)) (lf 3408153)) (node (node (lf 82209907429036952849072136) (lf 9298140883638609985564) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 68723570860085) (lf 108860778528776) (lf 68723570860085) (lf 68723570860085)) (lf 1892547) (lf 3195219)) (node (node (lf 3959644179) (lf 1135002771931103278) (lf 3959644179) (lf 3959644179)) (node (lf 44535388921869) (lf 101165002326036) (lf 44535388921869) (lf 44535388921869)) (lf 16175177963) (lf 548888)) (node (node (lf 417827) (lf 117661971955796) (lf 417827) (lf 417827)) (node (lf 102158438020455122562727954) (lf 11946328114) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577798329) (lf 7600815242275805528080))) (node (node (node (lf 2885787659) (lf 1080983764853276696) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 950367) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555816989) (lf 990907374527807570) (lf 53332555816989) (lf 53332555816989)) (lf 3506473)) (node (node (lf 3422724115) (lf 7822239234749645635624) (lf 3422724115) (lf 3422724115)) (node (lf 1540256) (lf 7674647250169005228040) (lf 1540256) (lf 1540256)) (lf 15906709733) (lf 3473761)) (node (node (lf 85837127663781805736280076) (lf 15033172020) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59929625468941) (lf 7674692292762348781588) (lf 59929625468941) (lf 59929625468941)) (lf 16040943791) (lf 11678277678)) (node (node (lf 8486322021408760414342) (lf 981902372551442508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5704933445) (lf 13154287684) (lf 5704933445) (lf 5704933445)) (lf 16846250171) (lf 837748700628860944))))) (node (node (node (node (node (lf 286739) (lf 117657408552976) (lf 286739) (lf 286739)) (node (lf 57727649128487) (lf 1080987063388209228) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734814781461) (lf 114362765934666) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792889672658288700)) (node (node (lf 10403029131) (lf 92369446043676) (lf 10403029131) (lf 10403029131)) (node (lf 64324987412501) (lf 115455096930352) (lf 64324987412501) (lf 64324987412501)) (lf 68725987057749) (lf 3359023)) (node (node (lf 12013707411) (lf 7822257249148155150376) (lf 12013707411) (lf 12013707411)) (node (lf 680003) (lf 7674755336560062316552) (lf 680003) (lf 680003)) (lf 7047274567) (lf 3228003)) (node (node (lf 103914386186381) (lf 123151745384500) (lf 103914386186381) (lf 103914386186381)) (node (lf 100949364644900102929432590) (lf 8117504222524730900500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1974385) (lf 116553870237748))) (node (node (node (lf 7158066364012550996100) (lf 756690501989793816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 8855446081551400173658) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120960574963860) (lf 15838642284) (lf 120960574963860) (lf 120960574963860)) (lf 2023663)) (node (node (lf 9731940485) (lf 1134992876326256668) (lf 9731940485) (lf 9731940485)) (node (lf 1107986675685277862) (lf 936859779543466058) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 123709890928797) (lf 3522875)) (node (node (lf 83418980840614172431630340) (lf 1134999473396219944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 56630151012359) (lf 108861046964236) (lf 56630151012359) (lf 56630151012359)) (lf 1621353597059760168) (lf 3539313)) (node (node (lf 188431) (lf 1008906378532192310) (lf 188431) (lf 188431)) (node (lf 62127843434573) (lf 11141021734) (lf 62127843434573) (lf 62127843434573)) (lf 132506990739664) (lf 16107724912))) (node (node (node (lf 2617319431) (lf 11677319192) (lf 2617319431) (lf 2617319431)) (node (lf 15839084684) (lf 1062926485121916940) (lf 15839084684) (lf 15839084684)) (node (lf 6510272537) (lf 990906273405468720) (lf 6510272537) (lf 6510272537)) (lf 3293449)) (node (node (lf 13892706439) (lf 981870486714155036) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648939) (lf 8117197971152999383048) (lf 103916399648939) (lf 103916399648939)) (lf 123709958095008) (lf 3260747)) (node (node (lf 963870385950048390) (lf 837765193303277614) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99740291233316286277107722) (lf 7453376395475658784780) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16040943819) (lf 3539327)) (node (node (lf 2214797329) (lf 8855401027962940342330) (lf 2214797329) (lf 2214797329)) (node (lf 131956429430990) (lf 14764703792) (lf 131956429430990) (lf 131956429430990)) (lf 7986798647) (lf 6198808649475800924176))) (node (node (node (lf 22541666230281) (lf 16107044888) (lf 22541666230281) (lf 22541666230281)) (node (lf 62125695688721) (lf 14966898758) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003542139035) (lf 7748542345840383574084) (lf 138003542139035) (lf 138003542139035)) (lf 3440925)) (node (node (lf 88520417976457) (lf 783718699239850024) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685107357) (lf 127552476479496) (lf 12685107357) (lf 12685107357)) (lf 1990851) (lf 3178841)) (node (node (lf 8043618171440365453450) (lf 12214255668) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 51132458688525) (lf 114359142055956) (lf 51132458688525) (lf 51132458688525)) (lf 1135039063399416036) (lf 756694358065217564)) (node (node (lf 30239724216359) (lf 123159664394326) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410819158163) (lf 127555697705016) (lf 120410819158163) (lf 120410819158163)) (lf 2056315) (lf 95667175669776)))) (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (node (lf 31339370061833) (lf 8855401038958056620110) (lf 31339370061833) (lf 31339370061833)) (node (lf 7852433477) (lf 13556940874) (lf 7852433477) (lf 7852433477)) (lf 139105067180253)) (node (node (lf 13624270987) (lf 783712100559470620) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950966136882) (lf 909834883244310596) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 68725987057693) (lf 3227955)) (node (node (lf 12013756563) (lf 113260972589096) (lf 12013756563) (lf 12013756563)) (node (lf 1728707) (lf 945830696323792904) (lf 1728707) (lf 1728707)) (lf 16577798375) (lf 3178857)) (node (node (lf 103914654638229) (lf 1135023662652096564) (lf 103914654638229) (lf 103914654638229)) (node (lf 131405666967751) (lf 93469628776486) (lf 131405666967751) (lf 131405666967751)) (lf 62129454063665) (lf 1335372))) (node (node (node (lf 4630585349) (lf 10469212184) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 14966390792) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761367) (lf 7674755353052736733222) (lf 1761367) (lf 1761367)) (lf 8658067569)) (node (node (lf 1171471) (lf 837755297698627612) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 1062972121162809418) (lf 1515577) (lf 1515577)) (lf 1135030266232471708) (lf 3195205)) (node (node (lf 116558702747794) (lf 9298113868637915480104) (lf 116558702747794) (lf 116558702747794)) (node (lf 12027736546106338197510) (lf 127552744914956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175145189) (lf 3252619)) (node (node (lf 1319055) (lf 12482871354) (lf 1319055) (lf 1319055)) (node (lf 62127843434513) (lf 108863060230186) (lf 62127843434513) (lf 62127843434513)) (lf 16577880275) (lf 1008919577168183374))) (node (node (node (lf 10134560903) (lf 131948911951896) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 828743701672427540) (lf 26941189349415) (lf 26941189349415)) (node (lf 1549291054145634328) (lf 7674674294856513683506) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3457297)) (node (node (lf 26939175854089) (lf 7896134290838605381660) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816351084699) (lf 91268592222216) (lf 102816351084699) (lf 102816351084699)) (lf 1892581) (lf 3408207)) (node (node (lf 3825410057) (lf 123156980039726) (lf 3825410057) (lf 3825410057)) (node (lf 1053962173398212802) (lf 909804098328018956) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 15772246187) (lf 10939924496)) (node (node (lf 1319069) (lf 14362001484) (lf 1319069) (lf 1319069)) (node (lf 1080987069898670224) (lf 103366038880306) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023639) (lf 7822122127965194256400))) (node (node (node (lf 756683911430455428) (lf 123151745384472) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32439284441139) (lf 14093639762) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 8117513256112264724548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3359007)) (node (node (lf 720655664502898824) (lf 954855485616848936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16980091037) (lf 801715503818473480) (lf 16980091037) (lf 16980091037)) (lf 1876069) (lf 3391835)) (node (node (lf 33537050976269) (lf 102259682132020) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535388872717) (lf 747678905225494548) (lf 44535388872717) (lf 44535388872717)) (lf 7449927727) (lf 837761900606865448)) (node (node (lf 88859811120682653817520134) (lf 138553095848026) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8929206034056162730178) (lf 120958896275516) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16980599027) (lf 954842291477315600)))) (node (node (node (node (lf 1204359) (lf 1134986279256686608) (lf 1204359) (lf 1204359)) (node (lf 10920940896786848227366) (lf 8855446078252865290324) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 51132995510293) (lf 13959594064) (lf 51132995510293) (lf 51132995510293)) (lf 139105000063164)) (node (node (lf 1155085) (lf 819740897712701468) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 945863680263340100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 68725718491165) (lf 3408183)) (node (node (lf 15944596496403) (lf 123156577386536) (lf 15944596496403) (lf 15944596496403)) (node (lf 11953940561512599404548) (lf 8559955859918876213260) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040911015) (lf 3342697)) (node (node (lf 121506572181645) (lf 7822257256844736544822) (lf 121506572181645) (lf 121506572181645)) (node (lf 131405532717199) (lf 103365233573926) (lf 131405532717199) (lf 131405532717199)) (lf 132507192107241) (lf 14228414548))) (node (node (node (lf 9463472261) (lf 92362466721816) (lf 9463472261) (lf 9463472261)) (node (lf 15771984011) (lf 1062924286098661384) (lf 15771984011) (lf 15771984011)) (node (lf 135804116066455) (lf 936856480001851440) (lf 135804116066455) (lf 135804116066455)) (lf 3187075)) (node (node (lf 5301985295) (lf 113260167282716) (lf 5301985295) (lf 5301985295)) (node (lf 31339638497305) (lf 1044950569250971730) (lf 31339638497305) (lf 31339638497305)) (lf 778327) (lf 3342661)) (node (node (lf 3691192343) (lf 9298167911833444024360) (lf 3691192343) (lf 3691192343)) (node (lf 963883583311200390) (lf 909804095509233676) (lf 963883583311200390) (lf 963883583311200390)) (lf 1925227) (lf 3375485)) (node (node (lf 1826971) (lf 138550948364346) (lf 1826971) (lf 1826971)) (node (lf 62128917192721) (lf 11945787440) (lf 62128917192721) (lf 62128917192721)) (lf 16309182643) (lf 1008923977362178134))) (node (node (node (lf 13355835527) (lf 12482723864) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 11409285162) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626206978123) (lf 7453367414664683094076) (lf 67626206978123) (lf 67626206978123)) (lf 3293461)) (node (node (lf 44533509398537) (lf 8043744272225569259548) (lf 44533509398537) (lf 44533509398537)) (node (lf 1126002723126591642) (lf 101164197019656) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1876131) (lf 3244369)) (node (node (lf 1946378251) (lf 963865983540887598) (lf 1946378251) (lf 1946378251)) (node (lf 44535388921925) (lf 93468420816916) (lf 44535388921925) (lf 44535388921925)) (lf 68727060930637) (lf 1080953530431176720)) (node (node (lf 1843361) (lf 16912449612) (lf 1843361) (lf 1843361)) (node (lf 102158438020456222141603906) (lf 114361155321906) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577781975) (lf 6862945479326081286160))) (node (node (node (lf 92368641532038) (lf 1080977167783411736) (lf 92368641532038) (lf 92368641532038)) (node (lf 133603213631667) (lf 15570108511) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 8707773038774536716358) (lf 1810525) (lf 1810525)) (lf 3490079)) (node (node (lf 936836693155233928) (lf 6863008542915004121128) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12685090977) (lf 1062924286098276360) (lf 12685090977) (lf 12685090977)) (lf 7852630117) (lf 3375457)) (node (node (lf 85835946946058649289785356) (lf 14227767348) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 59929625468997) (lf 1062930883168043028) (lf 59929625468997) (lf 59929625468997)) (lf 16175194319) (lf 1008898686447255592)) (node (node (lf 6715398561535624495238) (lf 1008922871206674508) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929206034056095482002) (lf 120959433146436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315739) (lf 819734302119346192)))) (node (node (node (node (lf 1335435) (lf 8043744265628499492880) (lf 1335435) (lf 1335435)) (node (lf 101166412513416) (lf 9298140915524447191126) (lf 101166412513416) (lf 101166412513416)) (node (lf 121510330785941) (lf 127558113624156) (lf 121510330785941) (lf 121510330785941)) (lf 1007727)) (node (node (lf 86321394720907) (lf 927827290380206108) (lf 86321394720907) (lf 86321394720907)) (node (lf 135802102669491) (lf 945864779774967878) (lf 135802102669491) (lf 135802102669491)) (lf 123709890977949) (lf 3359035)) (node (node (lf 46731190542357) (lf 954855485617045544) (lf 46731190542357) (lf 46731190542357)) (node (lf 125358554259650) (lf 97865930522636) (lf 125358554259650) (lf 125358554259650)) (lf 9076870068535266164902) (lf 3285391)) (node (node (lf 270363) (lf 123157516910646) (lf 270363) (lf 270363)) (node (lf 8781650092566125265038) (lf 114360350015526) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1085498367919587536) (lf 14631329882))) (node (node (node (lf 13221601413) (lf 954855485616750616) (lf 13221601413) (lf 13221601413)) (node (lf 15906201741) (lf 1004413776973873164) (lf 15906201741) (lf 15906201741)) (node (lf 1108007568553853078) (lf 990900775847247920) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3318163)) (node (node (lf 13892722831) (lf 123155772080156) (lf 13892722831) (lf 13892722831)) (node (lf 1515689) (lf 1062977062656868447) (lf 1515689) (lf 1515689)) (lf 1827031) (lf 3342663)) (node (node (lf 14429642899) (lf 1080959575597154350) (lf 14429642899) (lf 14429642899)) (node (lf 50033081294923) (lf 7674692288364302270476) (lf 50033081294923) (lf 50033081294923)) (lf 16040960235) (lf 3506557)) (node (node (lf 1318945) (lf 1135009369000869946) (lf 1318945) (lf 1318945)) (node (lf 132506252353743) (lf 13288128560) (lf 132506252353743) (lf 132506252353743)) (lf 13724936101522781798484) (lf 9663873040))) (node (node (node (lf 1122313) (lf 14227767320) (lf 1122313) (lf 1122313)) (node (lf 130853629116558) (lf 14966816828) (lf 130853629116558) (lf 130853629116558)) (node (lf 138003542139091) (lf 8117477222917199183932) (lf 138003542139091) (lf 138003542139091)) (lf 3424537)) (node (node (lf 82209907429036952849055752) (lf 8855446047466539712540) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 68723570860061) (lf 111059801817096) (lf 68723570860061) (lf 68723570860061)) (lf 1892515) (lf 3227987)) (node (node (lf 6107389979) (lf 7896161322331974303790) (lf 6107389979) (lf 6107389979)) (node (lf 51132458688581) (lf 103364025614356) (lf 51132458688581) (lf 51132458688581)) (lf 16980484331) (lf 1597464)) (node (node (lf 1368227) (lf 119860995244116) (lf 1368227) (lf 1368227)) (node (lf 120410953392339) (lf 103366441533496) (lf 120410953392339) (lf 120410953392339)) (lf 2015464) (lf 7822176171160722800656))) (node (node (node (lf 5033271307) (lf 1080987063388209176) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 1826932) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 68725718605901) (lf 3162411)) (node (node (lf 5570207763) (lf 8264961092519480180776) (lf 5570207763) (lf 5570207763)) (node (lf 1507488) (lf 7674728314962298044424) (lf 1507488) (lf 1507488)) (lf 15638241477) (lf 3514795)) (node (node (lf 85837127663780156267462668) (lf 16107044916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 100344827939109294114897932) (lf 7748515297854340235284) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040911055) (lf 13087653934)) (node (node (lf 8486322024707295297670) (lf 1008923970718318668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7852433491) (lf 111063962566726) (lf 7852433491) (lf 7852433491)) (lf 16846119099) (lf 7822257235954015617040))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 119856431841296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1135030259721961548) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135158293) (lf 120959835799626) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672121417788)) (node (node (lf 11476770955) (lf 756690504405811228) (lf 11476770955) (lf 11476770955)) (node (lf 64325524332597) (lf 120952655151152) (lf 64325524332597) (lf 64325524332597)) (lf 53332555767837) (lf 3506479)) (node (node (lf 14161191059) (lf 8264979106917989695528) (lf 14161191059) (lf 14161191059)) (node (lf 1614019) (lf 8707773004689676255240) (lf 1614019) (lf 1614019)) (lf 7047274535) (lf 3260771)) (node (node (lf 121506572230797) (lf 131948912148532) (lf 121506572230797) (lf 121506572230797)) (node (lf 114912858300615) (lf 936830094138802196) (lf 114912858300615) (lf 114912858300615)) (lf 62129722695761) (lf 131952334995508))) (node (node (node (lf 1089541) (lf 85765396856856) (lf 1089541) (lf 1089541)) (node (lf 10994736881380318601250) (lf 9298240000213807661152) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 117112082825364) (lf 990883183661023270) (lf 117112082825364) (lf 117112082825364)) (lf 2023647)) (node (node (lf 10537279629) (lf 100066027552796) (lf 10537279629) (lf 10537279629)) (node (lf 1107986675685277846) (lf 1004417079669555274) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1135030266232520916) (lf 3350935)) (node (node (lf 83418980840616371454885892) (lf 8265069178910537269288) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 56630687883271) (lf 111060070252556) (lf 56630687883271) (lf 56630687883271)) (lf 1621357445551783976) (lf 3178869)) (node (node (lf 86441664369572614215221262) (lf 1080963973643862070) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535523155985) (lf 11408900138) (lf 44535523155985) (lf 44535523155985)) (lf 7852679251) (lf 16913031292))) (node (node (node (lf 4764803079) (lf 95662612267032) (lf 4764803079) (lf 4764803079)) (node (lf 129754989936780) (lf 1062972117002059788) (lf 129754989936780) (lf 129754989936780)) (node (lf 6510256153) (lf 1062963868517138480) (lf 6510256153) (lf 6510256153)) (lf 3326217)) (node (node (lf 13892968591) (lf 1008892084881031196) (lf 13892968591) (lf 13892968591)) (node (lf 103916399648923) (lf 630578722407284744) (lf 103916399648923) (lf 103916399648923)) (lf 123709957996704) (lf 3293515)) (node (node (lf 2214797333) (lf 7822257252446690033710) (lf 2214797333) (lf 2214797333)) (node (lf 99740291233317385788735498) (lf 7748542315054057996300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040943787) (lf 89619861766160)) (node (node (lf 6509830169) (lf 9298167921729048674362) (lf 6509830169) (lf 6509830169)) (node (lf 123159329751184) (lf 15570108464) (lf 123159329751184) (lf 123159329751184)) (lf 7986667575) (lf 702640710196887568))) (node (node (node (lf 9739988966106397196292) (lf 16912449560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 62125695639569) (lf 13556768842) (lf 62125695639569) (lf 62125695639569)) (node (lf 138003407855819) (lf 8117477227315245695044) (lf 138003407855819) (lf 138003407855819)) (lf 3473693)) (node (node (lf 114908697043081) (lf 837761893560385576) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091067) (lf 129751499767816) (lf 16980091067) (lf 16980091067)) (lf 1990819) (lf 3211609)) (node (node (lf 1286173) (lf 100060658843700) (lf 1286173) (lf 1286173)) (node (lf 59928551710733) (lf 127553281785876) (lf 59928551710733) (lf 59928551710733)) (lf 1957999) (lf 13087506460)) (node (node (lf 56628003282983) (lf 131955757547606) (lf 56628003282983) (lf 56628003282983)) (node (lf 133605361377491) (lf 129754720993336) (lf 133605361377491) (lf 133605361377491)) (lf 8389615707) (lf 783705505100316688)))) (node (node (node (node (lf 1335429) (lf 927820693310636048) (lf 1335429) (lf 1335429)) (node (lf 57728186064937) (lf 9298122896727891165262) (lf 57728186064937) (lf 57728186064937)) (node (lf 5704818709) (lf 120960238452816) (lf 5704818709) (lf 5704818709)) (lf 139105067180221)) (node (node (lf 11476885643) (lf 95667980976156) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 1004413780731969604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 68725718556749) (lf 3309875)) (node (node (lf 14161240211) (lf 116559507521576) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 81373255860236) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 3211625)) (node (node (lf 103914654638221) (lf 1080987063388209204) (lf 103914654638221) (lf 103914654638221)) (node (lf 114912858267791) (lf 11140464678) (lf 114912858267791) (lf 114912858267791)) (lf 111225898279995991999184976) (lf 1597516))) (node (node (node (lf 1409392645) (lf 85767007469592) (lf 1409392645) (lf 1409392645)) (node (lf 12550791339) (lf 945830694914506760) (lf 12550791339) (lf 12550791339)) (node (lf 5839151175) (lf 8707773021182350671910) (lf 5839151175) (lf 5839151175)) (lf 8658067553)) (node (node (lf 1140973575) (lf 7822257242551085383708) (lf 1140973575) (lf 1140973575)) (node (lf 31339772813353) (lf 945870277333106768) (lf 31339772813353) (lf 31339772813353)) (lf 1826911) (lf 3227973)) (node (node (lf 116558232961156) (lf 8265105207707556298792) (lf 116558232961156) (lf 116558232961156)) (node (lf 12027736550504384708614) (lf 129751768203276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15638241449) (lf 3449251)) (node (node (lf 1826977) (lf 116560715481146) (lf 1826977) (lf 1826977)) (node (lf 62128917192781) (lf 111062083518506) (lf 62128917192781) (lf 62128917192781)) (lf 16577880243) (lf 1080977171206242382))) (node (node (node (lf 11208302727) (lf 138546787024920) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 990873288258060308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 189122443116568) (lf 7674692309255023198258) (lf 189122443116568) (lf 189122443116568)) (lf 3522833)) (node (node (lf 26939175837705) (lf 8265096193911231774748) (lf 26939175837705) (lf 26939175837705)) (node (lf 138001260044443) (lf 93467615510536) (lf 138001260044443) (lf 138001260044443)) (lf 1925349) (lf 3490127)) (node (node (lf 84626873552489231146975240) (lf 131953073193006) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 981897982089117834) (lf 8117504218126684389388) (lf 981897982089117834) (lf 981897982089117834)) (lf 1941613) (lf 13087408144)) (node (node (lf 15100813469) (lf 14630469708) (lf 15100813469) (lf 15100813469)) (node (lf 131956429430928) (lf 107764085456946) (lf 131956429430928) (lf 131956429430928)) (lf 2023607) (lf 8264843985735028801552))) (node (node (node (lf 79174032212100) (lf 131948912148504) (lf 79174032212100) (lf 79174032212100)) (node (lf 32439284424723) (lf 14966997074) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675162) (lf 945863681672626244) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408159)) (node (node (lf 7674566190327676371080) (lf 1008898681950601256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 516155) (lf 828737101985349640) (lf 516155) (lf 516155)) (lf 7315726437) (lf 3490139)) (node (node (lf 51129237020685) (lf 954865381221548084) (lf 51129237020685) (lf 51129237020685)) (node (lf 59929625501773) (lf 801722100888240148) (lf 59929625501773) (lf 59929625501773)) (lf 7449731119) (lf 11274616867)) (node (node (lf 100617059377319) (lf 131956428636256) (lf 100617059377319) (lf 100617059377319)) (node (lf 8043744303020015894674) (lf 12617416764) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599019) (lf 1008885487811067920)))) (node (node (node (node (lf 1335431) (lf 7896161305839299887120) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 9298167936022699835476) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327672045589) (lf 127557442535506) (lf 64327672045589) (lf 64327672045589)) (lf 139104999932092)) (node (node (lf 15944059559947) (lf 837755296490618908) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 990899676537126980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 105181121531399715726983244) (lf 3424567)) (node (node (lf 29139004465171) (lf 131952670539816) (lf 29139004465171) (lf 29139004465171)) (node (lf 11953940565910645915652) (lf 91268860657676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16577781959) (lf 3178861)) (node (node (lf 121508719730837) (lf 12214435894) (lf 121508719730837) (lf 121508719730837)) (node (lf 8781650092566125297862) (lf 107763280150566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192107217) (lf 14228676692))) (node (node (node (lf 10000343173) (lf 837761893560287256) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 9396019212) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951430) (lf 990899676335603760) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3219847)) (node (node (lf 9731956875) (lf 116558702215196) (lf 9731956875) (lf 9731956875)) (node (lf 12416639145) (lf 1062964968028889170) (lf 12416639145) (lf 12416639145)) (lf 778319) (lf 3162439)) (node (node (lf 5838675991) (lf 11677368366) (lf 5838675991) (lf 5838675991)) (node (lf 1035941177349128326) (lf 936825693676109836) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7315742795) (lf 3391869)) (node (node (lf 1237135) (lf 954865381221695546) (lf 1237135) (lf 1237135)) (node (lf 12396716473473078771788) (lf 12348489776) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 1126035163082014898) (lf 1080987066810892384))) (node (node (node (lf 11208417415) (lf 102259682131992) (lf 11208417415) (lf 11208417415)) (node (lf 96218677297294) (lf 778288) (lf 96218677297294) (lf 96218677297294)) (node (lf 104576584825608357357961242) (lf 7674728343549600366652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326229)) (node (node (lf 82209907356971112272592904) (lf 8265105201110486532124) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1548349) (lf 103363220307976) (lf 1548349) (lf 1548349)) (lf 1925351) (lf 3293521)) (node (node (lf 3959660571) (lf 1008901980485681198) (lf 3959660571) (lf 3959660571)) (node (lf 51132727140427) (lf 9932505108) (lf 51132727140427) (lf 51132727140427)) (lf 13429734148749317144652) (lf 286744)) (node (node (lf 319523) (lf 123159127523406) (lf 319523) (lf 319523)) (node (lf 102157552558725185994768402) (lf 127555295051826) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16577781943) (lf 92368640737296))) (node (node (node (lf 92368641532036) (lf 1080980466318344216) (lf 92368641532036) (lf 92368641532036)) (node (lf 837769598262853778) (lf 15838576735) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555817037) (lf 8707809069770579001418) (lf 53332555817037) (lf 53332555817037)) (lf 3522847)) (node (node (lf 936836693155217544) (lf 100066832859176) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12617973920) (lf 74774575710216) (lf 12617973920) (lf 12617973920)) (lf 7315693637) (lf 3408225)) (node (node (lf 85837127537679366701088780) (lf 14362001460) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 51132458639373) (lf 81371645476884) (lf 51132458639373) (lf 51132458639373)) (lf 16175194287) (lf 1080956280485314600)) (node (node (lf 8486322024707362447522) (lf 1080980466318344268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1744981) (lf 127556503011396) (lf 1744981) (lf 1744981)) (lf 16846315707) (lf 7822239221555506102288)))) (node (node (node (node (lf 1597579) (lf 8265105194513416765456) (lf 1597579) (lf 1597579)) (node (lf 127554691580040) (lf 8855446079352376918102) (lf 127554691580040) (lf 127554691580040)) (node (lf 121510330671253) (lf 129757136912476) (lf 121510330671253) (lf 121510330671253)) (lf 115457138689183988937637950)) (node (node (lf 9731940491) (lf 954848888547082268) (lf 9731940491) (lf 9731940491)) (node (lf 101717107859607) (lf 990900776048754758) (lf 101717107859607) (lf 101717107859607)) (lf 139103053766869) (lf 3391803)) (node (node (lf 46732801155093) (lf 963862685006004264) (lf 46732801155093) (lf 46732801155093)) (node (lf 116561454579844) (lf 101164465455116) (lf 116561454579844) (lf 116561454579844)) (lf 1908841) (lf 3457393)) (node (node (lf 778273) (lf 131953610063926) (lf 778273) (lf 778273)) (node (lf 8781650092016033906830) (lf 120957419880486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507124990184) (lf 15033720928))) (node (node (node (lf 13221666949) (lf 963862685005709336) (lf 13221666949) (lf 13221666949)) (node (lf 15906349197) (lf 936825694683004940) (lf 15906349197) (lf 15906349197)) (node (lf 9076798001593970114710) (lf 936859778536783920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 11745222795) (lf 131951865233436) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 76974940848136) (lf 1531963) (lf 1531963)) (lf 1827023) (lf 3162443)) (node (node (lf 12282159239) (lf 819750794793762862) (lf 12282159239) (lf 12282159239)) (node (lf 99740291233317385855918146) (lf 7453367388276404027404) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 16846266603) (lf 3539325)) (node (node (lf 2214830105) (lf 7896134307331279798330) (lf 2214830105) (lf 2214830105)) (node (lf 123709085573265) (lf 13556596784) (lf 123709085573265) (lf 123709085573265)) (lf 13724904574675183108148) (lf 79169937670160))) (node (node (node (lf 13745036271623) (lf 14362001432) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071952929991475342) (lf 13154115652) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510733439131) (lf 8117504244514963456060) (lf 121510733439131) (lf 121510733439131)) (lf 3473689)) (node (node (lf 79724190736521) (lf 9298167905236374257692) (lf 79724190736521) (lf 79724190736521)) (node (lf 68723570810909) (lf 114358336749576) (lf 68723570810909) (lf 68723570810909)) (lf 1990891) (lf 3277139)) (node (node (lf 14698127515) (lf 8265096203806836424750) (lf 14698127515) (lf 14698127515)) (node (lf 59928551710789) (lf 107762072190996) (lf 59928551710789) (lf 59928551710789)) (lf 16175177957) (lf 117658683621400)) (node (node (lf 1400995) (lf 123159530176596) (lf 1400995) (lf 1400995)) (node (lf 133605092925651) (lf 108863999754296) (lf 133605092925651) (lf 133605092925651)) (lf 2015416) (lf 8264898028930557345808))) (node (node (node (lf 2885902347) (lf 1135039055815114776) (lf 2885902347) (lf 2885902347)) (node (lf 64325255864371) (lf 1044928579018416170) (lf 64325255864371) (lf 64325255864371)) (lf 51133398229021) (lf 3244331)) (node (node (lf 5570453523) (lf 9297978760649094119464) (lf 5570453523) (lf 5570453523)) (node (lf 565315) (lf 8117450172732132589576) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3539297)) (node (node (lf 85837127663781805736230924) (lf 16912449588) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1695823) (lf 8117450179329202356244) (lf 1695823) (lf 1695823)) (lf 16040911023) (lf 426019)) (node (node (lf 1384489) (lf 1135024762163740748) (lf 1384489) (lf 1384489)) (node (lf 5704933397) (lf 115462009143366) (lf 5704933397) (lf 5704933397)) (lf 9298289549712696230074) (lf 9664299024))))) (node (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 1135039055815114828) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241820741) (lf 127556905664586) (lf 6241820741) (lf 6241820741)) (lf 114852565098911132447113276)) (node (node (lf 13624254603) (lf 7822176177757792567324) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 127550328922160) (lf 64325255864341) (lf 64325255864341)) (lf 68725987057741) (lf 3211569)) (node (node (lf 12013723795) (lf 9297996775047603634216) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 8117504215927661133832) (lf 1630403) (lf 1630403)) (lf 6912794663) (lf 3309923)) (node (node (lf 121508719730843) (lf 138546787221556) (lf 121508719730843) (lf 121508719730843)) (node (lf 131405666967755) (lf 8117513229723985657876) (lf 131405666967755) (lf 131405666967755)) (lf 62129722695729) (lf 1080963977066709046))) (node (node (node (lf 872488965) (lf 819740897712504856) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 666607518017028104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 990909030104334484) (lf 7674728331454972461094) (lf 990909030104334484) (lf 990909030104334484)) (lf 1958111)) (node (node (lf 10537246853) (lf 7822239228152575868956) (lf 10537246853) (lf 10537246853)) (node (lf 1107986675685179542) (lf 1044946171204460618) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1135030266232520860) (lf 3547567)) (node (node (lf 85771907383428) (lf 7896161319033439420456) (lf 85771907383428) (lf 85771907383428)) (node (lf 12027736550504854511682) (lf 114358605185036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16175145191) (lf 3277173)) (node (node (lf 1319067) (lf 1135007169977614390) (lf 1319067) (lf 1319067)) (node (lf 62128917192783) (lf 97867943788586) (lf 62128917192783) (lf 62128917192783)) (lf 7852679219) (lf 116553870311459))) (node (node (node (lf 4765048839) (lf 426008) (lf 4765048839) (lf 4765048839)) (node (lf 15839232140) (lf 9932890132) (lf 15839232140) (lf 15839232140)) (node (lf 189122443133012) (lf 1062970465587003440) (lf 189122443133012) (lf 189122443133012)) (lf 3195149)) (node (node (lf 1187857) (lf 1080949679992700956) (lf 1187857) (lf 1187857)) (node (lf 138001394393267) (lf 81372987424776) (lf 138001394393267) (lf 138001394393267)) (lf 942187) (lf 3490125)) (node (node (lf 1677893641) (lf 11677564974) (lf 1677893641) (lf 1677893641)) (node (lf 129207314800843) (lf 8117477196528920117260) (lf 129207314800843) (lf 129207314800843)) (lf 16846250187) (lf 819744752043212816)) (node (node (lf 6509830161) (lf 13825065036) (lf 6509830161) (lf 6509830161)) (node (lf 131955422773392) (lf 15838576688) (lf 131955422773392) (lf 131955422773392)) (lf 2023667) (lf 85771570872336))) (node (node (node (lf 9740061023700435124228) (lf 113254932774936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1369155862660497424) (lf 14966931530) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 120410684874907) (lf 8707773037675025088580) (lf 120410684874907) (lf 120410684874907)) (lf 3490077)) (node (node (lf 114909770817677) (lf 11274715176) (lf 114909770817677) (lf 114909770817677)) (node (lf 1548445) (lf 9127755784) (lf 1548445) (lf 1548445)) (lf 1597603) (lf 3277145)) (node (node (lf 51129237069845) (lf 954863182198259764) (lf 51129237069845) (lf 51129237069845)) (node (lf 51132727140421) (lf 129752305074196) (lf 51132727140421) (lf 51132727140421)) (lf 7584211023) (lf 963877533110681628)) (node (node (lf 56628003266567) (lf 138552827412566) (lf 56628003266567) (lf 56628003266567)) (node (lf 120410953375891) (lf 108864268189756) (lf 120410953375891) (lf 120410953375891)) (lf 8389615675) (lf 9664102416)))) (node (node (node (node (lf 1597573) (lf 1008885487811264528) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 8265105231896812109908) (lf 57727649128457) (lf 57727649128457)) (node (lf 7852433429) (lf 127557308317776) (lf 7852433429) (lf 7852433429)) (lf 139104127525053)) (node (node (lf 13624369291) (lf 783712102170083356) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 936856481008582724) (lf 1499191) (lf 1499191)) (lf 51132995575837) (lf 3326259)) (node (node (lf 14161436819) (lf 117659019165736) (lf 14161436819) (lf 14161436819)) (node (lf 11953940565911115702338) (lf 666609713886167052) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 15638257831) (lf 3228009)) (node (node (lf 121506840682637) (lf 102266795671606) (lf 121506840682637) (lf 121506840682637)) (node (lf 131405532717255) (lf 97867675353126) (lf 131405532717255) (lf 131405532717255)) (lf 111225898279995991998988336) (lf 13826023502))) (node (node (node (lf 4630618117) (lf 1080949679992307736) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 990866691188293640) (lf 11745452171) (lf 11745452171)) (node (lf 135804116164807) (lf 990885382684278826) (lf 135804116164807) (lf 135804116164807)) (lf 8657969249)) (node (node (lf 3154255887) (lf 8264979100320919928860) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813337) (lf 1044949469739343952) (lf 31339772813337) (lf 31339772813337)) (lf 794719) (lf 3260741)) (node (node (lf 116558702747780) (lf 9298122875837170237480) (lf 116558702747780) (lf 116558702747780)) (node (lf 127008023109831) (lf 9396191244) (lf 127008023109831) (lf 127008023109831)) (lf 16175145129) (lf 3187075)) (node (node (lf 1269911) (lf 123157785346106) (lf 1269911) (lf 1269911)) (node (lf 53331750395921) (lf 114360618450986) (lf 53331750395921) (lf 53331750395921)) (lf 16846315731) (lf 963886881576763476))) (node (node (node (lf 13355786375) (lf 12214255640) (lf 13355786375) (lf 13355786375)) (node (lf 96218744414351) (lf 1044916484390510612) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 8560136024794692288562) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 44531361882121) (lf 8855392004271011168284) (lf 44531361882121) (lf 44531361882121)) (node (lf 1126003273486450842) (lf 9127198728) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1990885) (lf 3178833)) (node (node (lf 1269787) (lf 138550143057966) (lf 1269787) (lf 1269787)) (node (lf 1053955576127045770) (lf 8707854071681992327180) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 68727060930667) (lf 927831143100301328)) (node (node (lf 1319057) (lf 15033172044) (lf 1319057) (lf 1319057)) (node (lf 1728595) (lf 108863597101106) (lf 1728595) (lf 1728595)) (lf 16577880279) (lf 9297861653864642740240))) (node (node (node (lf 756683911430455428) (lf 138546787221528) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92487031301390908245950482) (lf 14764728412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029609626) (lf 8707854102468317904964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440927)) (node (node (lf 936828446616682632) (lf 1080956277062271016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516151) (lf 846751500763267080) (lf 516151) (lf 516151)) (lf 7852597349) (lf 3277149)) (node (node (lf 51131384569877) (lf 622644) (lf 51131384569877) (lf 51131384569877)) (node (lf 51132727140365) (lf 882786895388868628) (lf 51132727140365) (lf 51132727140365)) (lf 16175194347) (lf 11275624488)) (node (node (lf 100616656707719) (lf 138553498501216) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929188018558074372242) (lf 111063828348996) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16980599003) (lf 1080943082922737680)))) (node (node (node (node (lf 1597575) (lf 8265096187314162008080) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 8265123247394833252438) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135043605) (lf 129756465823826) (lf 64327135043605) (lf 64327135043605)) (lf 1056891)) (node (node (lf 42333143965709) (lf 10469408796) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957927) (lf 1062972120760156228) (lf 101717107957927) (lf 101717107957927)) (lf 123709890978005) (lf 3506487)) (node (node (lf 15944596496389) (lf 138549740404776) (lf 15944596496389) (lf 15944596496389)) (node (lf 97926681115943859833552900) (lf 93467883945996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16577781927) (lf 3244397)) (node (node (lf 121508719730829) (lf 116560447045686) (lf 121508719730829) (lf 121508719730829)) (node (lf 8191291231262545068174) (lf 108862791794726) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192074449) (lf 14362632278))) (node (node (node (lf 13221568645) (lf 11274616856) (lf 13221568645) (lf 13221568645)) (node (lf 12684976269) (lf 14966423564) (lf 12684976269) (lf 12684976269)) (node (lf 999917328870719638) (lf 1062957271447273520) (lf 999917328870719638) (lf 999917328870719638)) (lf 3285391)) (node (node (lf 9731956871) (lf 117658213859356) (lf 9731956871) (lf 9731956871)) (node (lf 1515703) (lf 1044956066809110620) (lf 1515703) (lf 1515703)) (lf 1843423) (lf 3211591)) (node (node (lf 5838921751) (lf 95662612316206) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575395639430) (lf 990868890009862156) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315742763) (lf 3416479)) (node (node (lf 1826959) (lf 1008908577555447866) (lf 1826959) (lf 1826959)) (node (lf 12396644407632502292496) (lf 12616958000) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 68727329415221) (lf 702640708586242064))) (node (node (node (lf 13355901063) (lf 1080966172666970136) (lf 13355901063) (lf 13355901063)) (node (lf 130853629149350) (lf 14966734898) (lf 130853629149350) (lf 130853629149350)) (node (lf 104576584825608357357895706) (lf 8117450201319434911804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375385)) (node (node (lf 82209907429036952849072140) (lf 8855401011470265925660) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33539064504349) (lf 107761266884616) (lf 33539064504349) (lf 33539064504349)) (lf 1990887) (lf 3162451)) (node (node (lf 6107144219) (lf 1080959575597350958) (lf 6107144219) (lf 6107144219)) (node (lf 59928820162635) (lf 97866467393556) (lf 59928820162635) (lf 59928820162635)) (lf 13429788191944845590604) (lf 1335320)) (node (node (lf 352291) (lf 131955220676686) (lf 352291) (lf 352291)) (node (lf 102158438002440724053245970) (lf 129754318340146) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577650871) (lf 756683907336044560))) (node (node (node (lf 1138699) (lf 1080981565829988376) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 15839518828) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 8707854105766852788298) (lf 68725987057755) (lf 68725987057755)) (lf 3326247)) (node (node (lf 1543675923) (lf 819747496258879528) (lf 1543675923) (lf 1543675923)) (node (lf 1540280) (lf 6936777487219280986120) (lf 1540280) (lf 1540280)) (lf 7852564549) (lf 3440993)) (node (node (lf 85837127663781805736280084) (lf 14630469684) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 59928551661581) (lf 7674647256766074994708) (lf 59928551661581) (lf 59928551661581)) (lf 16040943823) (lf 1134999476013858856)) (node (node (lf 8486285992611741450374) (lf 1135023662652096588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241820755) (lf 129755526299716) (lf 6241820755) (lf 6241820755)) (lf 16846250203) (lf 102264245534736)))) (node (node (node (node (lf 1335443) (lf 8265123208911926280208) (lf 1335443) (lf 1335443)) (node (lf 127555698237576) (lf 9298167937122211463254) (lf 127555698237576) (lf 127555698237576)) (node (lf 120960574963908) (lf 129757942218856) (lf 120960574963908) (lf 120960574963908)) (lf 2056439)) (node (node (lf 10537246859) (lf 981870486713958428) (lf 10537246859) (lf 10537246859)) (node (lf 135802102669479) (lf 1044943972181205062) (lf 135802102669479) (lf 135802102669479)) (lf 121510733455517) (lf 3440955)) (node (node (lf 46732801187861) (lf 1008898681950797864) (lf 46732801187861) (lf 46732801187861)) (node (lf 125357547602052) (lf 103363488743436) (lf 125357547602052) (lf 125357547602052)) (lf 1621357445551800420) (lf 3482023)) (node (node (lf 221207) (lf 138550679928886) (lf 221207) (lf 221207)) (node (lf 1712209) (lf 127554489745446) (lf 1712209) (lf 1712209)) (lf 132507124990160) (lf 15033983072))) (node (node (node (lf 1105927) (lf 1008898681950502936) (lf 1105927) (lf 1105927)) (node (lf 12617859212) (lf 1004417075508805644) (lf 12617859212) (lf 12617859212)) (node (lf 6510272597) (lf 990902974870536240) (lf 6510272597) (lf 6510272597)) (lf 3350935)) (node (node (lf 13892706443) (lf 138548935098396) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 7453115184498247565320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1843297) (lf 3195211)) (node (node (lf 14429642887) (lf 7822239238048180518958) (lf 14429642887) (lf 14429642887)) (node (lf 99739700883462732043010058) (lf 8117450174931155845132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906726091) (lf 3359103)) (node (node (lf 2214830097) (lf 9298113878533520130106) (lf 2214830097) (lf 2214830097)) (node (lf 132505178595473) (lf 13959299120) (lf 132505178595473) (lf 132505178595473)) (lf 112434676543674628493180980) (lf 954842291477086224))) (node (node (node (lf 22541129293831) (lf 14630469656) (lf 22541129293831) (lf 22541129293831)) (node (lf 26941189333009) (lf 14966882372) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003542139083) (lf 936852084371357756) (lf 138003542139083) (lf 138003542139083)) (lf 3375389)) (node (node (lf 114908697059469) (lf 783718697629237288) (lf 114908697059469) (lf 114908697059469)) (node (lf 1548475) (lf 115457848393736) (lf 1548475) (lf 1548475)) (lf 1925315) (lf 3293523)) (node (node (lf 14698111123) (lf 9298113871936450363438) (lf 14698111123) (lf 14698111123)) (node (lf 42336231399437) (lf 108861583835156) (lf 42336231399437) (lf 42336231399437)) (lf 16980517101) (lf 117660831105048)) (node (node (lf 1466531) (lf 131955623329876) (lf 1466531) (lf 1466531)) (node (lf 118211795902611) (lf 111063023042616) (lf 118211795902611) (lf 118211795902611)) (lf 16510681272) (lf 9297915697060171284496))) (node (node (node (lf 5033517067) (lf 756690502795198492) (lf 5033517067) (lf 5033517067)) (node (lf 33538661834773) (lf 107758515421232) (lf 33538661834773) (lf 33538661834773)) (lf 68725718605853) (lf 3309867)) (node (node (lf 10134659219) (lf 102265856147496) (lf 10134659219) (lf 10134659219)) (node (lf 581699) (lf 8707745983091911983112) (lf 581699) (lf 581699)) (lf 129757943210180) (lf 3162467)) (node (node (lf 86322065875085) (lf 116553870311476) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535523139655) (lf 882786898610257940) (lf 44535523139655) (lf 44535523139655)) (lf 16040714415) (lf 1335348)) (node (node (lf 31339370061863) (lf 1008926169741606988) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132995624981) (lf 129755660517446) (lf 51132995624981) (lf 51132995624981)) (lf 68727329366109) (lf 113259361976336))))))
set_option maxRecDepth 524288 in
private def p19545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1a366c6fb0d991a9637d86ec800b1a9400246458d4a1912347c6a50d1d18e637886388dab1bc436a46df8de21b7a38dc71f0e391a4639686908e131cdc39a46eb8e6e1baa34ec7370d391c163a087048c7b1d0431e46e98e821ba2364c7410d911a6e3a0869a8e0f1c6c39346ef8e361bba373c71b0dcd1b4e39586d28d831cac36046e58e621b92368c7310da11a1e39886868dff1cbc37f46318e5e18c236bc72f0dad18763a1861c8e0b1cfc30e44c98e0a1322381c70309911c0638084c88dff1bfc26446758e121322339c7070991069633981a48ce319c40d2466f8cea0692335c66f034918f633581a4800b18f400246398c720012318c631000919860e084af09821bd439b866102aa05dc39a85e70c061bcc3a0869b05060afa6a4c03d083a0c8215fc2ed057d0b0617682c088ab12c422a4383896a0e0a19fc301067d0d0e1808342867b0c0419e43d986060f625c3c40d170d34860e982fa9a37076c68d4c7d860a31f268fc1dd1a41342e1858d1e99cf14646734cfd838e33f267fc5391a1533b60e78cfe99cb0c246724cdb8b6633b266bc30919ad32d617e8cb4999f07346674cd185da3342663c30919b532b617f8cc6863f0c1418f4c89860a32b21cec4bd07390c76182831c86430c14190431b860a0c6a1a6c30906990d2e184834a89cf077c6444397897a0e5a1cac4bd07290e6e25e839a87d70c2c1f541f983b607e20fac1db03e907ee0ed81fa84eb077c13a427983be09e21f9c30b07e50fb618583ec83e7076c0f94337860e0cda21ec4bb087910ee25d843a887312ec21c427783be09da13dc1df04f508d60ee823486730c1c19c4335860e0cd2198c30706610cce1838332869f0c241a7435186120d421f8c30b07e110d625d8434886f12ec21b44c3896e130a238c4b908e111b625c846c88d712e4235446f897211ba00bc4e7002d0bae0e582ea995f12ec6574ccd83be33326a3c03b1929329e0ed8ca69a8b2d540a38ace8cb71cb432d4d4383e607e428982589a832f242ff8bc29a7f095406080b900d519b633681a49a7b00c418a46958e5a1a5264fcc9f04dd34ee2ba859c9a73018c5764d378d621ca269ac0f91a0d34ce0e582f89a63194c3944d2f8c52094c0dc4d2d818202f4011431585fa0c52695c4a1098534a61fd840f08162dea693c0b9025534960aa81768cd31a9c3344d238ae215bc2744b4b86ba0ddc5a54b7f96fe0ff46364d0785fa00c40918d070629184e2af86129a430c242a584e8802f136400b81f88d031a943404d1f820a0fc268ecd191a3701340fc4d198a2e144c314426f83b209ba1f7c30b020a0fba68bc30b07dd148e28180450a4601a4321c7110de2190a68ac1db0a1e07d2689c0af04992d3e26481eb0c7e1c225a4c5f105a115e612b857d0af213a2188c2fd06212d060eb807904512cf659e8b41167e0d745a74b41967a2d241ad8b4096930d8459ecb49168e0dcc59e4d1186de0dac1ac8c649a1f187c2ef4d0d8c56180a637c36306be31ba685c1d700fe08a2684c4f5062d1ac637886b08ca71bc43294d078d66195635286549a0b135426b85fc991714646454d0389f2143c2f64d0183a60be267fc0b901e10bae17582f899fb12bc31783b3098133ee0e782f899f30bf41b484f5062533de2f6862899eb17643144cf3828e103c091468980fe089a07ac72f0d1103be07a81ab01dd131625b81d3098933c65fb84f317f133be1008b9499db043c1f9429385de0a4a675c6410d5533a6015831299cf0a5c6454ce5810e0d32341c7410d05338e25784c102ea338637a8cdf8e6e19822f6c5ed0bd613a266ec1cf017203ca0fbc1db03ed336e043834e9917076c6454b09856e0bea581c547069e0d2c00d85f309d12bee57d8b0906ba2c0a66cc15708ad16462b482610b210e6625e80c50731335e043835099ab073c0794cd385d2184a668c5e902b60afa667c4b70946130a18fc03d063d33362d9810f04f1332e05c8cc9839e03aa663c507008e0cb2320c7310c813316072806e998715d42cf4cc18072049a65fc0390322049a65ec5ff06f2155a65cc3130aae1c5e356872b0e2d16fe30085be8cf732e433d4cbb8bae050415246bd8d7a32e639786a8996f0074004831e996b13dc0188417062d32ce2c986289963101407d8124995f175c0a08438995b00ec18f4cab8ae6167a097c1ab0352096c31182a6825715d412d4075825e002c095407380ea001c0394ca9896e1312651c3091945329e2878215053a01540fc4ca59942049a651c54b01220d3a650c10101fe06e264fc6890e5e1c9264ec30509fa0c7a1ccc57f0731326e25e857f073919de25e83988c7f18fc33b46b58e5e1af2319c6330d692eb629b853517593266397867a8d7f1adc35f46dd8a6e326231bc6370db91c36281832a8c6b18d438646b78c6a1ada64cc7150aad325e27d8bf8992b0c1427d831e8d8b0c1418f463b8c761b1233ec72b0cf9324e282852281b7036c648c6f90c971c7c3254c8f827604fc0114139827a04e40114c8d8b3e13e42d04c8b80b207e2644c10304f109ce0ed84d704e607ea142cbb5050a2f22642cc851902321e4e783b30ff932164e88c8393da0ebc4044c81875a0e8c4ea4c7f80a201540dc4c7d80760c825c3c3f9080e2e1a63dcc7b18fa009c5864c7d958e31ee014802d1579) (ReplayFast.packedGroup 6 0x2c5e2d28dce8c832c5c320472f8ca61cba58bc3030b4a2c5c4b94b1b852e07e20f5c50503d52c5e144828704f209ec5968b1f163a0a3c14b82c3162a2c5c0ea85050412010c29b8b4e8c831904328c28316351906320820f163119062d280fb028e048c32786510dae19041eb842b066e37cc59143d5965e308c573800907a938361b289c887ab382c07d84cd1392304c1b28c0b06a20d3c701844f06fa300421680450dda37941ea4e0b86e22722704c3650521381e14b82789c0b2d9442d814715c5380e26684cb070a0cd4008834e9c0311646854dd98066376238bc00b003202a22aac3170e2e15522dfc4050b4a16fa396c5370e5937fe22883429bfb05240914dfb8a06148235fc6bf052137e667583149bef064c0544ce3848e08fc2a082348c8b14e46718cfe80d31914034467b8cf60c4a6fac4d50ac5371e35785a71b8d34d620b8d349be701140344df184ee09d426b801303f537be0cb82409bdb152c04882349bd7161c2904de98a720a426f3c4d5069d34c607c82831bbe34c43974ddf89de0a0c6ef4de58c6e1ae26f1c4ef0a45069625a80b3034937860a380689bbf169c6e746f98df227541d288069bbb14fc66b4ddb89f60c7a6ecc06d1baf004405443278a060c9a6eac45919ad374e02783369ba301fc29c83429b9f103c2de4dcd8a7e158a6e5c4fb1b8531f627d8c7c9b9314dc5a04dc78e0e16f26e2c503008a0cb22d4c50d066d03f62d480fd07ad04b6082812c9b8700dc3624dc18b4e16f26dfc04d03e536f61dd8ca899b30efc66c4dbb912e25f416d896887d3135c19a83e89b7307740ed825687d30fa421e4db78a5e16726aec5b11ab936d62f386049b67025c0df81789b6307441e08ca89b5f15042b141af835e11c26d6c6230b3936ae05a80b7004536a60aa85e7057d369e1e38ca89b4b0b9c17c41378b8a04dc14a4da3839e368615d82fa9b3f1a5434f4d9d837a366e249873c9b33124c48f473d85b61cf263bcad317c6083c5da4c65991e10ea46ccb3d0e4e31941bb8c768213043408481b888eb121c244847511b1360e01b80709ab70f6c21a4481890e122424088d09a6f15fc062839a992334dc2dd47ff826e360a2f4c5e91ab51be61d083af0ffd19c624985530c5607041d683410df235622c7c1bf0c56025c2c7466b9922035a149c1370b8a069434b82928c7b19c406b40cb87b610e2064c15505da06fc065817301920334335865b0299032e331865f0cb618f4065814c83d7010c0f54d858afe36126cbc255036a0aa26cac2e71a01067e0cf814c9b2704640de81769b2332e40bb4d8f85be34026c6c03500d933461358cd09b1709ac15f4699826e1a626c4c10304e9361e0a0843a8d3312cc17685c504d60a4c30ec6990c3935663168d5888d70c2c184846a9b0b031412d4d838b8a0a4a6c0c013024d2e262dc811f171135fe15a82fa9973199c350473d82aa179c39e81788df31be430d8cb88cc3122c3304d7d8d4a1a826b5c2df1ad535ee1168d09818a34226bcc1b101e535de01b831c9aeb337c0bc458f8aa6163a6b9c5730b4135ae11682f9034e06ac6b54d6984421bae0aa82db1ad119c632586708d971bac3654d7186be30da6b7c5cf0c5135b619d856d070135762d686289693152411a458f815e15a42c7471b845a35740d88b488d0706fc1a0856b85b615aa1a0c48b0c5a0d022c8c6f90e36192c379868304ca02bc2b485910e3e082406c4d6b9aba18841684d698bce0b02677c62f19de33f26b3c03b0639192634186489acb12642614d638bd20cec22b47058aba13a22e1c0a3013a008a2b5c5e702aa0bb4245862d038212bc37986f50d36337c38482c1057e05dc0bc86050c062c0c03c85370b4e03e404b85550e2a326407a86ff044e09bc2e1856b0e09358626782789abf00e40544d5d845a09626a8c5530c56124c0ab85e5067618146a884568e7b1814334c6690e79356e0ad84569ab333bc1a04d578a1e07da6aac4fd0635354e28c83369aa31a9439d4d4f817209626a6c0b91a25352e1b48b309a8705e467083409a570744261465999be196268ec1d1195107360e684c29a2715d412c4d098afe0962126c56d0499340e27d831a99e718dc35744558bca1152677c6050e121bd2674c2091789338e34086748e47072c17d464d8092012c0dc40db8766036c67e458f81ae163c326872299b315cc1cd406b802201aa2cdc5730b3533162f286f0997b2ee427b8bc899731c6c2c74c6f8aea095a351c6a30df92dfe08785b304f52c0e30184f30c091d0e17e8cb88e83076c6a1473f83b6347239bc1c119c51cd66948b7e8e6333bc5dc472f805233ca396c4f319791cae25b8d2a8e4f0d94637471f85e2344a38ec1db1a051c3617e8d088df70bf467446898a721a22378c4b119b11bb617f870c8d4f0c2458144c180663312112c1d7044908a60eb82288457075c115422783ae089a1a2c30106890d0625784c0864f0bfc193432d85fe0cb214ac2ef052907ae0ea81ea849b0bc4126429186020d02138c2ef0521088e0eb822283b30764138431385fa0c4a187c2fd061d0c5e17e831687af0c0c1eb432985fe0ca2195c2ff06550f4e18183d287ab0c0c1ea44578962115a1c0c4b5070119be353866e8d471a9c35146998d4e1a62326c6a70c99069637d81a48ccf1bec33346c78df6)) (q (ReplayFast.packedGroup 6 0x40c13d4047808e141c19543ed93b2110c4ee4393897612f4111434389fa3522192c35f062d0c8e26e83f286070e841d3886c85a3219c1d68872857b18942ed4299897612e412542918dca1aaa139c4bb097204141f6424b8616336a115c4b9097a14fc1a54223809e0cca0f5c5fb02c20b420ecc53509ea1552091c0591aa504861078dea800b00dc01e8ac70f4e19d40908123050e2b4c1448ad5164603ec51585a507ea002c0048007079e108c0028adb069e0d44227846108be0f64370868103b20af41618acd00f2088c5678d0904962b2c14b827304f1076613a829b05320bcc0dc83930c51001601b803d158e048c1438ad305122b5459180fb0b4a00940058007060601ec11586e10db618dc340868f0d820a4457284f30a6a0f5400281d503ae2b2c566829703b209d2002c37d000a07ac264429184722b340eb8cff0d122b3c15e824b04ea0a5c565422b806e00f4563812305122b5459180fb0b4a0fd4005830307ae0a442a8842d1596135c2808ad903aa09ec28682bd05862b8c56684ef0c89048e01b803d158e03ec2d283f50012001c0918ae504561b7c31d83d907ae113c215835115b60f54216837d0e2508ae01b812315ca13cc2d283f50e5216f20f5c50106461aea091c037007a2b1c07d8a2b0b4a0fd40f58025001208ac394832515b60d3c1a8844f07b21b8432a8cb1024605b4570849d08be158c0a4857315a60d0c67a8ae2864b08ac3948037007a2b1c07d85a507ea00941928ad50c82193c36b83d70aa210b456c850d15c60d0e2778dce864b00dc346867f007a2b1c07d85a507ea0094003830304722b340eb85390d122b3c124824b15960a44370865502460524569832503f60a3c14b826f15a10c96280850f0ce613bc5714291806e00f456380fb07ea0f5c2a8842d0a322b62115c037007a2b1c07d85a507ea07ac01280070ca61b7c3208cb107b20f5c56a816502da113c2158ae10c1e158c2538551085a15c456c83330a1a0eec2d041e78a6215cc67a41258a1e2c6a090c037007a048407d8ac6824300dc01e8ac70cea1e9c1a184d50a6616941fa81eb006e00940038121050628ac56d807b0aa2049437086db0dae2b8432a86c10e4a19040918ad50292377c5698ae30b7a13cc572860f0f222b741ac86ed0521048601b83250a420d0c26a85330b4a0fd40f580250016001c1818ae515b62b442a0807b159a154437086d90db61b7c32a8681000a1b94360864115aa1c0c5708639024219cc0f38ad3050e37f20f3c4dd0a6609ec13c82bd052e08ac0f38aca8243183c29d853d14560fd42778ae310be113c090814919ea2b4a090c12102ca112c25f84a690bf28ac26a8533068a0df43768add0b321e441e18ad3092e052442f470380f60d8c6ff455187ea00dc003863907ad14860eb8ae50a822b32192c325004a13cc2a884dd006e002c5668ad10a422b52192c07903ae009427984dd0a6616941fa80370016001c1928ad08687137429985a507ea00dc01e80250016001c29f854b0e062b1c5728acd01f613cc0eb8079064b0c941a14703800e002c012803d006e0fd458f854b0a7e135429985a506062b1c5728acd15a203ec27981d700f20c9411382490c720f5c37086370d1e0014264826f03ce0a3c0fd8aca8c7310ac2168b16864b135429983030cfe19f436f86390e060f5c2158325162d2c7e58f8b2395a20a0c5634b1f8a9614fc26e84d50b4a0c0c13d8279057a2b1c5728acd01f60a1c0eb80791b922b4c33f82970dbe18e456583d7008e10ac58bc33715b11e9e01b8ae688a3110c4bc434396820af413d412580f603ec0b6836308a2049432786b50dae0d0c26383d88f2316642b1853d0a7633d2397c50d06691c4e1998ad88ddb0df41bf86bb866a2b620ecc2bd05862b4414181d88ceb07ac18d4641851205ac658463f8a7e0d3a2dfc5bb0aa6147a282c4d503ed0c662a5835083d700ec01b803d09fa0c6427d81eb07fa141204cc07b06ca0262282c3fb16d107ae0048e0503d62b1c586850516cd1486161827a8a0b13347058b6916c614145af8e031c1a2d82282c5a513920d945b08351069e113c1be863f0d7218dc21683d287ab01ec29a8e0883d7133c26684eb004a002c004800701f60f542d281eb15ca2af42a88ad50a0a1b8436b86810e4a2c5c1418ad104f60af41618dc9159914161ec844f06a2383456d41eb899e13ac265864103d6169407d84eb0a0a16fc141872f0a4116fe70584cd17a616fc36c86b713920d945e8834f070a0df45e7863f8a06011419545bf87b2113c1a88e0d17a114863948b168a0b16945eb82830a0a1ca46e7450581f61cba0f5c4cb03d607f410882090a0a2f9458d8ba08a0b169407d84cf099a13ac26585511ac209ec10482110a4214122a8c2890b7e05ac39486531961141618185510cfe1b7c1eb83d90856113c19b83510a09154658f829718ed148602289c906ca14841a8834f089e0df41ec8de50dd914865ef8297173107ae26584eb0b4a03ec26784cd060625cc144828704f209ec0f586bb0dc21c4c1eb83d90856113c19b83510a0a140c022832b0a421e444e4833b0cea15446044505857a2f745f38bff17f60a5c1618365172e2eac3d385050c8907ae15e828f0d0218fc0f58b1f052e2f945ed8dc905862ea258fc2bd174237245c982c31715) (ReplayFast.packedGroup 6 0x2e7e5cf8ce89ac703bc5ee8bff1c7524b6220892c9233247c1d3891898af315c4e84be380fe37a25cfce0d1ac52b2e3448bb08e6b1cd469483f91831282e2218a0a923b24742218838840f2e7c5718acb040e2b4a5cfcbe3042208145cf4be3972208245f14b0595f60d4c1b48b04985b0d4c6164c0398220d746014e75978e0d745de4d078002341a739cc39081e2dba674cacf19d22e32738c5091cdf13e42984e6d921224541d1890a9cd7278c220886098b7316c4e745778aee335c7204c0f981e2b724ebc3a113ad303e60782091735350e27a8cf098cf188c2888e171c6d316e64089ec98af0e9c4e34c53835206d40764b3d967a0d9c1aa8c52967b316c1a98c56821f043c21246698bce0554302c6690c091a8e185800f060a0084210c12708410f8e1a086a30dd5057e0af83e287c30f84255428d8d220a3246cc1c71a851c9e59e88d90e4e0de41ba8c669cd3126c0e64d43812e12246a14e1f8266387a733c1dd047d39966f682429ad31a6c6b44db58aa636d2731c4a10c29271616e89c4810b0214120494b84c6252a730c1bd0232392272fc493101d397629d85629cb715842744e598e2e330272bc4990c21395637c87fc9ca700cc0364e1d837e09ac70e4e519bae0cd2669c62119a538fe3dd886304c6210a0d3c24105f202140d38e3e9c9f041420f4e4d801a006c05448a785b222a2449c8a71125392e17d81a9054d375e0038dd69c9309ac70d460f8c1e34aa723c66b0ac53916135848b1c69373e31381071b9d0f8e1f184709c87154c6ac4e4181760e5a1f1c46f07c612aa71fc621046e0b3c71e41218a06048271ec545046938ee34783c28393072405280ea9c7334ac1e14e378a220cc25ffc1a917fd16062658580933304d4099899898cb35fc6324e238352388a71ac1191c3538ce0ee8242981307046044581899a1602718c49308fe27fa717c6210c4e38ba5a7c543069d020e041808103711f665a787d907421f5a162c10b058a09d2029c053066938be68c81fa9c0b07047024d79834e35e22d9c5b3084938860d48e209c5b012c0a148a7823204744534e2b823623aa39bc4890e6d365e0ee81db03be365a658c511196138a628485309c4f005419a4e2583b6086a151c4d709ba160209ec2a5054604f40fb4e23836a03ca710c1b501e1387e16b80c887bb0f7421c46038922180a5bfcb7f195d38762488e1b97260b6c0aa8d908ca715ec3294e1983a6368270bc439086a04fc19a4d7f86160c1c21a45b383be0c2c2d984e8825f0ad46bf81ed025d37f66fe8b229c2b00cc0384e1383ba076c5924dfb858609d2106c20d041631da5d4c43b1bf610d25cbcb970d971b2c5d44e11823a221a301c6030cd319a40bb4e0f981e080c5cd4e0d841e08045cf4e0b8cb20532704c1190f8d381616e8c08969f12fc1d78b4e919f381446788a09c0b046408d8988919f04744674dff964603345864dfd841e1872449c8930236259a30ecb650c3a30825eacc1316c60a0c5e9461d85062f522e2c2ef0b8a187409b446d834e11b26fdc13b07e137ce607820f15b928462218a1080cf019c6fd4deb9942050a6f2c96f1aa225da6efc3bd1a39373e08581b89b9313ec5804da986ba1c326b0c01300d9066e0858d6082fb04640a6417b82f6066c0be4da588e61912604c48b068233840be46618c5a1982600c335018209525e7c05503f107fe10581ff15952d4e1418b5296bf30045af8283179d2fde24b864485532dfc1544b2d97ee2cb41af8c089b0f239c60ec8370232220a5f2cbe518122fdc1ad8c1c9adb01640fb4d639596080c571429d80aa0a72591cb2315cd3586162827a9aa7179c34c4cff8c46177a677c009002201c266dcca703712c9e59380cd15b93366609827d17a52e3e5a88283171d0a7614e81f899630e2c02c8334993f00a456b4c05832a01d25ffc1b501d5019e321806697f7073c17d4bf382120fca5f3c6230bb52f965f28bf306c22fba5f2c35d06e630125efc04f0e5d2c9605c825496432c945f7836516412c961bb835d16492f760d381b101d52f6e1c38cc697a303e4137429389660a4a3a1c4f50e850c4e017831283b30d740ec412189da04822c7c3b10b1d2e262488b888cc30b643304bab88162d02439c4f510e51e9e28487a68c9f071c3274325805e0c922dec2830b7919060168640834b0bc40d24ba9816635b25cbc15b1ac507be09e81ee97270b6c6d4434183820d02344c1d70d112e2e05d8cd896c3069c0d880f0841b31dc1068ae2969f24641d4891e968313dc18a4b1f88b20d4258bc5d71b0d2b6e284850b0c512b562458cee95a3072c6d24acd810a020412c487386ba0c3a433c28715cd217e31186210b6a348a1f4c01302760fa23d3c53b09f213a23afc21900e51d7628883348e53014c0dc41ef83de0a9a389c3af07662742381c20b04222f12376c9e1088a219235dcd5d04f51a3e25e80bb03711a063ae875f09d10a36135828c8cd70ba467d46538aee13a2327c263015e0ecc3358cfc8c8b074c261463b811e11841a8426f8b4e09ba31cc28314ad03f621680fc8b7b03e42d38c9f1bbd15c61d189248aab13f464440db838e036a28fc54f0a3d154600c81268a67040c093452187862a42264c60f094d113e1e18aa4808f0dfc0234273883609ca189c35f0625112e02680708657))) (q (q (ReplayFast.packedGroup 6 0xfc027840b061e1aa435786330d6a1b5c3778329067a0f4c24a8a9b15322a74401875e900b106c68546d38da636343af4803883638023afc6f906d212d42578a47196a1aac36883b50b12295224ac4b1095e1252382c3670e091c36200870c8e1f33cc18a46f98df229ca369c4b50966031c369803f009e1c3c1b383690e0a10041e986d90d6e0ca454f84f915411c3e25a84b3095e0edc367863306522982369c40b0da51c161b583530e091b4e06384eb0d5a0dac1b3836906a61b4c382870d862a33cc1e94705899a1c1427c8a41156e2a9c6ea8ab28e0b2ae45218aa91baa2ad21e9c4b1096616941e946d38da61be627c8a748d5b12d425783b70d5a0c3a369c031005e134c26884ad1482293c07180dd1942170a1c8c03319ae0e4404384610372038c0544687896212cc20085a50d0e1c3224ac5ff09291a1e67983d28a6b1b9c35c433d896a12c429a833c8893051c2244327896a12cc193465d80f60cfa328c3f50639191e02780708b3727442cd89c68b8313f418f45ab883a1b320acc6d30e1d01f664c807d0452056431843c19caa1be44e783a9138d0d0e2e68628852b1704311829503c2096a18cc5590e090c4e048831882b701640ad41a38a56149c27440d598fe07ea002cd210576001200bc1c30232025c0bd86630cca196c325814d03460352002c5751a4234040028d3b0472095c2ae85591b72005a127c84700c61f9a0adc5190669005e15b80171d12176a095c5d3087502ae5ae8283179900162ba84c50b3236dc00240999aba09da002c5751a42074c1278ad11ad636f45a586451b62026425b812b09f60c6c36284970012002c35d81630686191427d831b092e10643628d491a8e372c1898d21055602ac0da8437056e056c55e800515bd056e1e0815b0b562d541418bb28b5703343288dfe849f08c4748412b95a2340417485751a42074c32284b70256329c287824f095216ac0dc80c11d1d16ae2318cf4849f34846538ad11ad619140e984b7092e3a44117824f0372058c0808109084904ae295812a85db35f4375429382aa1bac65c8db2825715d45688d0105d2348432280991b7212dc09584a919ea149c60285f308b634a43ca84e8825734046d884c515a215d412b8237044204ac0da80ab03a636f41898d6b05d234845a5864508e60e7c16a84b7092e0aac15b8cf51c6e1d7c2fe8177084a04441e0829302b626cc4cf886513ce27ac45f82ed04d6070c6f442938782056c2d586470526195e441806310550a4e0df82928c8f23fc0318852852705546c886ea82b71fdc40287c710061eec3f882ed02b606f413582928b5716ac4158853109e06fc72445ab838626640a686570cba1a6c32580d50b561bac04b89aa8b5722944548cd111710f06473896f112e25dc42387e712e2018c19d8097157d0d0e66d812a817b004405e81f902550c4e6518343069d05de2d785ab0c5102665e485750492026469d85a107760f043238d01047a30846058b2f1a0205dc1898c9d17f1191e31f8ca3068702f412c41778c8a3404004863f181605dc1338bf906270c4c3548c9904722b2a133c4191aa905de60c8177068600145b480cd028e1eea0bbcc1917f20d7c1fc87fd13920334212803515cd026604c8e8b184502660bb854d19860eec5e48d210aea09242c18c9717f23a446e58d47063e328c5628b2f18f6302c066809904ce1a1c3234ac59b922c046a3831b0d8a2b140028b0b083219120bbc54d19860eec1e081d302ee130a5a5c72f0a1a014c02c812a8583143c0fc41779d2634842ba85831ad62b44748822119463a540bb8b4b135505de5a584731a020b5469084b702aa33d42f182c10d42199c74b817902ee3a6474dc11f0236212274cc02f03b2302a74bc1bd037e1ef274ac5751a423a446518e949d23095c12c80511d213a565a588b09d2734046908575032e08dc6eb82571d2308542878e8f856e07e2746c7fd1212018c42c46ad8da61ab2745c599098909361748d00816702cc1264e898b92171c2744e5b8ab6396a2ebccfb046e35320a0c5d702813a1e0e882fa9d0b172c2ed4ba7877635ca5b5c1e316d50d261a4839c961b19445864b5396a62e9a00dc01b06a110c62188057066d38de2e5843a9c4f14543144cbb8246096c2bf8e36989336e40118d2d009a096a12ec1db04b901be006801500dd30e626d8e2696ff135c0294b71987230d4624841716e128960378049009e0e6a511c04f00dd1c861738cfa8d9b00f418e45ed8c421672154cb7f197505060a08b17195e35b415445e58c3e176a2c6c52b0a4e17b2276c50d0a61115e29e8cf480cf01142c384ed041e019a0d0c33b0ace18ac2a9847b0bca163439086a50d9a115c0d0838091b7288c512847f11b50c4e27883128b1f098c2c74d438a9a350a1eec5cf07b90fa62e783e8975700ac5d54d6d8a3235b25edc54317b51e4627c879083cf12f40f34e8387161d72738c5931ce13a06005801300e139fe28484fb0a6139ce22e816296eb39cc205840d16e939f607282469cf7245448983ad121139e67078bbe9cef003400a807090eb21d45094e3b89fa370a48cc08f08ce058a2b8c91512320eb42b84c3998722dd42088b6e987310542098c389c1b165c0774de982ae0a4a508c0b901d5144e28981f490eb284443a8ce9887e21da508c4451421) (ReplayFast.packedGroup 6 0x1e645ecc4430eb5193e04b864e979b0cec6624ba1837a386a0d9c1b30c512e6600e800f1bed1b3e2e686ce972b187c2ee4b2d832a10921cac307061215cc1dd8394964308dc6a7429f853e07e258ac09301f12c2e0e58da09603179c5214acb8356344a562c1ab1b412afe2ba85f30b3d15ae1a086610ad52aee17482468c070aec382449b823e16e4301415d8936057255cc57f060e0c24062839c88d7172c6bf415d82ba11aa55ac0c519352aa615b82f6854b0adc2e682a503522c22553c4cb09ae149c35541999ace1b340cc4aa19916361253ecb211659088e111804f14fa1d7405c8072953f2a7c5b4828116ad2a7e13f828917b11d766c2875d04b52a661738246950f18a42328a4c950b182c3144a7d9916293e2b480728447088c03947e384c21f8a1c2c3850c7d29360bb83f090e3220c33088fe8447088c5fd43938592090a111c515044613b427c887101ca013c74183931cfa090c67782c919e9290e24581c11ab1145628a85da948324cc4828889146709ac0de84931c69145628a85cb1ba50b262a482c9046928c60278d82844721c41df8bdf1d0a088a517c8030ffe0d7c39ec73d1629109e232842690e3013c0e78e1516c238843478bdf10e2176a055c0ab17f128a629d853d0c511c1e38382f89097132c6fa482f919e20bc08f884a942717342ee49eb8a7615046a749e986d20d5c5f749e39b0a2d3c651825693ab111450e499987be263609d8646924b26341d787ee91b30ecc33048b99b0a328a438c5150b960ce2101cc1f04062e82402c15f094d200e5ca820317e91ffe60382031731141626e85048e7b080c59547078356096a380c3a512491b6605d80b5069d021604282468d6f188c2d046758172096a31ac67506390e8e05d8573077e19da0d0c3a30341141611885788a070b641358cd11b3e1ffa033c3510a061412013c02700cd16ee2a3845f06a1147e2958e888a070c4c684834c84df022c1c4834c800707e468a805104b10006216850305fe0fec2d2826f0006000419686b90c661adc383870b0e02147c2dd45bf9c060e1436280070012379c19a426f8b4a140c279842d07ae1b6436b86350e4a16fa0f4c45907e105e6249873d01f2153432f8d69048103e60aa82db02f103d607a81d50b4e03e437f863103d209ba3afc4bb1add1c4626785628cdf10a458f842486070bbc099866e85a30b4443d886b074621c2168c30305a11c361d788d88e0b0ba417b46fb85062f22324c62b1b6915a60e78b0881b302e45928259037215f45e740af84ca078c05785690e3e192406c46f9856e17342ef46e589aa137413d813c8dab14fc1a846d39bd606e2368c4df09a2158a12ec1dd04b91b3e29782b90bbd1ab62e682a48d57348c2ce469f918227dc24589f280f3075c03c863080cf0334033463d897612f41f24405885a37121ecc0fb080a16941ec45f789fa37322f9c3c5000a0f1a2a8c03b01510a361358b93023e0a3434f44ad815e18f2219c5cb086910be2be862887cb143419842f5839e0bd2167c8bb12f20464430416182c217ec167403f8bee00fa19fc409067d06be0048550807f12d425789d50be600fc25684af073e06bc185844907ca1e743298433085e0cbc2cd86288867194c1ca839b068e06d409584e8835f12cc25789e30be60e7c35584330c4618841c781af087110ce1cf86ab065e0c1c2f9803f095e10cc3ce859a88670e7c3558647086612b431446ab886e10d40da8623073519762e58439035232a200dc01b09d1191e2e584388be717cc2fbc39f098917ce25884af13d1173e6e180ee8b3717cc2fb84e88a4b02ec1cd44eb89ee1c32224c4b3095e278a200c50b0b9e13a21dcc03b010e02a21dbca7908221b8c36b83d314d50ed6535841914dd0d1608d8604867f103c526415987a61b643728410818f12d4258807f0a720d1201fc03f09f613f41cf85a3067e00fc224858509fa13ec1cf83b714f213ac266803f067e100422484fb09fa031c2c2836d06ae2a045428cd702b2125c6b34159895e27b2063c39f0b46161401d84b5095e05645148525076a0ee41b68357018e29bc532808719ae3754054849f14d6126c1fd8a128a4b1b3c36a86330e220c9c2928a6103fa191a0acc4b5095e034c10783b902b21492224c4fd14e9104625984af088d100627e84fb073e29d451a858506e20ede25a859a867f00fc27d8a72807f297453c803f067e0d9c537439186520c5219fc4eb067d00fe53c84eb007e0dac19f403f807e29e42758a35076e100438683d3004a00ac01886d90c6e1adc3578327061e0d4c26984d1099a12b45148a4714c229940278193010e331c01180ff07210ede53c8a35099a13ac5358dd514ca0d4c19fc4b3095e102c18783298522111a03dc4b50962197201fca79007e01ec27c833f065228a435586d10d521ad426684eb096a12bc015870d0df20da419e83b7019e28d45358dd514c90cfe2758a2900561bec3868cf90e090ca635786ef065228cc517836908221252194c40b0d5e1bbc27586f906d2125435680d3150901ee2758a3100f62adc1b384110d5a034c543407b89d600ac3868ab3099e12cc257807b100a293c20b83150d5e1b9c224407b896a12c422c8aa706a61bec35486b5067a0cfc55d807b00fe290411d8a7c807f29e437c8369099e13ac25a84b30da6)) (q (ReplayFast.packedGroup 6 0x29b41fe84bb13b1049610a8124835b06b417c424b845629c41e7827304950ce619c828114f50d566758788867309a452d8355045629c415e8a7b032a09cc53683fb097228dc602841d14be13dc01784c90672169c53144c9800e360225cc22b14e209cc53683fb045629c40ca84c914ee09cc53684b9097a3014660841d0026297c19c8a6301fa18dc357887319ca299a2d3c70f01f913261158a71096e12e426445218c4a177223fc2831a690ce625d84bd0a1a0ce223cc035024d11de2878530884f27bc2138864889f10b4656424b897212ec1aa824b14d90a662d285a714da0a6452b44278886279a115c1ad05f22b44174822b096e12e41b78a0513fe11fc462436f86de232423b88c286df11e42458a0086ab292431c8a7a845708ac35584b7097a0dbc1aa835b0a42109c115836f0d5612dc25e83c306c60d543d1442784561aac25b84bd07861dfa115c4b9097a08ac213834a86df1aac25b84bd06de2a341b3844e86df1aac25b84bd07861dfc552855506de28ea355c2bd0f4a12f425c86ab06961dbc6a3878f151a2aac1b3859915491dbe3b78a3b0b320dbc55247a5897a12e4355834b06aa0d8c1b0835b057a1e942cc876f1a8e2a5a3d2c6270b3e2a443d1c555147d1aae35584d509c2137418c46ab884e1dbc355878f15560d6c54b478f86e60d84546477f8efe0db41b08aa48eff2aac1aa8ab08d57133427084dd1a8e1aaa3b7c76f148a0d8c555476f86f20d8451d4427899a12e425e8ce5069a32dc2138a9706f228e2213c37306ea2912210c5c90b8e188c18c8db68807117c213406b801201aa0cfc1c50232122c0cf8d9280df03ec20183d6802b1dfc00a806f0f1e10843b7479f85ce049a3cdc23d07911b760ed86dc8f330de461b478f83be007c0068b230f1e049a3cac5cb0bb91b765cf876e80db06f47224015802a003415d806d1c49193e244864e8d97374435a86dc88f71b2c23d478f85ce0f22394c0570e51126e2f3849a873335b41cc815a871f14fc27e850d0d8a001c0048335066e0d441c784010b3618a21f7c41b07dd032e24b84c30352032a3c6c54909d11e260148de08a231444713400f801e396a3c3c00f154d147e007851e8a0b003c282401b801e006a2cdc00f0b35100600784008d57003c3554785801e31222c6c00f0b191de60078e888347003c0d14319801e0c62329c00f0ca51dde007885e8ed7003c3d34769801e36aa2e1c00f0b851d9e0078d228af3003c2bc471d801e1c723b1c00f19ed04e600781388ec3003c6474023801e008a274c00f09d11d6e5868b2e8ea716bc22d83f28ea3094412146fb8df62eca136c26d0c610b8e17181268e37172c2ef45b3899e16ca203c409080d11ee23d8bcc85cb0b9438d403f807e2a3a3a7c03f155d1d2e01f8a688e9300fc51e4747807e2a8a3a2c03f15591b46007824904ba34b2334c2db0cd116ce26b85b2861b0c3458245778aee14922e2c4b30b8908165c68bb5040a2b3a351c0bb0ced1a0626984db0a6118263048bca879333ec1e4461785760bda24dc155093510863a580630ead0f26568842084bb1de40ed81dd164a1a043bc825d0c2e1b441e446818ef21d1c3518e130d021d241d486d10ea51a8e3a386a30ef2077c0ed81dd1b72095431081b103560b4c3a2876b05f21da456882e90ec619843bb47458e8a1de23a4c25d03b6077463787ac8e8f185c3bc86a30ee61d160ed81dd158a0952368c1db03ba31ba351c77903b60774637877904ba384c36886a30d021d4c1d487ac8d47077c3bc8db90c4207740ed825503620b4c3118d971c2607f40068d3f177e1a8c13287490e8e1d141358bd28d47077c3a987890f0e1d8435187848da31de470986170f6a1d441328681177d1a8e135806315f11a0630b877904ba1a8c34087508d47185c3bc825d07660eac3d54681874e1d3a12ec0c50afe097230bc7791c26076c6c281dd18de09540d58da68c130a0c5f6414d8386018c0a64607837a382c010458f8c12185c30344f1857601ca271c50f042e346a26fc9ef1c6222ea26cc4f1178913464ed89ad13c2276428189968947003c2fa85f90345101e20583fb18d50fde204840707ee31b2235cb3b18ba05b45bc44219c9a399a1e8cb3318620ddc620439589f2158a185c6210c290c2616f82f6860b0aac690415d8ae61672010c2db1a49003e235800e803b2e1c5be83fd18d5003e00e8bef02ba1ecc0e6801d00420c14007830b08422fbc0ae876709be136426884e30d0200740108305001e0c2c3d7812902360c1e5c38b7d07ee2dea0aec01d02ba1a8c3ad415d803a07343cf401d88d61e645ec879f0da20c246d8839508d61e6400e800f173202a40b2815d0f361e3425183070f1d0c26235858f0f310c1e184830b07a20cec183840d17011dee1e183cd062302ec1ce4291889a0a4418846d197ea1b443cf474d848e090c16f82348da31b443ca4307860a0c1c184830b17f11b462c7875b0f1a125c1fa8db1072a1e6c251878f0e9a0cec04b8b428b1f1d6c1fa84a1092e1b443c6879b0f4a1e8c2518553180e0cec3c78ab91bbe1dec2c7874c96870c1c184830b168610b45a2479588d61e62251c4a30f291d9603180ae8eb71d943ad4c07860e0c241858c068ecb11043ca44a389461d92603cc75085a31ca5fccc63085a31825fac46b17df) (q (ReplayFast.packedGroup 6 0x274c4d586611161116e0468234877f16bc5e14393897e12041c940538ea610a200dc4bf0036014c00684e109a6007c27283c90d8a2b4416f8127077e165c21f85fd061a10a43ab84450f250efe73b86dc861b12ac22d842480a7014c18685d719950c3600d805315a21214295830d0f0e165c21f859b149a17641558cfb05be165c0e783bf0bc6037c6a380a307f610a40848e170e6a13444b945e38486332405a82c8890b0c34241cdad0bb50426084852087271a7c241848511910c3600d8599008d014e0298cfb0036039467785970b32138c693824b872610fa029c01b19de039467d82df008e167469d8e3d0485011e2ac855d1185006e00d80471cee30e47118e370eae110c3cb4047803612fc1558ad10bc603bc04e80a30b9e1bb429585270eee18842ba85130b261d9c5a78cfb19aa0b7c11b876900a60fa4402815f049629240238975061a0e8a3bbc5e301de1b4c2cf46ed81de168c369c23d19f5178e7408cef0d6e006c5ef85e30ade1b4c29587670b26372c56884bf169e33ec16f82750eee0f845f283a28bc71adc00d8bdf0a4e14ac6e58cef1d022b4425f859f0a9a156418c863f0da633ec0bb843f08f20b5411e8425125a178c2cd84ab038a092c1d186ed0f36356235bc6b70bb51e6e52b8d1110e50c361868afc8da714ac3698e37014638821d1ca3910b1006e1d18b8b0ae61c3c29f85a1191a149c2ec83fd14da03bc3cd801a94db33bc73b859b06a11d7e3af836e94d3163421f4a67809a35e435d4a639b9e09d252fcbb515a608045c84a5b8aea144a51dc2c704ed028635d81f68137026c05080228b5f25d4570401b8b36151c00d835119ae16bc0088c530c8e0cda094c0351d0204a22d3c45103e9100e1b785a702ee100c51d4a5798d2344459f4a51922e244c24588828ba7121c2e947ab8f5606e2526cdb1094d292648b88e111ea242c47388ff1226243c316856d1aa5011e6128c43185e30fc61a8047187524be4978841088624ca522c429084a061c22e84a68f4f11fc3d34339867231da2e9c4931111078e48481e3128d146e2e9851a947f129c59684a4947b0f5c08484248d7f30b46144539861a2bfa1bfcc2706ba30aa023c3530a7201fc1bf86bf008d078e0f189949477151c2fe4a398886272a2e8c51f0bb904f627485d1096e04f251bc01103e528ae41b8443121d1d4e3a984248287172c0a14a299b5a177a26fc24b09bd2896394836b06a62cca502c03116a928060e187cc93b712dc0d1425b836a329c12d497584022e721f0c3e1094d17e60e78d628beb13dc6a18c2285a70b4c2fa85f8925b109439a885a924f021c1ce48db8a1e0352467c6230bb904ae286812a91871de42ed487386a62d1a3d5c0110f55217e12588da90bb1aec0f9483d81ce037c0dc483b84ae096402887b4905f01440fc47bf906e244c222890c8f7320e4442811911d109762ba824904ba1de41b747b588a207e2209c413060d1d7e3af85d309d11ece221885a8bf317e427445d58212345a2e8c5d50ba213a23d7c54706dd1eb644b897d12f637944b847ab8032050a306c8cf105e216a1adc60d06dd0a7e28b829e831f2cf41ad8c54827306e409c80d4830b063c0c281b88f4f050c0dc435b967a31741ad8c588f4b1de420e40f1839e03c23d1c10300451e463c887a30f72047c3db47a3823604743e247918f7e1fac08c87ca850f0a1c5e4478f8c46167a29ac1630371111e29a84468f1b243c4898443106d1dfe25b82788edf166c23742cd859a08d23b1c4a306dd1cfe4bd8971074e25e2394cb3118660d6461845cf8b9e168c6a38dcb01dd173e2aa84fd0b9d1c3e1df8caa8e0714bc69d46098c122d6a37fc52514491b4e2008c648d77015402881b88d5713bc649464d89ee34f231ec28317a10b862f882e10c2918e604681b88c531c741ca429981c6037414c81b88c4f0a941a184b70f1905260a4814b028e2d620a4cad302922b1a037c06f0e5114460378510871f01bc1c7409980de0262312c06f1451169e0378a868a4301bc526450780de2a12280c06f0da5036603780d8885f01bc21744bd80de1aea041c06f010505de037817681ab01bc06a445780de115a1a1c06f068512ee0378ada897301bc3c844b780de3572084c06f021111fe037864c88eb01bc697445180de3462227c06f0e7d10fe0378cf4883b01bc3b143fd80de32ca1fdc06f19490f5e0378ca086df01bc31441b980de06e219cc2ab0e060834567433580de05dc5f9432d865a0cd44948443124d0cd6222892c865b20ec41e843f107d0af63bc85dc853301bc0bf8ca484e701bc3948334849711d41b74217809a085c6ab422b89ae133c29841b78a0e1bfa07dc14701f506b6735843f088a2172037c06f108e01bc25b84bb08a225d207dc4f708fd0116022807880df01bc531863d057901be12581ad045629c453d829914da10b41fd806f14be06dc35c863707ae03ec524841d180906de1398a2b008a092c536842d0672295c0d685210c4e06dc227832d14a20af42808297042a04940fa80131bf60962037c2731456092c536842d0672295c53d8299035a14841158a7117561aa431986d7089e01bc52882bd149204940ca84c884e709cc52481ad067208ac5388195006a14cc52b4273849612f40888a6d057a2f7c6e5842504e610b453142738496) (ReplayFast.packedGroup 6 0x1e7443a402d99de00b4038ce8108f202d403980e9006a01c423f818105f100b60168dc3099a3a0471d80371b962f9c3c2874c858709e413a877f058a0a8c16180d883d32c7c26e81e8805b01cc5fd8b75149e3a041e8802d00e602d436e885b07da0ef4695847501e216ec5a7843f06450fb61e189c901e20d1c2dd838706de172c1f6404d809a2c921e8ce81005a01cc36e8a4f064613e44398e4686472dd42e98972805b1b74191887307a23a041fa866f01e213bc016879286470f447408e85064603c42174323884a10a43378459064510be21784ef8b6628e21e8ce770dba0f4427c88731ce214c43bc84290a0e212a1e8ce8100e602d436e84ef0a2a3a141e8451597ce03841e185150739117622e83f28a9715c41a8453585e60b7c29a40fd97762f0407e8bb287a310a425087110ec10d1e1a38b310f3230d21a3c34706e60dd459c4347988e0ddc59b415f8cde109426e834707e503c646683d0816b02d40398ced02be152c07843a78f22099430640b580e603c405a83a70c7d152e05a854a8ddb216c4b981191169149627c8e7109da1492143c287176918fe31f815e8a97090c2a5874c8ba72f9c3bf86fa8ae3150c3d7450387da216a23acb75139111be5f38524805b00b4018802f161d10be217876f177110be5ba8792873323a41acc93704c22612143c28716a90a761448bc884970a045e94217885e0a7423a415f80e63474039866b00e6085c12586dd1462372c7108e3708de33b437c8dbf04862fec07880b5039e0be416f82c9006e38cc3c782e7055639040af880506b224bc48e85710ba630321acce0f06b20b441cc82610a0511be039866b042e28c46e5807319da1be46df8b61039e2fec15580f1016a0be41258e211c6e1b7412182df05ce0b241ab891d08de39e41cc858517890e6642f89850732280a351c3430f69140e4a9844312a9092e71d821780e6092c2818ced039e03c45fd821705f202d42ec824305be38f43cd4503849601cc36e84f90d450e661cc887710a221f442b850310f10e6622189a91442235c73089c284970e6411180731c4238dc72086ed19da073c37c8bfb05f20aac33582df1492092c1d146ed8e7a01ca1ccc39900e6388471b86ed07451a8e5fd84571c8d0e661cc807317be0e9e05d80f087330e6437680730dba24244e789d11cf20e9c4e38be70d450e6637680731c420e6471b83a28e7b33b437c8dbe87470e8c4e743599c1e1ffc1ac873c821f040c08747e18fc223bc3e8826311bd1f863f0825f04ca24ea3f0c7ef04c21f823abc5cd0ead28e6309827a923b247448f4a258566216a50ac5cd0c49282e4c287e90766260a3c9ccbd0f261bee37d8b5486af28541ab8a0b16710d5e1b883571665285659a8c3d06ca3112505c35918810e861d08a0a93d3122445f49db90e60e524eacc5d169a05ac5c1497596322ee41af8bbc92af278c0b048cd919a35c459c48cd86ba2332496caa11a6d24a668b8734919b0d94598487b97f601ca439c4d5099a14c23cec79d19d221ea3cec44113a91e6e1b7867505911e5e08d86068f272ee418b8bc91b8e2eca2c2c585178d058618981611bd91e3e3b480f08b6b188c31085b50ca51dde62b89ce80a7014c21f47738be20e52016cb31005a2dba3b7c02f16311d9e12f826512ad01360268dbf01721d02388c4dd0e211d862148425092e0fca3abc2b71c95126e16c849a851b16e414646298a7a18a2282c4cd0a090a4e24982928b6713742d945798ea615e22d8c5b114751d4e70980148e53116420c84cd06a2006426783f08e1f145c1b744ef8a7e19ba000c4ef000101f60eb807c851b0b6c146429385b60a4a22bc53b08ad0e4e3ec891e82530e4c09488cc8ddb28943948c3d06be2cd236ec01b00e501ae019806b01511afe48b88ff110620dc60e8ba0895705546c9401b8ad2006a240c373188511c64b78481139d11be238846f083212aa29cc2430c2608d2209c54904850b2e165824087ff0ffc2098c6c86ff0dfc4f486bf040214e21bfcafb182208041bf436b86d62ce46a58b3486d70dac619837718890dae1b8836b186d184e12182c3048d178e65182428b9f077c2c989da89cb12ac253845d08490fbe23883ef0edd1346297821e891f05dc21c44218842177a085c10b03710fa63c785dc8037006c5fd43538bba172c3c6424b9cf21ffc1a988028253123c2498a14821309d41f482768037006c2978108803736c400d879d09a204263358cfb1b62006c3ce85cf025208dc6a68d150bc6092c38780a3013a02946d8801b021218842cb8b4f05be33543b4815f1176137c2724109814602946d8859f01be039c1fd8d470a56149c21f859b094e10a408487351252285446689f309260efa2f1c1290b9e351c05180a51b62006c07180dd00e2012c0dc8cfb07f6291425589ef117625e45c489dc8baf166c2da45cf8906092e369812999f6173c094824b1c1a10fc66585e28497173c09484e319de349c12182df1c7a092a2e7c483025336c400d85590aba175c29385d90b32164c07785cf1cee0dbc0d18ad10b3605dc253841f02521cd44ee45d79b62006c2eb804703b62e7c3b945d78aba156473b88c28b1b22ec272c9ef10c2266c4bc8e61135d13863b0843889a714bc268401b8576006a268c4210bb512161e4858d0c25006e335801a8903))))) (q (q (q (ReplayFast.packedGroup 6 0x15de4be8979112e2c044b44217858a16c410b8df08a4b290447d45179bfa1bea227c6d104a909fe13f8b7918be0a0c62643ff87fe0b5c4e2424b99f6145c388884b095a0f3455482bb15a2149427384c9049607e42274525895a0f341e28524895b12b464183b1075a201a292c3cd01b613b4473451b9c6e06b228bc55b0ac20f2446144e38fd22614131893685b3138c16c44ef98862d340668b06816f074407580b709dd14566c28675078d0a2668483131569029e0158031158d027e62d8777075a275a011c09f014e008a07fccc11cb203fc080883c850334240ad857916fe095213fc27f16ee0a24628427f84fe0a045c2450383f60ae40fb44ef909607da276cdf3177d13a66dd84e9114e22fa274c2dd05ae26ca272cd6d03e6144c028839c85b3232416c88aa89c70b7416b89ba895b321c4e8432b878a0cac125448f8ca60f1a237ce39078d0cbe197851a88cf24d4423897b0fce258c473846183861d921d7c63b075d11761f88438889f239c21d8c0e88972d0427b8c908497092c5f4443b92f61f9c1d8896e87f3004c58d43f787ee0fe221bc97d0922225a203c85b121a018c40043f9880e31c41fc8c78825304a434f410d821a2462217cae7184208245d142f185e212b220ac98711320b6c4b542a384ee0a8c04c440188ae0e521ffc8dd05b222ba125c24b18250fc630f86230ebd036e06d8a0a878b0f145f440db81b624921e2cc1305122d8a0aec15d0b4506e648988ff122e0f8c441415d82ba0f12037c06f037209cc05f802287d7022431c43e5820612f2061c3e5066e004406186d50ced0fa647d88ed055e20fa1d7c38903710e8600d80150ec612f21cbc57119ad0e4e429811912d10d4e0408926812302444ab434f8326357a045c08b06a10d360df87c0866b071c0e087b685630ac41c942c38586178400d80150ab21742161c21b058628a2196c0110b75020e04180a885873484161412b825613a4200848e864705dc1f5430791da23c443f83e311c90bb64748901110a248c330891e85a307fc3c642c3803600543c382d107d2165c00d8015172a17741a1851f058607d2168c1ff06a50b2e1058adc858708c40014187962e061a0d6c1ad0a050ac63ec87010fb9058e0098162855b245c6a88910853b006c1e24285850a2eda14cc2c103fd09ee1cd82058186355a0ffc20503fe297a111c9090faa0ebc4894203972a0d0a001c50f0005068600586c4833700440098e7300dd058e00881630d7501960158064830f2f3c21d415f9aae004c372412399162f3c71b40e38216048a06ec0dd01c60ab4159884e8263006c3f3410b995e322c21a84370a2e2f3a074c4fb09d9038e41b82af11e9038613e8bb281bb258c42382b111cd036e1d883ad0fd9013e08f811d105900b654f8608803b00b470a804b00e600cc14c802d00e6039468e802d1c2a013c00e8dcb009601cc072801b0066112c71b8be70f1a0e8c37f80e91cf10076016807301ca347400e40b588521174212401d80e6006c05a80db045600b470a804f009638dc05280e308fe0374019844b1d021d5c67d866b046e03842728d3f0baa00740af40db805a01cc0728e15009e012c71b801b0066112c67d823d046e34fc217878d1c1e080c1b48802816b00b403980e31c2a11fc039801b005a00cc22580e501ba3854027804b1c6e042c11588731d0233bc5df83a301d20e5c29285770cde036c23380b48217006c3c683a31cf211bc074c2d119020e8462d40e18852109452284a707b61e9a05ac735177e02d419183ad141e2eec2168bc081b709ec0cd82ca816b2ee4502879280e305bc06d405b853a2d52026c88f04c2231a01bc107021500b6038802d00e633bc01b844b1c76372c6e184cd17ce19d43a6402d844602d436e805b00e60384074804d03420ef46778e81005a21cc115834f10f63404322856905560b0c23981870e6a345c1f88e371cd2359409889db1b1e29f417680ab081a21644e989ab0c0e22c2176c8991092261c3cb896a830f19142398cef10e60d3c740822310b60bb43d3818712e622d44cb8d8f0cd606f408c89ad1c922782176c64508e617641158ba91cd235944ed8d8f14fa26d44fb897f13423984460401d803a0c1c20a83fe805b06843228d011a4201cc05a8e8119de013407480e1005a1b742b485e517ce176c22785c70b9619d42ea87a71c5a1cd40c3853508c210bc517890c83430684039866b0dba293c67784e310e613bc1ca874c8343293c02680b500e603a4070802d0dba17945f385db089e171c2e586750baa1cd40afc32d0646098442d895d0886256a026c073016a057c36e833501d21cac4ed887319de1d3428a815f00e602d436e8335084a0f3c074872b13b614741de8cef1a56125c1a68473199e01341108d8f14fa06844e989ab132a216473088b0834306844c0898705da25aa0d0c89f1146226c45081a111310cd60af80731a56125c05a80e901c210945f38e85066914560af8e8104461b7458b86f904561d821f6c3ed107d13be05a86dd1b0a0f0a22acb5317610bb60ab82ed08a911d64be896907c6225a1f6c3ed1045057e0398569016a038411186dd19de3a041e1815f10e6138c3378d85073a39c43a6415f9d0a2f9c0af839c885f27444848261128d0fb641988350cc221021e8c8f71246221414689008647) (ReplayFast.packedGroup 6 0x2bda0c0c01d0585042e05c809a820304040c0410382060b8c6c440cf819e384443f40cf823238aa060c5e7037a055424883448123123432440478006006c00a8046800714bc001801d0121000e2ac80cf018216642c984c500060be40d5839b00360f04568861f0ab2157c2cc84f9002a149c25181a30b9e1a9c274847101a2063a001c599098a2b4436e8559019e187c2af80c10b2613e400d80150472149c0d185cf0b3605dc06882a509be107c00183bf0f7d033e00d80150a3e0ff2060c599098a0302061c3f1086a05dc0d140c18ab2157c27c801b1aaa0c7c2c980150a4e068c15e8177087e108c2cd8ad1094d024628684f90b32164c00d80150632157c2ac80c11ada042c16180910662030c2cd81e68123171c27c8015087e05dc25b812b0b36385c32e81b50cee37740488a3f07ee107c4ee89e11002272424380ce8217143427c86c51aaa001c397833707ba06d41c7867681831334060817702151c1e265850f03fd193620b864c89ab085426a470188b20c4a02dc05b176d1bfe35d82c08c8f179c16d8a4289ab13ec23b44cf896612c44fc40279652305c5fe8c15004e2b7a265c1fd003a0ce21fdc19f07f50fe626784cb07f2381a266cd8516950f0e10b8cab07810ab61dd8caa842f085c5df41438686050a14ec29d078508ce28e85e0832710542e94105803a03ba00fc19f19f600740c98bff0f3e04143238a2b003d064e67d801f097e064465f807513321e3200fc01f0c8a04440e7883f05f22b4444481930cd624ca0c9c1bd056e23ec4768d991c920b7c482409b803a03ca00fc19f039e33ec16a8c05032a049c1fd801f017608cc0c980df01361e32119c01b0465064e0cf81cf19f606541fd80bb180a0b5400d81930467125c25082ac832733ec0ca801d01de0e7c33582df0bf103b60c980fe8137067c09681cf131a191c21981270ed2015c04d86e501d9067e0e782f905aa00d46d18039056e174c38086ff17ba2ffc3478ccb001a002433582430e9a0b7c1198ded09aa133426e85d90b962e7c0cf801b05591c0600d803d00bd1bfe01c803d0036017c54c441b9c76017a096c41b025908a629b822884671514119879a8dcb368c00e446d85d21c1a065c49707b6032c261861f08d90a4e48488ff11061f5414989168da30a2451b8350865f0cbc2cd46bf9056124c432434f9abe0d3c0e64175837e025c0ba4611832203fa2f2c5e50c211a7e3158d9c87cf0f9c254466f83a202ec1de80f28ca7006c43183ad10c118fe27e805e8c7317c4731400180022f0220ac62116410b6616c84148c3b21cc34084f91ce2276c3bc85068c2b26244c5855312fd182e4be897b0aa625ba10bc217173513fe27f88c2885f2c8c30e8209171e10ba288c511066d0b366018bf083670c4c227408f870e023c30581b2811b02340d98549059917d62fa8cf08b031604714460b88d20d42304c0c10511181e45e88bb075a22c2032c065005637e22fcc57711cd175e00d8d628ba72f74665885c8b6724542a98916855b242c48a8883055a24221a6c1bd06990d9e1b38c3689c31cc456b44d989b22ee21efc01907be13822d8c1ed1b0902ce059871f101906060c0812684af344c41782568b5b2efc165c2cb17c1156e24986688913122c24488128a631f343e484870f9d145e22881fa89df083c0668b2a88b707d42898d050e1d022611a845b01121eaa1f0caf7041e313a068c4a707c2175a067c4ef01a2033a282c20f158d13b62ad87a4865f15ec19744db89b61e1a272c7530a09077e0ef87a28937005400d87a887df005400d87a0861b005400d8774850717bc18640f5850603d20cfc59b07dd05be16e819e8273076c09c40d382de2752068c0d301a22b0a19ac1c5066900de01b827488ff0f34235c4ad177d09461288d56888722ec45b84431055113e6458ab509c910de6428bbe82df05bc23543f39aaa017a067caf1019e2cda199c2190039017e15d801d00bd0cae70384d716350c2e3f3897b04c624d2170c18b030211fa14dc00b1ac10a0614d82c706dd0246048823e845f08bc227426d842a11da05bc41f016e0fca06acd0901a9030665d80c1018a0cca06ac28102b6132c600405f80be093406a805f8802017a125cd8915d5085e1008adc82e330145ba416f82de05c458840d580be0ba415d80d5042e33ec185861505c21c1c2f582b7079a12b41958466842f18a430a40d58576017c27c860b097614c205bce4f0851025645c8dec80bf092c6808d9503a60b5411e82e905be017c6658bdd1096035405b8b9f122a245c473888311fe24240aa84930c921cec3338d93106d017e15b824b1b2a340411e823905d20b7c70c81d30a9a017c04a8217173e074c27684c4842f23fc47a826b1b4a1afa04acd0105d20b7c0e98d95012a09b45cf82770b5a085a136cd9500ea145a04ac7d5122a245c44188ff121a18ac0df849a80bf25f43c0877d0fce25ec4738963112e25a43158b9f04ca094c5dc876f09b210dc1fa8315159e2c645d986a900be02541364437912e06fc4be8973086e19a408d884684a737c404c825314c513b6322849710960f1c684816303f5092e125823d0bf213b22bbc91710e2244a06ac2b501aa0872276c24b05ce0b7c17482d5095a153415d82b70aee16c41e684ec8b6320dc48b88f5110629442bcce6111fd)) (q (ReplayFast.packedGroup 6 0x3245448d891495070e382804d1ad60b943898705009a35ac690847082e7177c29682bc80330064117414f8556177206cc0d90386053c409892304ca05cc503414f82e6053a0c7c57516120774565417381b201342ba818f0a56149c3a981730be634246c2823103ba322c12e859b051105ce2ba845d1985053e06c81c3009a0e646b58ad105ca0994463898513723a5c1ac40d98386063c02680b90dca33745fd81cf199615a415585d905f2024c16a84150c2212ec1b785651ad6072411b8a6304aa03640f08123029e05cc43788c9130e269c4dd811904d62d5a0b9c01b132a272c0b9862b13a105ce2e281370bce1a5c455885512d6199c0de811902e50a8e2bf809e838719ac175818f009a0a8c0e1857d1cde334a0e1c2e915521c1421f846d0e3a070a151c7530aea0daa0e1c2c11bae2aea0c7c18f03862f9c15181c3003a332c02642a3809a353c11b8cfa8387070c49182a307310f460238d3a87331f5c026892115a235ac41c8885120223a446c891f1a420adc32288f708e639820e1c04d05462b446b582e504ca281c43688c7137226140e1835986b211cc245864514050d6643681191c92386c1ac89a485cb204c3de87c90ff21fa474b811905ca392470d87f306b309a415242e588e6122c322880e854701340698d3a831f2f9c0c7855f0b39063e5f3804d0cd60bac00e82e505d209343828aa9055602640c787d710722214480891f11d21ee447b84af1c3d063e1518265118e26e44368985134a018c16b818e85471fe43f487c90fe60b5c13583e082cb182414e404d82ca013400d87fd1212097c4a34165809a013e2c1849b09a50136026804f10221d9c4908165140e138c70c8a0305462b4446342a3837e122c6d08617057621b40d482df023226e470d8e6104d21ab44d24165809e013440887670c062482027c04d009e1f9413288e302ca180c4ac4165809e01343f2826511c6138c0b28ad1111d05960b2894305be185a0b2c8d91c322552027c04d04c609843eb8ad10f92013c16a82df05d21fe42718813057618ac0aa85e71a42203c0e086610916162430281190f79013e026826304c2185c3eb404d9b4601346d181650cd6013c151835907a20e6448f848b19f615a416f88f71cc224021ccc26107310f464aa848b19f615a416f893d1cc2250a1ccca03091633ec2b482df134a39844dc435987a22562151c3591b4623a2027cda30732368c743804f003a19bc6c7866b07ce238c2b4856108b60a8c32343e79b46059408c8e87009e00743378d8f037a19ac1e885690ac2116c32284730546191c4808e4911ed0a8e2ec858105450f4650382611245013e0278da3009b1c840268884809f19ac0278cfa82cb21b442282611071013e0b282df009e0f444a889f504c2368c48d43d180ea073c5b48da117f615a415583990b720f44503826112b1013e0b283e710d2013c42443e78232046c4bf434986920f9c21c46778ae636da32ec01511850dae534870481e30d1c07883af06d5195e205840d16d10d160fe834504ca1f8a323c1fd003a2e7a13dc5731a6e09ea321c4f506ba19ec344463f96ce2d542c38b6482eb05d41e64627819e216c411811f1065186e6e5821a84ff12b41e6827e87bf010c1ef87888b9f209443f80630f890f7e32182090d550bfe3ea83a512150b1632b87c6836f0bfc0db42a386de08ac43985fc820f006c13a82c50546041c3474321803a2b220f4c72908320c84004800b03d10d2600583de817f02fc1a4434d83820d322dac55d0c7d092e00d824a82bf057c68a453585ce14d20eec1dd0c4d019620684f51a0e01922b0c1d10a9b125c26145238bde395a1d4c01b048e092c11f438189160d0432383e30dea15341108cdf162a090a19dc5a10006167a0bac573053904c64bc89710e7e0ea409841578162055c19d81750cbe1b2437483810c361bc2278c8e7126a097c3f340838072064404144cd892639221e0c01b0781132e00d82391a1217ca125c6e5049608ec077424b8a82092c1ca85630c7e1782125c24b0c46368c73885da849715842a081dd11861e943bc84bb0a1a141c2f7846f06260c420b7c63f0ac5034e266824b01a6157c17c89d303a605bc1cf84ca88bb000c2d0416f85f2074c4e7885915a222c417b82ab06821bdc37a865b19be25bc0b786171d19034e12582f700be18fc18f8555099a092c3c58d01047e12b41e685410ac60bac45882f901a606a4133845d0745133667d824b8496216400d89d10a9a08f433582e705be274c42588b112de26ac31581bd023219a424589cf1a420aec20080a11211092e16a82e905ce0b7c11c824b05763484238839f095a132e1e08491800635ca125c9d31356179c45887fd0a9a242424889d104ca2b544e7824b1a41124648487fd0996124412f8947000a34241e084708997000c26544919162092e4d5896f09e20adc42c8e8d132a0464564826b049502860e7801d173e332c5ee80a0891b0b7c2fe4487835e077a21ac55500bd0ff60018caa87bb21843dd83b310c50e3e1fa8928825310a409443459012253412f891481cb0394024421193ca272c2a989e6829708440a585228663074c395432f865e124c24388ba865f27a44f74319865e1d7a025c0030d6d01267298dd90092012c0c242e39bae014402a818483cf16d41ce418f84d6) (q (ReplayFast.packedGroup 6 0x355c1608acd069e04f20aec2e3039a375a09ec5970a4e006c00a852b0b9a0d0c58b85dd0b360c8c14b8735038501be2cb852b0a4e008c00d8015053a0d4c09e806f03d6171c05b851e827b008c2cb829d003a0d4c29585270036005416185d903d60e740da851a816f01bc2b885470712347c2e682590b4d01be1ce8ab50409016620f8177016d015e0fa815f0279014602881f103d60e72019c5cd0b4d008e00d80331cb208ec00d80330a4e00540c4817f00ae09cc1c683d7004500ce02384db045e006c0198ccf07763942019c04709b608bc00d801502ea0a740ae8db7071a14ac6a3803300b229a421f8429084a166c218806e80b30b0c2ee80590c3e1a8a117c22f00362b4438b422f9ace011c00d8015045e08ec29785270a56165c39784c104220dbc15683a1083a166c29084a507ee070a11dc22f1d0608ce023859c845f006c5688dd6806700cc511402f805e221a108c61f0b961442100c413068507ae1b7859b0a95072649a897d12e211ec4bb419d8efe0a0425e41858a62122472f882082f308045a8415988a207da017c02f039103b601782f081cb00bc18140c9805e0322065c02f0cd9031e5028bb880f701ec6228367188d01ee03d8c3306da30d203dc369090101be0c284a680af015c009803902fe0624037403f9d3622c2017c02f146a01ec01d865100f600ec18e807b076e106406584110dc61ad403d874b007e03942df8a6514ea031c53740e584662982065c07b1a8e29ca063c361067901ee52e8a79081601ec537803f14ea29e427b8373018e1bbc357830e818f0dcc24a407b94ba032c03d874b01da031c0158031144d032e3a580e500f728d4017c74b14f208bc065802f06ee1a1c1728a79045e08ec065802f09e60ddc18b86af0dde07ac5378a79045e08ec06584f306ee01ec0ac804d1501056625884591399032e17a8159019629941e7819d047608bc01f8a79096612bc2ff837903d61bbc38c872d14a60c4c18c852302f1032e17a8a6502b20bd411d822f14f212cc25785bf064e0ca416c80cb086627ec1bc8211153a108c6ed833a842312cc257849f093a0c92065c0cb04210b662598d031aee18d455982d91459084601f8523045e024c10885e2867708cc55b421189660eec1084329896a12c425984af0652133c50b8a0907760ef450c881b0aa6025c50d82eb11a50ca62df8432864f1ae431b86ef07a607ac0ce4325943e23542a98097143a006c40e431993ee0f6c4fe4179863227ca0acca79045e08ec17a8a8b02f205645498379152a024c380803f04850bd611d82f5045d0c6625884b3095e27ec1ed89fe85eb12d41ea86c30dce104211dca7907ea08ec17a840b067e1b3454a42f594f2102c17a85ab14b90bd62078a4685cb013454142d99b8a2a6a11dc40914f108ce25984af088e0c9a117c03f14e9031e0638a7883d70de424a419d94ca29bc0f48a6a818f102c0634179809a29fa063c4b3095e067201fc03f0e96031c29f85bf193a002436a800d1aaa13f416c8bf70891031e0bc8a3514ca00fc53c8a55009a0d8c2e08d5507ea0ed41e986e10db6195436080c7148e190452c823914a500fe0bc8a7903d608bc11d8749007e13dc03d87470a7e08cc3a784f900060b941ca4233845e08ca03dc35f00f61af4192423b845e178411d859909f208bc2b182e5896612bc3ca85dd0ef20f2400a860f0f6108ee52e8a55009a14fc11d835f14c90b661f88d5a847705e451a422f94aa05e41178a3514ba01341ba8a6e845f017c2ac8a55009a05e453c822f0e9200fc1af802f0e8e08ec22c84eb0e8908ee1a58573067508be02f85590b6a166400d865c83d729e42058a5c833b0ca45a0417982f206743a5823d1a020f320cec22f02f3295411d874b05b20a746848555009a16642ca8093033a186425984af047a15742ac855f05ca07ac17a89c1143e05e456888d485eb006c00a875f07e20c642cd851906a6006c17c8ad1035206ac38b8d5f087a100c1ce42e5803612c4257881f12c2097c30b893085b31d2c2cc84b5096212cc1dd82d91d0a282216cc55f047a1d2c1dd804d0476024c25a819d0c3212cc0f58e6905b2232c4de817914190b662cc8e8484ab1b9450888da845f155402f823d05e908b66f7824283bb1fec3fa8819102e122c72441c98232240c70f88f8826f04ec2e1410b84d62db202ac72100aa073c58482f9127e015444880551272216c08c81bd0cd60b7c4af8945099a254202ac1cf10b6006c05c8da317f62c24085801d05f20aac07582d5012635ac3358ad1047a08dc01b8d09164a1d040f08c8b00aa04dc30688930392046446888c1115a154c1358bd6839322744c5896d0c2a1a7c4bf419b8c56366a09bc093053a38dc2618473116a05ec3318695132e04dc4ec415b85ae12aa06ac0b902b6035433a875d045a066c633416d957a05b457041c392e6101c59141c182322d6a07cc48b03820d0467080f881b30b5c5ad409f8782027a032c14700c900660048018809f3964123404d81b2368c06c82bb009e1c8c382804d1ad6348417281c310da21bc42a8849105a236443541c38e0a01346b582e51a42070c46388c5076611c20e1c705009a35ac1728d2101b204bc0e189a512ca26444d188d9134d070e382804d1ad60b9416c8d2101b204bc09981c3130626dc08c82af04d6) (ReplayFast.packedGroup 6 0xbe467d81ab079a0e6a046c05703fa0144323805303ea24b40468d0119f60f32046c1fd003a0144029864703ea342419c8231125a35ac56881f909922f3c227805705e608dc1d786bb014202ac0868423074d015e028864703b6014c0fe85730b3a15742ac8779011a113c64580e700ae02fc0f5408d80a207f400e8089856e083202bc0530ae601442ce85590c8e076c2ae877906de07f422785190b42039c2af80bf08be17ec0478ad1009a008c5d3801d0e0e015c265832f09d22faa02bc85d05e6338a02ac20f09de061460d405180aa005402981fd003a015c0d581cb03a602241e681750a56149c2cc802300a20adc2ec82f314d210fc3b1859b0132129c26f808d19160efa046c39d0512058412240518112015402b81d3079a149c2958175002a014c0fe801d017a02340ff8d1503ee17340088050817b149c29581fd003a07fc645818f1ad9022602b81d300aa014c0fe801d01120ff425682ca8113015c0e9805500a607f400e82b7125a022202bc05500a607f400e8b0900ae24b426280899a2a0ff4256821680af0bec58482f900aa005402981fd003a2b4417484b900ae0eec26d85730a56008c21f859b094e137c0fe8243036616ba02bc2fb05f20ba416f8ad11612015402983cd0986015c21f857f0689015e0fe822b10e600742fe849708c60e9c03a86ff0279015602981fd003a006c05d856917f6073c33780f301d60be40358d4710e608ac21f8611082a3454270865715a20b7c17485fd050604a41df4053820a07f402984db00aa191c2ce85a31a7607d40fb856f00460a94008853880ab015417b810500a61c8c69080bd05be14ac00d801509b607f400e81ff1a2a355c2e684c900ae165c2d681310186082c0448b5881872b4c4338ac6817b0154029808d85f606ac689801b002a08c42e8405580a614ac00d8015020a136c0fe82b700aa296c68a82c1194e20bc2cf843f017a004c011859b0a6a091a02ac0530036041455f8054811307f4278815d04be38243dd4055820a014c00d81fd003a01542ec82b70a56006c00a84db0046165c1218247087e1d8c04682f30a92022413980c280ab13141e14053820a07f400e8ad101fe0adc02a887300a613240d782c1021e1d346af81cf033e0fec06f86d9009a32541bf410f856e07f400e814f02be04dc642821680a703fc02a81fd04560adc00e810f027a345423b850f0582135409183f900260e3c0a781c300a604e409b815f05462f520a7c01d029e33ea09ec179158d043e07f805503fa08ac15b8ad1020a007409e860d021e25ec591814710c5043e13c8277021e351c309415f803a074c680814f1b4d04f607f805503fa0adc568801d04c204f467d814f02bb210c44681191269053e0e78cdd142201ac11b8415107504f607f805503fa007409b84c5190a085c23b83f917aa04e202ac055029d02ae2828b6480ab057432380ff056e0aac568810503fa007467d81cf0cd6174c16f815f14ce058c14e85610156015413089de8157029431f813d12f5029605280ab1055057e3da841503e5057632380ff056e2b440fe84c903e6053c0e780b907f5053e07f81fd003a04dc6f98c8503a6369a09bc13707960bcc6d3413d917a26c44ce828d13e101b603689f0827325ec13287e681ff07f400e8bfb1a4203fc09e41379a020be40e783ca820b04e409b81fd003a04145fd8d21027b3214165410583fa017c2da8555020a13146428df304da085a09cc13703fa11742ba85930c8e1be42894137808e07f414e8d211a020f1c126823d1096100405040ff97f634841e540e78da2113a06ac0150841032e0118242816f35d406540b58496353a055c11b023e211a052c11b023a225a051c20907bd027649681f281071d04323406b9b4601ac0378083053a0e2c052804d0da602740518093073e006c340862318ca233c2218cfb056e334c16a82df065e109c2c68c0901f20e4a041c01b1b461a042848e6f00d60a741c5808300de2f6c02486230dca028c04e8c650f1a0e8c73a84e0810701ac14e857f00de006c0418cb101be039c02485090c460294051809d01fe04e45da8da30a0608ac0c38013016a06b2041c623029d01be372806b039e175a024c01b009101ae00d804903a20ef400d806f014a01ac6d1858101aa130a035c06f01be0ef405281d10dca006c6d1868104561604035824901060f5c660408383a2020c02a8a3d0ec1020e1fa85d50e6901be0e883bd0dca006c5088da30b0101ae71b8bff027e04da024cda31cfd008e035801b053a008c02481cd1bb1008e02380230e0601ac14e86cf0a5e006c037821d02ba38ba037c023008e36da035c023008e19da011c02300b3011c24140238046011c00d80150a4e14ac6a3859700de02dc21f85d90946166c1cb806b053a0d4c144839d169206ac0da82411c6e020c0298059045a1c5a035c0471a8e02dc2fa801b002a149c2958597087e166c2518a690bb201bc1fa8023073e12fc66783bb0e2e01ac72c8053074210a42158e3708e6096c09e80c709e22c8c01580aa827b057c4b781c90279057e1c880aa827b226c445889f172e225205bc0b71a420a7205bc01b002a14ac29382bd09ba165c01180b7030101be2cb852b0a4e006c00a806f00e604f4161843f14d2166c56884a90c8904f600d806f00e6165c6a3802302ba)))) (q (q (ReplayFast.packedGroup 6 0x3bc17f87d504460ec45d38914804b011401e803912ea00f402284d9006a00940048385159e2eec0a58bc480df15142a4843e80ab2ed40708bc8808b015415b804480ab00d401c80551a4201bc10680ab01de02a473d8d73056102ae1cf80a9806a01bc10687050e4601541848d210bf101be02a80450072001c58481a90136188c3108e71054e1d440ac4055808a00d410f806f00aa14bc04d87051cb902964f8880b04c6253a037c039048e011401a821b03da002412182c9043e003429683430a8a0af2022c06f1c320112037c06f05760112037c045006a087c003821b0a1e07ec6b58035008a087c29780070436143c0fd803900de0e7c0778c85014a3422037c00b04ea011401a821f0a5e001c10d850f03f600e405482210486342403783cb164e0f2c5e987f70fe209ac3f340a9806a011410f852f000e086c28781fb007202a41218d0900de0f2c5d7406f81de01bc05a40a9808a00d410f80070436143c0fd80a5806a087c050c52d001a08c415e4045806a00e40038111014a1c8c69080a10e0a02a4123824305aa0b7c11080ab17f639ec18383ed017202ec02287c28177088405d8133017e02f43ee80c9120902fe48380c90fbd02f611083e31c0a1f4c0668ad2817723ec47e83e311e502e61f6830707d20abc47e88f307c62202055c2c3058207cc3a8859c8153001c052803501421c14690872305ee0bec16f823903561d041618e7b0bf1029601e80a500be000c01e80a500be15642da800d1185029601c82471532009c16f82d5033e0aac08888f50faa23fc441883702660322050c29904190276431844513d9026e55482a506860b1c1f2408d833a2f52045c63b0a96022c3d5406b91ce245441b8917110623fc60e81bd014900de2d98908803f073c00f803705760e7c00d809b017639b201bc01f073e073c0fe809b0176131404f401f8e4201ac0e7801b011a027401b80a11b46007415b8cfb05be007c05480270bae10d45e38553139d02a6335852505d9007e0508cfb05be368c01b808d0e42007c15b864508e602a200fc01f1b46007404680271a8902a647a85791105029631585530ab5028604e80370c560234390806b0cd6006c6d1801d19f60b5416f889712d225e4337860b0f5a03042b08972806f19ac4be808d0e4201ac33581cf1b460adc67d82df006e26cc4f788bf122e267c00f8119004e042a01bc107017200da04ec66b003627c404e801b12f50276046872100360adc67d82df136222f44e88a331339007e6d18cfb056e1c840e7801b033e06bc1fd8101003e06d405c8d1d10ba20f4322864710e618743a640998c4a05ba046c06b0cd6006c431886510b221846808d951b1e211c16a882b0d7e214c2f386490e661a6c04c82b7109d01ae25f866b056e2b4467d82df013a02344328853105601ac330408d9b460074568809d19f60b7c25f866b039e006c04689f1117e26cc317811902aa175c4e98093075a1cda046c1c515a2027467d82df05aa12fc335801b011a22f445485e71162181c1978e42811b33ec16f82d51b46006c04688ff1362009c33889aa811b122c25f801b1cc20234330409d99f60b546d1866b0036239c4be897b112e009c338896e813305546c54095814a1bb2047c8cf09d902364ca899d075a266a035c65310b101260288d56808b2b4c0668b1c806300c464f400f80920114690829d0b2e003c27d86c5000e351c17d81ab05ee14bc2ee80510422355c16f8243012a0e72024c08d00d613ec02286c5001a370c6a382bd09ba0124047809903a22f741018254813313ec362800d008a14a415e84dd0092023c00383c7172a177404483430422347c55a81fa809313ec362800d0092123a047c0450c35023602284fb0d8a003443982bc80d7011427d86c5001a00241e6829d00d60264074887308ee0c443bc83510636370c6ad82d0808b003c27d86c50012351c1238243008a10fc2cb82bb1cfd011631082c900a209b428a400f801e023c25c400f801e13ec18f8b5916d21b14046800b1b8617742e6827916ae052413e8846801f13ec362800d011a1dac18d8599000e370c18f8d47001e12e42fb8daf008a1e542d440999b460f32022c77b097e333c2ee85cd001609e40a483f5004a1d64423844d10562d7c3ad80c308aa1b8c08a8044811f13ec362800d011a1dac2cc80091a8e176421f835b083a141c2f885ef0a1a11bc1448ce2801f13ec362800d011a1dac18d85990012351c007850f0a1614541ad83a919c618e41e6408d89f60c6c2cc86c5001a135c26e87110bd61e94024817505d2398a044c3c70bba34242e68516810b0dbc16384bc80af228c08d884c80ab13e410f4053807602a42aa808480a315d400d801507a2000c2958cc30046014c15e820100a1014e1e885270a5e15d421f8005056e095c2a483d10a4e14ac00d80150aea10fc2cd825b0006330c095816480a30f4429585270a5e15d412b8b950462097200cc01913c5009e02881fd003a0224028864700a607f400e844f011a114404782e905be3414234870705e61aec42e8193013a014c0fe80510c8e113c1c4808d00ae023c174845105be3414425846908ca117c6458ad1003a1c1c17986bb0e8208dc21985010156130c02a8ae515b2009c0b68ae30b0e10b446b408f80a602342bd80510c8e07f464580571a02) (ReplayFast.packedGroup 6 0x12fc030805d0f760f7442981c715a2180c415838110c9018625f80db15a2180c23a405d809e34241108d8503c235ec2d8805d0fe21fdc09982af04d609c456886030d261f1c405869d0dd5017602785b11af601740628ad10576180c03086f70d2a01ac4cf88a511b2263a035c133055e0a542ee4061897e33f4197804c80bb26744d88ad10c0601b445e404f809e180c052404f809e386402f404f857618b471f81c506161c8c02e811909160bdc16f804f1cc2198470d866904d21624152899c80bf27b44a5880680bb1f1c45e82631119013e4d887f704c62502015c02b062900c600481de805f2c645e38365177900b617b8007803e0ccc15b82bb006200bc0168ccd0e6a109420380070b0601740138ace805b00c4016801f06660aec01e8acf004e239a018c2f719f6000c699804e805f0bdc0018cfb15a2014c123402180622d72005c9990b51001e01281ad004a277456888b5005e277c00389490c9e2722003c021000e00bc568807510b6180c6b5800b0c4e23ac06c8902801700744ef802700c6002c577816b00e100860038ad100ea00bc012885b00de277c30b805f129235ac010808d001624aa010c021011e0b6c4b6405f90b601d430b83b30c5e017c1a0808f0b2223aa02fc07510b602344c5892b00c62894057805f16b1001e017802510b62b4403782df00ea22d44ef885b05aa008400382e9137d001e4ef862f05aa05540034021876618bc24583410dee1bcc37a86fd0cb61a6c66f870900c201ac0aa85e711b200841f180f917262c0c686878312ce045c0898dc101ca1c94056807880d725b44c98119055e04cc0a68b590576240a017c02510b62b4403788170f9600bc40c80750f221fac0358b5b0f66205416f81dd00c30adc154402f805e17c456880750f221fac3018d6b0fb625240138a2500c20adc3fa85a716d500be56887fb0f9601d43c887eb05ae0ba45ad402595a200bc01289c8811b234408c898a805f34840178d0080d71f2c16e87ea805f0aec03a824d13be00bc40c87db004e01aa017c2b705760aac03a824d10b6277c005892b11d601ac16f802e80d7000c5b985531391002e013800a80bf0adc15d87f511f20994005c0630641001e38689c880070aec0018007066202ca003c003003e01cc02380150b6a017c2fb808d199e276c0b7884b0132397418f8daf01a61b1429e8a150b96001c00585110f6a074c26286451b4e0e7c133877f1b0a079c0d882d308ce10bc035408d808e0fca001c08d008e017c00185b50d8a001c14f85da811b011c00f83cd011a011c20d408d808e027c0018c0f003e02345df82eb009a16d421a805f05d20c7c1e2887f007a1f4404b8ac0811b011c04f801f00be05bc27e85550d8a0c7c29d854100162efc272823f011a1f82001c0031ce210fc22b8773056e08ac22b8277072a007c02f800f09aa39c427c809f05d211b45df831f04fe1f8204fc09f003e12b41cf84908037088c00d8e7a811f0b740e0406f869a0cd4500406180ea1e445ac405d8f7e001648a84c500460e7c32281d31b7a0c34568806f0036001415b82ab1a020b5423987d5106e239c4418d870eda1dc447a890b11c224240de809705de04cc058808f0ada005c0bd80b712220174030865f0cca199c0a98151092e1264364864b0e7618c403a890d122e0e0c06b870b162616e4090858e80df01bc00180cb098901be037801b0442340417482df052501be060805100b2000c03781a30a56176400d804b0446008c2cb800f017e12dc1768ded01421c9a060c2e90abe1214241404b8182012c655859f048e027c2b78d47198e2efc166804c818314bc0258cab013e2efc17482e705be009c2fc40ab8a5e35b405540bf803600542ec876281230a6c6c682e108f1015e66c8be0804b348415b81d31b42007430682ab1a020b7c16a824d0c8a32a4239839f00721e4402b885b028a051c067802504ca0464468855307e62bca02bc40f081a024402b85530b1e1cec363837b012e21fc2e7826515e9024608f811d1052209c418809104d61ce4348828a804b22744b6898b012e0092041c1fd010502f60c88d328177011c01185a2817309040c88242816b00ac56740b38abe0fca055c52f04f502a60ea81b6811f0e9404740a189ae034204dc14306dd023e23e8156811305e45aa40499a1206cc6c2404589920024243403d849e239a01cc01f17f500d602680b2804b154c0cd400d81ca1bf2004c025007a0024023805e801300f401c800d0486002411884ff0012014401c8025048e011400382bb056e067c17982c11b0a0f1c6d384368013009401a803904860024037874c806b012401a8039048608840128247000e0b7c15b82bb033e07cc3238292809300e454c403580722aea012c04900720094121800d006a188c2a28172806b00d4024821f0436143c0038089013607ea044c039004a00d4024821f0142090a024c039004a090c01a800700920ce40ff825101360b02024c045009233fc5da809b01b9012601c8025008a00d40058007009208ac51c808880930124161408980aa239a012c0250112000c73785c90bb9022601280350436143c27c800d011e00d42688025043618a428784f9008a001c1ca87111b5e284c0fd84e713d60154044843b177d009601a8045176a0ce410f8045006a00e44848025177e)) (q (ReplayFast.packedGroup 6 0xf401d89ef009e004432284c508e60e7c15d891700420adc4be899f026611844a78d951ad622fc4d980290cb2056a01ec03b1a4227ba01dc4bf000a008a00fc001068d004600f8010800f007c0034025803e009201bc01f006d00e600f822a8067007c4394027803e015a007c01f004d0006019800f00722c641b88bbf06ca00ec01e8047179200045de85bf1775011e0f48bbc807b2f14007c00f177e0dc46a38b18807700ec0078bbf06e20db46a38b36807700e458c8379178500e62f0801f007600e418e8013199e014a01ac333050d00ce00b8bc6804700e400fc03500b2007c0198023008e0134007803c809b011c011801f006629f200fc04d003e01ac567403d800a0d5a019c03300be007c0288061015634541cf803c80c300d403082c28067018402f8035003e2e9c01982070e361e32019c03300c3017c2b9823300be15cc0118047017e0144732405f9946008c02382428067007c019405d8b4e0cb40f94035803e0072011c0230069012e5e38bb70c022f2201ac0bb098a012a015c04d00ea0c8200ac13b002900a60de817c802f005c0018d20802f011c00b402190ca245c031804e8033029c0104017800a00e2009c005002e004c0cb81cd0071005e00980bd002e000c0cb8b7108522724011807a802f351c00b80bb0071005e009818d0306065c667819880270aec0028013003a01b402f8acf16aa005c5e48d47177200645c6812501f62eca00ccbb9159e010c5e483550c99005e00e8acf00da2d540148013178a2f240a380a31a62378c5c68bb319ce2eea009cbc900da2d5400e8acf046e017402f80130c8e005c0398bb901f60cac5d94017978a191c0408083051e0a5c2de8bb28027000c5e3801d00da2d5411b8ba5006a017c033802b00ee021c5de80131a8e0062009c301159e2e340218b55005214dc0eb809300262ee4030835d002d00ae00e8acf00be00d411b8ba500da2d540338b8d008600a40018bc70a6e075c04980731772018417e801900562ef41ae807f002f07646d488b10d521ad400b863117c6045403281bf00fa190c1d580ec805737542dd8543087d00665dc82fd159e01845c68003178e13cc29b81d717821694015867f0ce607943448bbd003210944a4402b97722b3c358802a80cf14740018bc70a6e11cc15581e11aae0494160821304922ecc14786790c7a1a94346868b0dbe19f43448227044a2ef42f4807700ce0f6422c8bc080c302242708417179100d600e806d046e0b54002807900c201cc03b8003178e2f0c5678ba516aa2ef45d681d700520c041b088b102d2059c5e484f30bfe1b2c2ab84530e2a326435a80170452089c5f1837d034a15b434286a1006a03d415f407980062dc40638bc3178e2b3c5d28bb916aa0dcc29b814711621d0c2458290807300e423f407380721542012c039004901c601c8090806b00e401a40538072014a037c039080d005600a834880db00e472c406b80723a32030c0390771017e01c8dd680bb00e438b40578072369a027c0391015005601c8014807f00fc4e44033808e177c6878d3b006500f601e8041856e348201ec03d0556007c2c18ad105ee1c1416f85f90082013c4be82b310c9013e01c804f05661eec3aa875910c215ac415404f80721f9c44b89790efa1e04341404192d20acc429403d95a20adc00f80050b0600e403980410e0a0bdc1528aed007a011416f82c516b204643dd87550eb221942b588528083007c03980051226201c69c8860803f160c1f784d28023218c00f801113be11043ca89e4803f010400889df05ce22f400f82e905be0adc404897b012a27c44d88e1d1339010600889df1a020272008c0390022001423580110799009e01c83cc8023333c45e86450942274400889f0802f010407b86308027106463e40119a420aac43184c5073e124c01c880903a625ec16e801700c6368448a400d8026266419b40079cfe2f9a002c03900ae0034568800505ee348438282df09e2009c00d8576800b015c027800d0006017c003859d0bda15bc002864714b60a5c0ac8011046a1d3416f81a6800b013c00680070d6e0e7c02f822100062b442c180bb000a2aec12382df0371001e00382df05aa0aac02e405f80060aac12082d505be0176013800d00ae2b443ea88ff1b0e220c41b80c9026604d447a8141121d015e028804f80ae003401387d504c623840278d6b15a20adc4738d210e0a39ec2bb404f801a009c02b87d504c623846b588ff11ea2b44441883711ce0374099804e80af00340138914801b003415d852f01a90036030805f00ae003470c8b0b100e266c02e88bb02660abc02789ae80c3003470c897880bf003409782b51a42017a02ecd6b00bd015e0068e1910c1013e08c82d70191003602b884705760bdc6d081bb1616017425f8c85009e180c16f89710fce25a444b812f12fa02c40aa8963001a0d0202bc2bb05ee2c2c30182df00ae218c3dd8853105623644324057809e04bc15d82f705be180c585805d097e32141e58057114a22f445988a9117e0abc2b3862f04d6179c34c8c4b021222da02bc04f025e0aec17b82df0c06017425f8c850796015c4cf8661131d015e08c82bb16160abc5ac804500ad017602785b11af6017470c8ad10c06201c4bc8861059e266c4d788bb07fe04cc15780c880bb013c68482211af6) (q (ReplayFast.packedGroup 4 0x1400c8023042a2e3400a8017003e000c5dc8cbd00262f24205830f0d5200245e385290022153c6a085b7009606540548127001a2eea011c015000a0a1402a80130012005c0388103008a086c2e681ef0316008a009c019002a005c0028bc700062ee427a81fd050e00d410a801280330aec2f0401380322d545678013171a1acc021814700d1009e17982df04a5008e150803107d602e2003c297000d007e002801100462f1c12680268037001400f4013818e2ee45ba8314800f191c000c001000a006c0094003800a376c00a805b005e00ac2ec800309f6001c15c802d1912184a016c4fb0059001e27d800703420212017c015000a376c37d402d834209d2015c0051bb6007a013c5530041003e5e38d41001e0082012c4bf0045003e126800e803f0a1c00ac001007625e2009c00f177d00060e982fb057600140158015004a34040018013003e00040b840158056001400084c503a6153401384c3199e00ac0018041000a093401b8039006617640168013005e03c40458015070e04fc246809a806f074c0138be70a9a130c0018041000a093401e8bc70c8e00da01ec4c5089e0c4c137825900b900ae00e8041000a074c126806b1a0200ac013854d05be012422d81e315d100ae568803f005500a62c585848043219401d89ef060a) (ReplayFast.packedGroup 3 0xd000a005c5e3800100062ee45e480070816007c00e80b500563504025819509e60c3c35486d7159e0024096806f0a66049c264800b01f90006003800f0b560002007c017000a2f1c2f28d410041000600680010c8e00140088017178a00a45df8007003a2b3c5e38bc909e6002400f8bb9001e102c187812d0d522f040718633080a2eea003c015002e001400f8b55000e000c01a8bb9018e2dd45678147004a0a42003c015001a001437d805b0036001c00080270c8d00360098017003e00145e3801900062ee45e4840b0046086405a802b1a82012c0068c0480571d0c263844a801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19545 : (runProg 6 (evenMask 217) (s19545,get4 s19545 0) p19545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h76 h82 h86 h88 h90 h96 h100 h102 h108 h122 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19545 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4861 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z976,(R Z5810 u102 102),Z976,Z976⟩,⟨Z2144,(R (R (R Z7264 u18 18) u82 82) u122 122),Z2144,Z2144⟩,Z3195⟩,⟨⟨(R u65 Z221 65),Z5060,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1295,(R Z6371 u88 88),Z1295,Z1295⟩,Z2359,Z3525⟩,⟨⟨(R u65 Z437 65),(R Z5249 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6847 u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2594,Z3767⟩,⟨⟨Z703,(R (R Z5554 u90 90) u102 102),Z703,Z703⟩,⟨Z2001,Z7146,Z2001,Z2001⟩,Z2855,(R (R (R Z4383 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4900,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5861,Z1023,Z1023⟩,⟨(R Z2184 u108 108),(R (R (R Z7291 u18 18) u82 82) u122 122),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3254 127)⟩,⟨⟨Z284,(R Z5112 u90 90),Z284,Z284⟩,⟨Z1381,Z6595,Z1381,Z1381⟩,Z2386,Z3595⟩,⟨⟨Z481,(R Z5282 u102 102),Z481,Z481⟩,⟨(R Z1763 u102 102),(R (R Z6907 u18 18) u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2670 u36 36),Z3831⟩,⟨⟨(R u15 Z732 15),(R Z5618 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2032,(R (R Z7186 u18 18) u82 82),Z2032,Z2032⟩,(R (R Z2910 u88 88) u128 128),(R (R Z4578 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4936 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6091,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u44 Z2246 44),(R Z7544 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3352⟩,⟨⟨(R u79 Z343 79),(R Z5158 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1471,Z6724,Z1471,Z1471⟩,Z2478,Z3665⟩,⟨⟨(R u79 Z557 79),(R (R Z5444 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1894,Z6999,Z1894,Z1894⟩,(R u113 Z2733 113),Z3881⟩,⟨⟨(R u15 Z762 15),Z5694,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2076,(R (R (R Z7209 u18 18) u82 82) u88 88),Z2076,Z2076⟩,Z3018,(R Z4747 u76 76)⟩⟩,⟨⟨⟨Z152,(R (R (R Z5017 u36 36) u76 76) u100 100),Z152,Z152⟩,⟨Z1189,(R (R Z6199 u18 18) u82 82),Z1189,Z1189⟩,⟨Z2330,Z7733,Z2330,Z2330⟩,Z3452⟩,⟨⟨Z386,(R (R Z5212 u36 36) u100 100),Z386,Z386⟩,⟨(R u96 Z1530 96),(R (R Z6760 u18 18) u82 82),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u113 Z2536 113),Z3706⟩,⟨⟨(R u79 Z660 79),Z5499,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1932,(R (R Z7045 u18 18) u82 82),Z1932,Z1932⟩,(R u86 Z2797 86),(R Z4110 u76 76)⟩,⟨⟨Z917,(R (R Z5773 u36 36) u100 100),Z917,Z917⟩,⟨Z2115,(R (R Z7231 u18 18) u82 82),Z2115,Z2115⟩,(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128),(R Z4799 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4865 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z5823,Z980,Z980⟩,⟨(R u44 Z2148 44),(R (R Z7270 u18 18) u82 82),(R u44 Z2148 44),(R u44 Z2148 44)⟩,Z3203⟩,⟨⟨(R u65 Z232 65),Z5069,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,Z6403,Z1307,Z1307⟩,Z2363,Z3553⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6867,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2621 113),Z3774⟩,⟨⟨Z708,(R Z5569 u90 90),Z708,Z708⟩,⟨Z2007,(R Z7169 u122 122),Z2007,Z2007⟩,Z2875,Z4502⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4909 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),(R (R Z5963 u18 18) u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2188 u108 108) u122 122),Z7360,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨(R Z295 u102 102),(R (R Z5128 u36 36) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1393 u95 95),Z6623,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R Z2399 u102 102),Z3632⟩,⟨⟨(R Z507 u76 76),Z5294,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1787 u36 36),(R (R Z6911 u18 18) u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u124 Z2682 124),Z3848⟩,⟨⟨(R u79 Z743 79),Z5640,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2039,(R (R Z7190 u18 18) u82 82),Z2039,Z2039⟩,(R u49 Z2932 49),(R Z4610 u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1129,(R (R Z6104 u18 18) u82 82),Z1129,Z1129⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z7563 u88 88) u122 122),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3392⟩,⟨⟨Z356,(R Z5164 u102 102),Z356,Z356⟩,⟨Z1482,(R Z6734 u88 88),Z1482,Z1482⟩,(R u49 Z2524 49),Z3680⟩,⟨⟨(R u44 Z581 44),(R (R Z5466 u36 36) u100 100),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1912,Z7014,Z1912,Z1912⟩,(R u113 Z2744 113),Z4002⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2080 u102 102),(R (R (R (R Z7214 u18 18) u82 82) u88 88) u122 122),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u127 (R u124 Z3049 124) 127),(R Z4759 u102 102)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5022 u76 76) u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1235,(R (R Z6207 u18 18) u82 82),Z1235,Z1235⟩,⟨Z2341,Z7750,Z2341,Z2341⟩,Z3458⟩,⟨⟨Z397,(R (R Z5226 u90 90) u102 102),Z397,Z397⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z6765 u88 88),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,(R u113 Z2540 113),Z3733⟩,⟨⟨Z684,(R (R (R Z5522 u36 36) u90 90) u100 100),Z684,Z684⟩,⟨Z1936,(R (R (R Z7052 u18 18) u82 82) u122 122),Z1936,Z1936⟩,(R u63 Z2815 63),(R Z4198 u90 90)⟩,⟨⟨Z937,(R (R Z5779 u36 36) u100 100),Z937,Z937⟩,⟨Z2125,(R (R Z7241 u18 18) u82 82),Z2125,Z2125⟩,(R u63 Z3140 63),(R (R Z4817 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4873 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z5840,Z990,Z990⟩,⟨Z2153,(R (R Z7276 u18 18) u82 82),Z2153,Z2153⟩,(R (R Z3224 u122 122) u128 128)⟩,⟨⟨(R u65 Z239 65),Z5095,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1362,Z6544,Z1362,Z1362⟩,Z2367,Z3566⟩,⟨⟨Z459,(R (R Z5272 u36 36) u100 100),Z459,Z459⟩,⟨(R Z1734 u36 36),Z6894,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u113 Z2632 113),Z3799⟩,⟨⟨Z714,(R Z5589 u102 102),Z714,Z714⟩,⟨Z2016,(R (R Z7176 u18 18) u82 82),Z2016,Z2016⟩,Z2884,(R (R Z4561 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4920 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1053 86),Z6019,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2230,(R Z7523 u88 88),Z2230,Z2230⟩,Z3317⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1402,Z6648,Z1402,Z1402⟩,(R u63 (R u15 Z2417 15) 63),Z3639⟩,⟨⟨Z512,Z5303,Z512,Z512⟩,⟨(R Z1812 u100 100),(R Z6949 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2696 u100 100),Z3868⟩,⟨⟨(R u79 Z748 79),(R (R Z5669 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2046,(R (R (R Z7201 u18 18) u82 82) u122 122),Z2046,Z2046⟩,(R u113 Z2956 113),Z4678⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4988 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R (R Z6172 u18 18) u82 82),Z1168,Z1168⟩,⟨Z2300,(R Z7617 u122 122),Z2300,Z2300⟩,Z3413⟩,⟨⟨Z369,Z5177,Z369,Z369⟩,⟨(R Z1497 u95 95),(R (R Z6751 u18 18) u82 82),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2528 113),Z3690⟩,⟨⟨(R u15 Z619 15),(R Z5474 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1922 u102 102),(R (R Z7037 u18 18) u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2756,Z4034⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2084,(R (R Z7219 u18 18) u82 82),Z2084,Z2084⟩,(R u127 Z3057 127),(R Z4770 u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5032 u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1260,(R (R Z6220 u18 18) u82 82),Z1260,Z1260⟩,⟨Z2347,(R Z7765 u122 122),Z2347,Z2347⟩,Z3464⟩,⟨⟨(R Z403 u88 88),(R Z5234 u90 90),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6802 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2544 49),Z3756⟩,⟨⟨Z691,(R (R (R Z5543 u36 36) u90 90) u100 100),Z691,Z691⟩,⟨Z1940,(R Z7091 u88 88),Z1940,Z1940⟩,(R u127 Z2837 127),(R (R Z4215 u36 36) u100 100)⟩,⟨⟨Z963,(R (R Z5787 u36 36) u100 100),Z963,Z963⟩,⟨Z2134,(R (R Z7250 u18 18) u82 82),Z2134,Z2134⟩,(R u127 Z3154 127),(R (R Z4828 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4888,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,Z5854,Z1016,Z1016⟩,⟨Z2167,(R (R (R Z7282 u18 18) u82 82) u122 122),Z2167,Z2167⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z270 u22 22),(R (R Z5106 u90 90) u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1370,Z6571,Z1370,Z1370⟩,Z2377,Z3579⟩,⟨⟨Z471,(R Z5277 u102 102),Z471,Z471⟩,⟨Z1758,(R (R (R Z6903 u18 18) u82 82) u88 88),Z1758,Z1758⟩,(R u113 Z2636 113),Z3814⟩,⟨⟨Z719,(R (R Z5611 u36 36) u100 100),Z719,Z719⟩,⟨Z2027,(R (R Z7180 u18 18) u82 82),Z2027,Z2027⟩,Z2897,(R (R Z4568 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4928 u76 76) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1111 86),Z6064,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2238 u108 108),(R (R Z7530 u88 88) u122 122),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3325⟩,⟨⟨(R u79 Z334 79),(R (R Z5152 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u124 Z1429 124),Z6695,(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u127 (R u79 Z2443 79) 127),Z3647⟩,⟨⟨(R u79 Z550 79),(R Z5424 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1817,(R Z6957 u88 88),Z1817,Z1817⟩,(R u49 Z2719 49),Z3876⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5677 u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z2055 u36 36),(R (R (R Z7205 u18 18) u82 82) u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2984,(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z6191 u18 18) u82 82),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2326,Z7705,Z2326,Z2326⟩,Z3433⟩,⟨⟨Z378,Z5186,Z378,Z378⟩,⟨Z1507,(R (R Z6755 u18 18) u82 82),Z1507,Z1507⟩,(R u113 Z2532 113),Z3699⟩,⟨⟨(R u15 Z630 15),(R Z5480 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1928,(R (R Z7041 u18 18) u82 82),Z1928,Z1928⟩,(R u86 Z2783 86),(R (R (R Z4083 u36 36) u76 76) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5768 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2108,(R (R (R Z7226 u18 18) u82 82) u122 122),Z2108,Z2108⟩,(R u124 Z3106 124),Z4776⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5048 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),(R (R (R Z6231 u18 18) u82 82) u122 122),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2352,(R Z7839 u122 122),Z2352,Z2352⟩,Z3514⟩,⟨⟨(R u1 Z414 1),Z5240,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z6811,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,(R u113 Z2568 113),Z3761⟩,⟨⟨Z695,(R (R (R Z5547 u36 36) u90 90) u100 100),Z695,Z695⟩,⟨Z1944,Z7121,Z1944,Z1944⟩,(R u127 Z2847 127),(R (R Z4330 u36 36) u100 100)⟩,⟨⟨Z967,(R Z5802 u102 102),Z967,Z967⟩,⟨(R u44 Z2138 44),(R (R (R Z7256 u18 18) u82 82) u122 122),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u127 Z3165 127),(R Z4840 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4862 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,(R Z5811 u102 102),Z977,Z977⟩,⟨Z2145,(R (R Z7265 u18 18) u82 82),Z2145,Z2145⟩,Z3200⟩,⟨⟨(R u65 Z225 65),(R (R Z5063 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1298,(R Z6379 u88 88),Z1298,Z1298⟩,Z2360,Z3536⟩,⟨⟨(R u65 Z440 65),Z5251,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6856,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2597 49),Z3769⟩,⟨⟨Z705,(R (R Z5555 u90 90) u102 102),Z705,Z705⟩,⟨Z2002,Z7154,Z2002,Z2002⟩,Z2859,(R Z4395 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4904 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),Z5863,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R (R Z7292 u18 18) u82 82) u122 122),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u86 Z285 86),(R Z5114 u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1389 u95 95),Z6603,(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2387,Z3596⟩,⟨⟨Z483,(R Z5284 u102 102),Z483,Z483⟩,⟨Z1784,(R (R Z6908 u18 18) u82 82),Z1784,Z1784⟩,(R (R Z2671 u36 36) u60 60),Z3832⟩,⟨⟨(R u15 Z735 15),(R Z5621 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2033,(R (R (R Z7187 u18 18) u82 82) u122 122),Z2033,Z2033⟩,(R (R Z2911 u88 88) u128 128),(R (R Z4580 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6095,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u44 Z2249 44),(R Z7548 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3357⟩,⟨⟨(R u79 Z344 79),(R Z5160 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1478,Z6727,Z1478,Z1478⟩,(R (R Z2503 u108 108) u128 128),Z3666⟩,⟨⟨(R Z562 u76 76),(R Z5445 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1896,Z7001,Z1896,Z1896⟩,(R u113 Z2738 113),Z3886⟩,⟨⟨(R u15 Z763 15),Z5695,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R (R Z7211 u18 18) u82 82) u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u63 Z3036 63),Z4751⟩⟩,⟨⟨⟨Z158,(R (R (R Z5018 u36 36) u76 76) u100 100),Z158,Z158⟩,⟨Z1192,(R (R Z6200 u18 18) u82 82),Z1192,Z1192⟩,⟨Z2331,Z7742,Z2331,Z2331⟩,Z3454⟩,⟨⟨Z390,(R Z5213 u102 102),Z390,Z390⟩,⟨(R u86 Z1534 86),(R (R Z6761 u18 18) u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u113 Z2537 113),Z3725⟩,⟨⟨Z669,(R (R (R Z5511 u36 36) u90 90) u100 100),Z669,Z669⟩,⟨Z1933,(R (R Z7046 u18 18) u82 82),Z1933,Z1933⟩,(R Z2800 u102 102),Z4122⟩,⟨⟨Z922,(R (R Z5775 u36 36) u100 100),Z922,Z922⟩,⟨Z2116,(R (R Z7235 u18 18) u82 82),Z2116,Z2116⟩,Z3124,(R (R Z4803 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4867 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z987,Z5825,Z987,Z987⟩,⟨(R u44 Z2150 44),(R (R (R Z7271 u18 18) u82 82) u122 122),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3211⟩,⟨⟨(R u65 Z233 65),(R Z5088 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1310 u18 18),Z6539,(R Z1310 u18 18),(R Z1310 u18 18)⟩,Z2364,Z3557⟩,⟨⟨(R u65 Z449 65),(R (R Z5269 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6873 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2622 113),Z3793⟩,⟨⟨Z709,(R Z5571 u90 90),Z709,Z709⟩,⟨Z2009,(R (R Z7173 u18 18) u82 82),Z2009,Z2009⟩,Z2878,(R (R (R Z4554 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R (R Z5964 u18 18) u82 82),Z1049,Z1049⟩,⟨Z2189,Z7370,Z2189,Z2189⟩,(R u63 Z3266 63)⟩,⟨⟨Z300,(R Z5129 u102 102),Z300,Z300⟩,⟨Z1394,Z6624,Z1394,Z1394⟩,(R Z2400 u102 102),Z3633⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5297,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1788 u36 36),(R (R Z6914 u18 18) u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u124 Z2684 124),Z3854⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2040,(R (R Z7193 u18 18) u82 82),Z2040,Z2040⟩,(R u113 Z2952 113),Z4634⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4976 u76 76) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1130,Z6123,Z1130,Z1130⟩,⟨(R (R u44 Z2265 44) u60 60),Z7571,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3395⟩,⟨⟨Z359,Z5166,Z359,Z359⟩,⟨Z1490,(R (R Z6748 u18 18) u82 82),Z1490,Z1490⟩,(R u113 Z2525 113),Z3682⟩,⟨⟨(R u44 Z585 44),(R (R Z5469 u36 36) u100 100),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1918 u102 102),(R Z7015 u122 122),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2745 113),(R (R Z4010 u36 36) u100 100)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2081 u100 100),(R (R Z7216 u18 18) u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 (R u124 Z3050 124) 127),Z4761⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5025 u76 76) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1236,(R (R Z6211 u18 18) u82 82),Z1236,Z1236⟩,⟨Z2343,Z7755,Z2343,Z2343⟩,Z3460⟩,⟨⟨(R Z400 u88 88),(R Z5228 u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u96 Z1542 96),(R Z6793 u88 88),(R u96 Z1542 96),(R u96 Z1542 96)⟩,Z2541,Z3735⟩,⟨⟨Z688,(R (R Z5523 u90 90) u102 102),Z688,Z688⟩,⟨Z1937,(R Z7054 u88 88),Z1937,Z1937⟩,(R u63 Z2824 63),Z4206⟩,⟨⟨Z941,(R (R Z5782 u36 36) u100 100),Z941,Z941⟩,⟨Z2130,(R (R Z7244 u18 18) u82 82),Z2130,Z2130⟩,(R u127 Z3151 127),(R Z4819 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4875 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z992 u18 18),Z5847,(R Z992 u18 18),(R Z992 u18 18)⟩,⟨Z2154,(R (R (R Z7277 u18 18) u82 82) u122 122),Z2154,Z2154⟩,(R (R Z3225 u122 122) u128 128)⟩,⟨⟨Z247,(R Z5102 u90 90),Z247,Z247⟩,⟨Z1364,Z6547,Z1364,Z1364⟩,Z2368,Z3574⟩,⟨⟨Z460,(R (R Z5273 u36 36) u100 100),Z460,Z460⟩,⟨(R Z1735 u36 36),Z6898,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u113 Z2633 113),Z3800⟩,⟨⟨Z715,Z5591,Z715,Z715⟩,⟨Z2019,(R (R Z7177 u18 18) u82 82),Z2019,Z2019⟩,Z2886,(R (R Z4562 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4923 u76 76) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1059 86),Z6023,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2235,(R Z7524 u88 88),Z2235,Z2235⟩,Z3318⟩,⟨⟨(R u15 Z320 15),(R (R Z5149 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1408,Z6663,Z1408,Z1408⟩,(R u63 (R u15 Z2420 15) 63),Z3641⟩,⟨⟨(R u15 Z518 15),Z5309,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1813 u100 100),(R Z6951 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2700,Z3873⟩,⟨⟨(R u79 Z750 79),(R (R Z5671 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2050,(R (R (R Z7202 u18 18) u82 82) u88 88),Z2050,Z2050⟩,(R u113 Z2958 113),Z4680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1174,(R (R Z6175 u18 18) u82 82),Z1174,Z1174⟩,⟨Z2303,Z7689,Z2303,Z2303⟩,Z3418⟩,⟨⟨Z372,Z5178,Z372,Z372⟩,⟨(R Z1499 u95 95),(R (R Z6752 u18 18) u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2529 113),Z3691⟩,⟨⟨(R u15 Z620 15),(R Z5475 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1925,(R (R Z7038 u18 18) u82 82),Z1925,Z1925⟩,Z2767,Z4038⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2104,(R (R Z7220 u18 18) u82 82),Z2104,Z2104⟩,(R u127 Z3061 127),Z4772⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5033 u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1274,(R (R Z6223 u18 18) u82 82),Z1274,Z1274⟩,⟨Z2348,Z7774,Z2348,Z2348⟩,Z3465⟩,⟨⟨(R Z404 u88 88),Z5235,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u96 Z1644 96),(R Z6804 u88 88),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 Z2546 49),Z3758⟩,⟨⟨Z692,(R (R (R Z5544 u36 36) u90 90) u100 100),Z692,Z692⟩,⟨Z1941,(R Z7093 u88 88),Z1941,Z1941⟩,(R u127 Z2840 127),Z4238⟩,⟨⟨Z964,(R Z5798 u102 102),Z964,Z964⟩,⟨Z2135,(R (R Z7253 u18 18) u82 82),Z2135,Z2135⟩,(R u127 Z3162 127),(R Z4829 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4889,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5856,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2169,(R (R Z7287 u18 18) u82 82),Z2169,Z2169⟩,(R u63 Z3238 63)⟩,⟨⟨Z275,(R Z5107 u90 90),Z275,Z275⟩,⟨Z1371,Z6579,Z1371,Z1371⟩,Z2378,Z3589⟩,⟨⟨Z472,(R Z5278 u102 102),Z472,Z472⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z6904 u18 18) u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2645,Z3823⟩,⟨⟨(R u15 Z726 15),(R (R Z5613 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2028,(R (R Z7181 u18 18) u82 82),Z2028,Z2028⟩,(R Z2906 u128 128),(R (R Z4572 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4930 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1112 86),Z6072,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2240 u108 108),(R Z7535 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3326⟩,⟨⟨(R u79 Z335 79),(R (R Z5153 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6703,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,(R u127 (R u79 Z2446 79) 127),Z3651⟩,⟨⟨(R u79 Z551 79),(R Z5428 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1873,Z6985,Z1873,Z1873⟩,(R u113 Z2727 113),Z3878⟩,⟨⟨Z758,(R Z5679 u102 102),Z758,Z758⟩,⟨Z2064,(R (R (R Z7206 u18 18) u82 82) u88 88),Z2064,Z2064⟩,(R Z2986 u60 60),(R (R (R Z4741 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5014 u36 36) u76 76) u100 100),Z141,Z141⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z6192 u18 18) u82 82),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2327,Z7708,Z2327,Z2327⟩,Z3434⟩,⟨⟨Z379,Z5187,Z379,Z379⟩,⟨Z1510,(R (R Z6756 u18 18) u82 82),Z1510,Z1510⟩,(R u113 Z2533 113),Z3701⟩,⟨⟨(R u15 Z634 15),Z5488,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1929,(R (R Z7042 u18 18) u82 82),Z1929,Z1929⟩,(R u86 Z2788 86),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5769 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2110,(R (R Z7227 u18 18) u82 82),Z2110,Z2110⟩,(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128),Z4777⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5051 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),(R (R (R Z6232 u18 18) u82 82) u122 122),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2356,Z3517⟩,⟨⟨(R u1 Z415 1),Z5243,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z6841,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,(R u113 Z2570 113),Z3763⟩,⟨⟨Z696,(R (R (R Z5548 u36 36) u90 90) u100 100),Z696,Z696⟩,⟨Z1950,Z7131,Z1950,Z1950⟩,(R u127 Z2849 127),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨Z969,(R Z5803 u102 102),Z969,Z969⟩,⟨(R u44 Z2139 44),(R (R Z7257 u18 18) u82 82),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u127 Z3166 127),Z4842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4863 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,(R Z5813 u102 102),Z978,Z978⟩,⟨Z2146,(R (R Z7268 u18 18) u82 82),Z2146,Z2146⟩,Z3201⟩,⟨⟨(R u65 Z226 65),(R Z5064 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1301,(R Z6387 u88 88),Z1301,Z1301⟩,Z2361,Z3542⟩,⟨⟨(R u65 Z441 65),Z5254,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6861,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2598 49),Z3771⟩,⟨⟨Z706,(R (R Z5556 u90 90) u102 102),Z706,Z706⟩,⟨Z2004,(R Z7157 u122 122),Z2004,Z2004⟩,Z2871,(R Z4410 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4907 u76 76) u90 90),Z35,Z35⟩,⟨(R Z1045 u22 22),Z5870,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7316 u88 88),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u86 Z287 86),(R (R Z5117 u36 36) u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1390 u95 95),Z6604,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R Z2395 u102 102),Z3613⟩,⟨⟨Z484,Z5288,Z484,Z484⟩,⟨Z1785,(R (R Z6909 u18 18) u82 82),Z1785,Z1785⟩,(R (R Z2673 u36 36) u60 60),Z3842⟩,⟨⟨(R u15 Z741 15),(R Z5622 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2034,(R (R (R Z7188 u18 18) u82 82) u88 88),Z2034,Z2034⟩,(R u49 Z2920 49),(R (R Z4588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4957 u76 76) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6096,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u44 Z2255 44),(R Z7550 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3359⟩,⟨⟨(R u79 Z346 79),(R Z5161 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1479,(R Z6730 u122 122),Z1479,Z1479⟩,(R (R Z2505 u108 108) u128 128),Z3668⟩,⟨⟨(R u44 Z578 44),Z5447,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1897,Z7010,Z1897,Z1897⟩,(R u113 Z2739 113),(R Z3994 u90 90)⟩,⟨⟨(R u15 Z765 15),Z5704,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z7212 u18 18) u82 82) u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u63 Z3037 63),(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1201,(R (R Z6203 u18 18) u82 82),Z1201,Z1201⟩,⟨Z2338,Z7744,Z2338,Z2338⟩,Z3455⟩,⟨⟨Z392,(R Z5223 u90 90),Z392,Z392⟩,⟨(R u86 Z1535 86),(R (R Z6762 u18 18) u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u113 Z2538 113),Z3726⟩,⟨⟨Z671,(R (R Z5512 u90 90) u102 102),Z671,Z671⟩,⟨Z1934,(R (R Z7050 u18 18) u82 82),Z1934,Z1934⟩,Z2806,(R (R Z4152 u36 36) u100 100)⟩,⟨⟨Z924,(R (R Z5776 u36 36) u100 100),Z924,Z924⟩,⟨Z2121,(R (R Z7236 u18 18) u82 82),Z2121,Z2121⟩,(R u63 Z3127 63),(R Z4804 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4868 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z5827,Z988,Z988⟩,⟨(R u44 Z2151 44),(R (R Z7274 u18 18) u82 82),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3212⟩,⟨⟨(R u65 Z237 65),(R (R Z5092 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,Z6540,Z1311,Z1311⟩,Z2365,Z3560⟩,⟨⟨(R u65 Z450 65),(R (R Z5270 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1712,(R (R Z6884 u18 18) u82 82),Z1712,Z1712⟩,(R u113 Z2623 113),Z3794⟩,⟨⟨Z711,(R Z5581 u90 90),Z711,Z711⟩,⟨Z2010,(R (R (R Z7174 u18 18) u82 82) u88 88),Z2010,Z2010⟩,Z2880,(R (R (R Z4556 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4912 u76 76) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1051 86),Z6007,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 Z2191 44),Z7375,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z305 15),Z5131,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1396,Z6631,Z1396,Z1396⟩,Z2401,Z3635⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5299,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1789 u36 36),(R (R Z6915 u18 18) u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u124 Z2688 124),Z3861⟩,⟨⟨(R u79 Z746 79),(R (R Z5665 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2044,(R (R Z7194 u18 18) u82 82),Z2044,Z2044⟩,(R u113 Z2953 113),Z4638⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4978 u76 76) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,Z6155,Z1154,Z1154⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),Z7581,(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,Z3399⟩,⟨⟨Z365,Z5174,Z365,Z365⟩,⟨Z1493,(R (R Z6749 u18 18) u82 82),Z1493,Z1493⟩,(R u113 Z2526 113),Z3686⟩,⟨⟨Z586,(R (R Z5470 u36 36) u100 100),Z586,Z586⟩,⟨(R Z1919 u102 102),Z7018,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2753,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z7217 u18 18) u82 82),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 (R u124 Z3051 124) 127),Z4764⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5026 u76 76) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1247,(R (R Z6212 u18 18) u82 82),Z1247,Z1247⟩,⟨Z2344,(R Z7758 u122 122),Z2344,Z2344⟩,Z3462⟩,⟨⟨Z401,(R Z5231 u90 90),Z401,Z401⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6794 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2542 49),Z3739⟩,⟨⟨Z689,(R Z5525 u90 90),Z689,Z689⟩,⟨Z1938,(R Z7082 u88 88),Z1938,Z1938⟩,(R u63 Z2826 63),(R (R Z4213 u36 36) u100 100)⟩,⟨⟨Z948,(R (R Z5783 u36 36) u100 100),Z948,Z948⟩,⟨Z2131,(R (R (R Z7247 u18 18) u82 82) u122 122),Z2131,Z2131⟩,(R u127 Z3152 127),(R Z4822 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,Z5849,Z1005,Z1005⟩,⟨Z2155,(R (R Z7280 u18 18) u82 82),Z2155,Z2155⟩,(R (R Z3226 u122 122) u128 128)⟩,⟨⟨Z249,(R Z5103 u90 90),Z249,Z249⟩,⟨Z1366,Z6555,Z1366,Z1366⟩,Z2369,Z3575⟩,⟨⟨Z465,(R (R Z5274 u36 36) u100 100),Z465,Z465⟩,⟨(R Z1736 u36 36),(R (R Z6901 u18 18) u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2634 113),Z3810⟩,⟨⟨Z716,(R (R (R Z5608 u36 36) u100 100) u102 102),Z716,Z716⟩,⟨Z2024,(R (R Z7178 u18 18) u82 82),Z2024,Z2024⟩,Z2888,(R (R Z4564 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4925 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R (R Z6035 u18 18) u82 82),Z1075,Z1075⟩,⟨(R Z2236 u108 108),(R Z7527 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3320⟩,⟨⟨(R u79 Z328 79),(R (R Z5150 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u96 Z1425 96),Z6667,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u63 (R u15 Z2421 15) 63),Z3642⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1814 u100 100),(R Z6952 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u49 Z2706 49),Z3874⟩,⟨⟨(R u79 Z751 79),(R Z5673 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2051 u36 36),(R (R (R Z7203 u18 18) u82 82) u88 88),(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R Z2961 u122 122),Z4710⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4993 u76 76) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z6179 u18 18) u82 82) u88 88),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2318,Z7690,Z2318,Z2318⟩,Z3420⟩,⟨⟨Z375,Z5179,Z375,Z375⟩,⟨Z1500,(R (R Z6753 u18 18) u82 82),Z1500,Z1500⟩,(R u113 Z2530 113),Z3694⟩,⟨⟨(R u15 Z621 15),(R Z5477 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1926,(R (R (R Z7039 u18 18) u82 82) u88 88),Z1926,Z1926⟩,(R Z2776 u22 22),(R (R (R Z4081 u36 36) u76 76) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5764 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2105,(R (R Z7224 u18 18) u82 82),Z2105,Z2105⟩,(R u127 Z3062 127),(R (R Z4774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5039 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1282 u90 90),(R (R Z6227 u18 18) u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2350,Z7806,Z2350,Z2350⟩,Z3467⟩,⟨⟨(R Z405 u88 88),(R (R Z5237 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z6805 u88 88) u122 122),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,(R u49 Z2547 49),Z3759⟩,⟨⟨Z693,(R (R (R Z5545 u36 36) u90 90) u100 100),Z693,Z693⟩,⟨Z1942,(R (R Z7094 u88 88) u122 122),Z1942,Z1942⟩,(R u127 Z2841 127),Z4242⟩,⟨⟨Z965,(R Z5799 u102 102),Z965,Z965⟩,⟨Z2136,(R (R Z7254 u18 18) u82 82),Z2136,Z2136⟩,(R u127 Z3163 127),Z4831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4890,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5857,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2180,(R (R Z7288 u18 18) u82 82),Z2180,Z2180⟩,(R u63 Z3247 63)⟩,⟨⟨(R u86 Z276 86),(R Z5108 u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1375,Z6587,Z1375,Z1375⟩,Z2380,Z3591⟩,⟨⟨Z475,(R Z5279 u102 102),Z475,Z475⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6905 u18 18) u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2647,Z3829⟩,⟨⟨(R u15 Z730 15),(R (R Z5614 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2029,(R (R Z7184 u18 18) u82 82),Z2029,Z2029⟩,(R (R Z2907 u88 88) u128 128),(R (R Z4574 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4931 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1122 86),Z6075,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2241,(R Z7539 u88 88),Z2241,Z2241⟩,Z3327⟩,⟨⟨(R u79 Z340 79),(R (R Z5154 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R (R Z6714 u18 18) u82 82),Z1447,Z1447⟩,(R u127 (R u79 Z2447 79) 127),Z3661⟩,⟨⟨(R u79 Z555 79),(R Z5434 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1892,Z6993,Z1892,Z1892⟩,(R u113 Z2731 113),Z3879⟩,⟨⟨(R u15 Z759 15),Z5681,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2065,(R (R (R Z7207 u18 18) u82 82) u88 88),Z2065,Z2065⟩,(R Z2989 u60 60),(R (R Z4742 u76 76) u102 102)⟩⟩,⟨⟨⟨Z146,(R (R (R Z5015 u36 36) u76 76) u100 100),Z146,Z146⟩,⟨(R Z1181 u95 95),(R (R Z6195 u18 18) u82 82),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2328,Z7714,Z2328,Z2328⟩,Z3436⟩,⟨⟨Z380,Z5189,Z380,Z380⟩,⟨Z1519,(R (R Z6757 u18 18) u82 82),Z1519,Z1519⟩,(R u113 Z2534 113),Z3703⟩,⟨⟨(R u79 Z648 79),Z5490,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1930,(R (R Z7043 u18 18) u82 82),Z1930,Z1930⟩,(R u86 Z2792 86),(R Z4098 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5770 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2112,(R (R Z7229 u18 18) u82 82),Z2112,Z2112⟩,(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128),Z4780⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5055 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1292,Z6339,Z1292,Z1292⟩,Z2357,Z3521⟩,⟨⟨(R u1 Z426 1),Z5246,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6844,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2573 113),Z3764⟩,⟨⟨Z697,(R (R (R Z5550 u36 36) u90 90) u100 100),Z697,Z697⟩,⟨Z1977,Z7133,Z1977,Z1977⟩,(R u127 Z2850 127),(R (R (R Z4381 u36 36) u90 90) u100 100)⟩,⟨⟨Z970,(R Z5806 u102 102),Z970,Z970⟩,⟨(R u44 Z2140 44),(R (R Z7259 u18 18) u82 82),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3175,(R (R (R Z4859 u36 36) u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4864 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R Z5815 u102 102),Z979,Z979⟩,⟨(R u44 Z2147 44),(R (R Z7269 u18 18) u82 82),(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3202⟩,⟨⟨(R u65 Z227 65),Z5066,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R Z6391 u88 88),Z1304,Z1304⟩,Z2362,Z3546⟩,⟨⟨(R u65 Z446 65),Z5257,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6865,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2610 49),Z3773⟩,⟨⟨Z707,(R (R Z5558 u90 90) u102 102),Z707,Z707⟩,⟨Z2006,Z7159,Z2006,Z2006⟩,Z2872,Z4458⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4908 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),Z5959,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2187 u122 122),Z7355,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u86 Z290 86),Z5120,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1392 u95 95),Z6619,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R Z2398 u102 102),Z3620⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5292,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1786 u36 36),(R (R Z6910 u18 18) u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u124 Z2678 124),Z3847⟩,⟨⟨(R u79 Z742 79),(R Z5624 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2038,(R (R Z7189 u18 18) u82 82),Z2038,Z2038⟩,(R u49 Z2921 49),(R Z4593 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z6103 u18 18) u82 82),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R Z7562 u88 88),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,Z3373⟩,⟨⟨Z353,(R Z5162 u102 102),Z353,Z353⟩,⟨Z1480,(R (R Z6731 u18 18) u82 82),Z1480,Z1480⟩,(R u49 Z2518 49),Z3677⟩,⟨⟨(R u44 Z580 44),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1911,Z7012,Z1911,Z1911⟩,(R u113 Z2743 113),Z3998⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R (R Z7213 u18 18) u82 82) u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u127 (R u124 Z3045 124) 127),(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5021 u76 76) u102 102),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z6204 u18 18) u82 82),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2339,Z7746,Z2339,Z2339⟩,Z3456⟩,⟨⟨Z394,(R (R (R Z5225 u36 36) u90 90) u100 100),Z394,Z394⟩,⟨(R u96 (R u86 Z1540 86) 96),(R (R (R Z6763 u18 18) u82 82) u122 122),(R u96 (R u86 Z1540 86) 96),(R u96 (R u86 Z1540 86) 96)⟩,(R u113 Z2539 113),Z3729⟩,⟨⟨Z678,(R Z5514 u90 90),Z678,Z678⟩,⟨Z1935,(R (R Z7051 u18 18) u82 82),Z1935,Z1935⟩,(R u63 Z2814 63),Z4168⟩,⟨⟨Z936,(R (R Z5778 u36 36) u100 100),Z936,Z936⟩,⟨Z2122,(R (R Z7239 u18 18) u82 82),Z2122,Z2122⟩,(R u63 Z3128 63),(R (R (R Z4816 u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4872 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z5839,Z989,Z989⟩,⟨(R u44 Z2152 44),(R (R Z7275 u18 18) u82 82),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3223⟩,⟨⟨(R u65 Z238 65),(R Z5093 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z6543,Z1341,Z1341⟩,Z2366,Z3561⟩,⟨⟨(R u65 Z452 65),(R (R Z5271 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1733 u36 36),(R Z6887 u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u113 Z2624 113),Z3795⟩,⟨⟨Z712,(R (R Z5588 u36 36) u100 100),Z712,Z712⟩,⟨Z2015,(R (R Z7175 u18 18) u82 82),Z2015,Z2015⟩,Z2883,(R (R Z4560 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4918 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1052 86),Z6015,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2229,(R Z7407 u88 88),Z2229,Z2229⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z308 15),Z5134,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1397,Z6643,Z1397,Z1397⟩,(R u63 (R u15 Z2411 15) 63),Z3637⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5302,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1808,(R (R (R Z6916 u18 18) u82 82) u122 122),Z1808,Z1808⟩,(R u124 Z2691 124),Z3866⟩,⟨⟨(R u79 Z747 79),(R (R Z5668 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2045,(R (R Z7195 u18 18) u82 82),Z2045,Z2045⟩,(R u113 Z2955 113),Z4652⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z6159,Z1167,Z1167⟩,⟨Z2295,Z7585,Z2295,Z2295⟩,Z3412⟩,⟨⟨Z366,Z5175,Z366,Z366⟩,⟨(R Z1496 u95 95),(R (R (R Z6750 u18 18) u82 82) u88 88),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2527 113),Z3689⟩,⟨⟨Z618,(R (R Z5472 u36 36) u100 100),Z618,Z618⟩,⟨(R Z1920 u102 102),Z7032,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2755,Z4018⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z5757 u36 36) u100 100) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2083,(R (R Z7218 u18 18) u82 82),Z2083,Z2083⟩,(R u127 Z3056 127),Z4767⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5028 u76 76) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1259,(R (R Z6219 u18 18) u82 82),Z1259,Z1259⟩,⟨Z2345,Z7764,Z2345,Z2345⟩,Z3463⟩,⟨⟨(R Z402 u88 88),(R Z5232 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6795 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2543 49),Z3746⟩,⟨⟨Z690,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z690,Z690⟩,⟨Z1939,(R Z7085 u88 88),Z1939,Z1939⟩,(R u127 Z2834 127),(R (R Z4214 u36 36) u100 100)⟩,⟨⟨Z951,(R (R Z5785 u36 36) u100 100),Z951,Z951⟩,⟨Z2133,(R (R Z7249 u18 18) u82 82),Z2133,Z2133⟩,(R u127 Z3153 127),(R Z4823 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,Z5853,Z1006,Z1006⟩,⟨Z2156,(R (R Z7281 u18 18) u82 82),Z2156,Z2156⟩,(R u63 Z3232 63)⟩,⟨⟨Z262,(R (R (R Z5105 u36 36) u90 90) u100 100),Z262,Z262⟩,⟨Z1369,Z6564,Z1369,Z1369⟩,Z2375,Z3578⟩,⟨⟨Z470,(R (R Z5276 u36 36) u100 100),Z470,Z470⟩,⟨Z1737,(R (R Z6902 u18 18) u82 82),Z1737,Z1737⟩,(R u113 Z2635 113),Z3813⟩,⟨⟨Z717,(R (R Z5610 u36 36) u100 100),Z717,Z717⟩,⟨Z2025,(R (R Z7179 u18 18) u82 82),Z2025,Z2025⟩,Z2891,(R (R Z4566 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1110 86),(R (R Z6036 u18 18) u82 82),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2237 u108 108),(R Z7529 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3324⟩,⟨⟨(R u79 Z331 79),(R (R Z5151 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z6691,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,(R u127 (R u79 Z2437 79) 127),Z3644⟩,⟨⟨(R u15 Z531 15),(R (R Z5422 u90 90) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1815 u100 100),(R Z6955 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u49 Z2707 49),Z3875⟩,⟨⟨(R u79 Z755 79),(R Z5676 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2052 u36 36),(R (R (R Z7204 u18 18) u82 82) u88 88),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2972,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4999 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z6184 u18 18) u82 82),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2319,Z7693,Z2319,Z2319⟩,Z3432⟩,⟨⟨Z377,Z5180,Z377,Z377⟩,⟨Z1506,(R (R Z6754 u18 18) u82 82),Z1506,Z1506⟩,(R u113 Z2531 113),Z3697⟩,⟨⟨(R u15 Z622 15),(R Z5478 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1927,(R (R Z7040 u18 18) u82 82),Z1927,Z1927⟩,(R Z2778 u22 22),(R (R (R Z4082 u36 36) u76 76) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5765 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2107,(R (R Z7225 u18 18) u82 82),Z2107,Z2107⟩,(R u127 Z3063 127),(R Z4775 u102 102)⟩⟩,⟨⟨⟨Z194,(R Z5044 u76 76),Z194,Z194⟩,⟨(R Z1283 u90 90),(R (R Z6228 u18 18) u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,Z7813,Z2351,Z2351⟩,Z3506⟩,⟨⟨(R u1 Z408 1),(R Z5238 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),Z6807,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,(R u49 Z2549 49),Z3760⟩,⟨⟨Z694,(R (R (R Z5546 u36 36) u90 90) u100 100),Z694,Z694⟩,⟨Z1943,Z7100,Z1943,Z1943⟩,(R u127 Z2846 127),Z4250⟩,⟨⟨Z966,(R Z5801 u102 102),Z966,Z966⟩,⟨(R u44 Z2137 44),(R (R Z7255 u18 18) u82 82),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u127 Z3164 127),(R (R Z4839 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4894,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5859,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7290 u18 18) u82 82),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u86 Z281 86),(R Z5110 u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1376,Z6591,Z1376,Z1376⟩,Z2381,Z3593⟩,⟨⟨Z478,(R Z5281 u102 102),Z478,Z478⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6906 u18 18) u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R (R Z2668 u36 36) u60 60),Z3830⟩,⟨⟨(R u15 Z731 15),(R (R Z5616 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2030,(R (R Z7185 u18 18) u82 82),Z2030,Z2030⟩,(R (R Z2909 u88 88) u128 128),(R (R Z4576 u36 36) u100 100)⟩⟩,⟨⟨⟨Z88,(R Z4933 u76 76),Z88,Z88⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6076,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u44 Z2243 44),(R Z7542 u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3328⟩,⟨⟨(R u79 Z341 79),(R (R Z5156 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1470,Z6723,Z1470,Z1470⟩,Z2454,Z3663⟩,⟨⟨(R u79 Z556 79),Z5436,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1893,Z6997,Z1893,Z1893⟩,(R u113 Z2732 113),Z3880⟩,⟨⟨(R u15 Z760 15),Z5692,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2066,(R (R (R Z7208 u18 18) u82 82) u88 88),Z2066,Z2066⟩,Z2990,(R Z4744 u76 76)⟩⟩,⟨⟨⟨Z147,(R (R (R Z5016 u36 36) u76 76) u100 100),Z147,Z147⟩,⟨Z1188,(R (R Z6196 u18 18) u82 82),Z1188,Z1188⟩,⟨Z2329,(R Z7717 u122 122),Z2329,Z2329⟩,Z3451⟩,⟨⟨Z383,(R Z5208 u90 90),Z383,Z383⟩,⟨(R u96 (R u86 Z1528 86) 96),(R (R Z6758 u18 18) u82 82),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,(R u113 Z2535 113),Z3704⟩,⟨⟨(R u79 Z657 79),Z5493,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1931,(R (R Z7044 u18 18) u82 82),Z1931,Z1931⟩,(R u86 Z2794 86),(R Z4100 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5771 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2113,(R (R Z7230 u18 18) u82 82),Z2113,Z2113⟩,(R (R u124 (R Z3122 u108 108) 124) u128 128),Z4783⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5059 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1294,(R Z6363 u88 88),Z1294,Z1294⟩,Z2358,Z3524⟩,⟨⟨(R u65 Z434 65),(R (R Z5248 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6846,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2593 u82 82) u122 122),Z3765⟩,⟨⟨Z702,(R (R Z5552 u90 90) u102 102),Z702,Z702⟩,⟨Z1978,(R Z7136 u122 122),Z1978,Z1978⟩,(R u127 Z2852 127),(R (R (R Z4382 u36 36) u90 90) u100 100)⟩,⟨⟨Z975,(R Z5807 u102 102),Z975,Z975⟩,⟨Z2143,(R (R Z7263 u18 18) u82 82),Z2143,Z2143⟩,Z3194,(R (R Z4860 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19545 ok19545)
