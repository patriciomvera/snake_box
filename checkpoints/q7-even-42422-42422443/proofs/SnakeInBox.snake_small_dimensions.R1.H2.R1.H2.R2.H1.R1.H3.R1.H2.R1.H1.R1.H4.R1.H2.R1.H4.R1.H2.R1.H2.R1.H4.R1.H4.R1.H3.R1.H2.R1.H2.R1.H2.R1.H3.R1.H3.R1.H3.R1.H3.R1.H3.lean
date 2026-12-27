import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s21648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999922454822970) (lf 57349) (lf 57349)) (node (lf 15570641062) (lf 954863183003811894) (lf 15570641062) (lf 15570641062)) (node (lf 68725718605909) (lf 630578717843881992) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 945864778902454328) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 11275411590) (lf 864783491727163408) (lf 11275411590) (lf 11275411590)) (node (lf 65424633159703) (lf 860278797688422412) (lf 65424633159703) (lf 65424633159703)) (node (lf 1099008067021611204) (lf 765688905285795852) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3522871)) (node (node (lf 3691192343) (lf 864786790262095896) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 122609103093796) (lf 1663171) (lf 1663171)) (node (lf 2105581) (lf 990873288056373268) (lf 2105581) (lf 2105581)) (lf 3375481)) (node (node (lf 8191210140627507527822) (lf 1116978477548699676) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 46734814781461) (lf 1099000916571226162) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 118758396330022) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878294296783290396))) (node (node (node (lf 1335435) (lf 1135014321366990912) (lf 1335435) (lf 1335435)) (node (lf 7315267627) (lf 119853210615886) (lf 7315267627) (lf 7315267627)) (node (lf 16980353181) (lf 74770549080072) (lf 16980353181) (lf 16980353181)) (node (lf 3285391) (lf 9002902928456405270596) (lf 3285391) (lf 3285391))) (node (node (lf 10537246859) (lf 837769590141796368) (lf 10537246859) (lf 10537246859)) (node (lf 66524279136281) (lf 1004423672578670604) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076870068535266164902) (lf 972870987395973132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973)) (node (node (lf 1269787) (lf 1116994970222805016) (lf 1269787) (lf 1269787)) (node (lf 4765294601) (lf 1004400584578973734) (lf 4765294601) (lf 4765294601)) (node (lf 16577880243) (lf 91263223513124) (lf 16577880243) (lf 16577880243)) (lf 3473791)) (node (node (lf 417827) (lf 7084387486198430908456) (lf 417827) (lf 417827)) (node (lf 134704738771141) (lf 1004411581708681284) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389615723) (lf 972885283060613162) (lf 8389615723) (lf 8389615723)) (lf 107212853477404))) (node (node (node (lf 10000343173) (lf 119859854442586) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664260774) (lf 14967046207) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 942187) (lf 8117333079141820743688) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 1098997070428012626) (lf 3375389) (lf 3375389))) (node (node (lf 10035244966473436872712) (lf 1116998268757737488) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9224227823600260169882) (lf 1004410478975811604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 1062926485121597452) (lf 7315742763) (lf 7315742763)) (lf 3293523)) (node (node (lf 10478164982626875818004) (lf 1117012562409111576) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14832722061) (lf 1044940128319766570) (lf 14832722061) (lf 14832722061)) (node (lf 16980549875) (lf 120952453464100) (lf 16980549875) (lf 16980549875)) (lf 102259078152208)) (node (node (lf 127005875314855) (lf 6863008546213539004462) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311441748119) (lf 1099000917913403462) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889558109) (lf 127550328602672) (lf 70926889558109) (lf 70926889558109)) (lf 1116999921246863400))) (node (node (node (lf 11208351879) (lf 116553869885456) (lf 11208351879) (lf 11208351879)) (node (lf 12550856883) (lf 1004411577682149384) (lf 12550856883) (lf 12550856883)) (node (lf 1876069) (lf 9002893888271801679880) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 1220629) (lf 954848888546885656) (lf 1220629) (lf 1220629)) (node (lf 1581247) (lf 1099000914557960212) (lf 1581247) (lf 1581247)) (node (lf 16980484325) (lf 8707908114877520871436) (lf 16980484325) (lf 16980484325)) (lf 3162467)) (node (node (lf 221199) (lf 9150368772665060474908) (lf 221199) (lf 221199)) (node (lf 102158438020456222141603906) (lf 129755190755376) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986667575) (lf 1044943972181000228) (lf 7986667575) (lf 7986667575)) (lf 107212852920344)) (node (node (lf 57727649128487) (lf 981880382721572910) (lf 57727649128487) (lf 57727649128487)) (node (lf 67626206978123) (lf 129757339123820) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007735) (lf 990907372917112880) (lf 1007735) (lf 1007735)) (lf 1135002774548742190)))) (node (node (node (node (lf 286739) (lf 107215269249088) (lf 286739) (lf 286739)) (node (lf 15570641032) (lf 954865382027067450) (lf 15570641032) (lf 15570641032)) (node (lf 53332555767837) (lf 8117197971152999383048) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067521) (lf 1098987168514752568) (lf 8658067521) (lf 8658067521))) (node (node (lf 2885804043) (lf 981877083783626768) (lf 2885804043) (lf 2885804043)) (node (lf 100617327796375) (lf 122604942131212) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047274567) (lf 891789696731217932) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 12282159251) (lf 1135002771930857496) (lf 12282159251) (lf 12282159251)) (node (lf 15369674949) (lf 14967046180) (lf 15369674949) (lf 15369674949)) (node (lf 7986913395) (lf 7305793440084505690132) (lf 7986913395) (lf 7986913395)) (lf 3539321)) (node (node (lf 4362346525) (lf 6862972514117985091624) (lf 4362346525) (lf 4362346525)) (node (lf 64327672045589) (lf 122608834625592) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775456473) (lf 1098997067475222566) (lf 136905775456473) (lf 136905775456473)) (lf 837759151358033948))) (node (node (node (lf 1089541) (lf 136352529055822) (lf 1089541) (lf 1089541)) (node (lf 3288637453) (lf 963886874932985940) (lf 3288637453) (lf 3288637453)) (node (lf 778331) (lf 945830694041714696) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 1098997069488488516) (lf 3293449) (lf 3293449))) (node (node (lf 1140973575) (lf 1116992771199516688) (lf 1140973575) (lf 1140973575)) (node (lf 66524279021593) (lf 1099000914021089292) (lf 66524279021593) (lf 66524279021593)) (node (lf 8121032805) (lf 76969572433932) (lf 8121032805) (lf 8121032805)) (lf 3424585)) (node (node (lf 3959644171) (lf 105559559241752) (lf 3959644171) (lf 3959644171)) (node (lf 180326886834184) (lf 1004418176765280294) (lf 180326886834184) (lf 180326886834184)) (node (lf 2007157) (lf 93462246801444) (lf 2007157) (lf 2007157)) (lf 107214597963811)) (node (node (lf 10773348921001831055364) (lf 9297996775047603634216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 134704470204565) (lf 1004423676336767044) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599027) (lf 8707755008982864412714) (lf 16980599027) (lf 16980599027)) (lf 783718705078321192))) (node (node (node (lf 13221666949) (lf 1135026965952036954) (lf 13221666949) (lf 13221666949)) (node (lf 4362477615) (lf 1004384089891045384) (lf 4362477615) (lf 4362477615)) (node (lf 1990885) (lf 882780298319101960) (lf 1990885) (lf 1990885)) (lf 3522845)) (node (node (lf 3422724115) (lf 981901273039798288) (lf 3422724115) (lf 3422724115)) (node (lf 2072763) (lf 1004413777510744084) (lf 2072763) (lf 2072763)) (node (lf 15906726091) (lf 8117450174931155845132) (lf 15906726091) (lf 15906726091)) (lf 3359067)) (node (node (lf 86322065875085) (lf 1135043453861691416) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613965) (lf 12818251824) (lf 1613965) (lf 1613965)) (node (lf 16980582645) (lf 118759201587236) (lf 16980582645) (lf 16980582645)) (lf 10939383824)) (node (node (lf 6715398561535624495238) (lf 9297978763947629002798) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8191327264458147414166) (lf 122610043732050) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227619420) (lf 118760409694256) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 837765199141748782))) (node (node (node (lf 13356032135) (lf 756690501989793808) (lf 13356032135) (lf 13356032135)) (node (lf 16308986035) (lf 118760074706952) (lf 16308986035) (lf 16308986035)) (node (lf 7047258149) (lf 990910674404868104) (lf 7047258149) (lf 7047258149)) (lf 3359023)) (node (node (lf 10182981044251920580612) (lf 1134992876326060056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581121) (lf 122606955348004) (lf 1581121) (lf 1581121)) (node (lf 7449960495) (lf 118757188206612) (lf 7449960495) (lf 7449960495)) (lf 3342691)) (node (node (lf 1319063) (lf 9150404801462079504412) (lf 1319063) (lf 1319063)) (node (lf 118211795902611) (lf 122607492333618) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130743) (lf 1062964968028782628) (lf 16712130743) (lf 16712130743)) (lf 107214597963800)) (node (node (lf 31339370061861) (lf 7084387493895012302902) (lf 31339370061861) (lf 31339370061861)) (node (lf 104576584825608357357961242) (lf 1044957723861254236) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 127557845188656) (lf 2105583) (lf 2105583)) (lf 107214598160438)))) (node (node (node (node (lf 1204357) (lf 963877535526600768) (lf 1204357) (lf 1204357)) (node (lf 129204361715851) (lf 1116998268757852224) (lf 129204361715851) (lf 129204361715851)) (node (lf 139103053766869) (lf 666607514862911496) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050873) (lf 127557845188664) (lf 17249050873) (lf 17249050873))) (node (node (lf 11476770955) (lf 819750793317302288) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220161174) (lf 882810539720867852) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16577798375) (lf 990868890009763852) (lf 16577798375) (lf 16577798375)) (lf 3350935)) (node (node (lf 14429905047) (lf 954863182198259736) (lf 14429905047) (lf 14429905047)) (node (lf 6912860231) (lf 127558314950692) (lf 6912860231) (lf 6912860231)) (node (lf 7986896979) (lf 8560172037099036901396) (lf 7986896979) (lf 7986896979)) (lf 3391869)) (node (node (lf 6509830169) (lf 783718700582027304) (lf 6509830169) (lf 6509830169)) (node (lf 134704738771155) (lf 14967046200) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303956185305) (lf 118758664699946) (lf 141303956185305) (lf 141303956185305)) (lf 89620667285532))) (node (node (node (lf 4630585349) (lf 116559172075604) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1117009263874277460) (lf 1433647) (lf 1433647)) (node (lf 1827031) (lf 1062924286098178056) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 9003074065242245660740) (lf 3490065) (lf 3490065))) (node (node (lf 5301723143) (lf 102261024309264) (lf 5301723143) (lf 5301723143)) (node (lf 32439015923739) (lf 860280997248581652) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257833) (lf 118756651433996) (lf 15638257833) (lf 15638257833)) (lf 3293515)) (node (node (lf 12550643867) (lf 136347495546904) (lf 12550643867) (lf 12550643867)) (node (lf 15772377291) (lf 105014769352746) (lf 15772377291) (lf 15772377291)) (node (lf 112434676557187077582389332) (lf 1044928579017981988) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 92361661374480)) (node (node (lf 88858040197222780681601030) (lf 9150449844055423057960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9002984002601856041108) (lf 1098986074036666436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315739) (lf 8707908131370195288106) (lf 16846315739) (lf 16846315739)) (lf 864783498371137576))) (node (node (node (lf 2617319431) (lf 138551552344160) (lf 2617319431) (lf 2617319431)) (node (lf 4362477609) (lf 1004396184519131144) (lf 4362477609) (lf 4362477609)) (node (lf 1892547) (lf 1044909887320358920) (lf 1892547) (lf 1892547)) (lf 3473695)) (node (node (lf 5570453523) (lf 1135026961187029008) (lf 5570453523) (lf 5570453523)) (node (lf 16980123805) (lf 122610043224084) (lf 16980123805) (lf 16980123805)) (node (lf 16846250187) (lf 8117459182130410602508) (lf 16846250187) (lf 16846250187)) (lf 3318163)) (node (node (lf 10805813389) (lf 756690504540028956) (lf 10805813389) (lf 10805813389)) (node (lf 14832672909) (lf 108864469516336) (lf 14832672909) (lf 14832672909)) (node (lf 139104664461525) (lf 127550328602660) (lf 139104664461525) (lf 139104664461525)) (lf 119857706909712)) (node (node (lf 8486322024707295297670) (lf 864786791201767470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 136903762043093) (lf 1044957723190165586) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249050869) (lf 1098986069003108400) (lf 17249050869) (lf 17249050869)) (lf 95668451000366))) (node (node (node (lf 1677860873) (lf 954848888546885648) (lf 1677860873) (lf 1677860873)) (node (lf 2007219) (lf 1044957718224109576) (lf 2007219) (lf 2007219)) (node (lf 7852564549) (lf 9003056017858387312648) (lf 7852564549) (lf 7852564549)) (lf 3522863)) (node (node (lf 117108525670547) (lf 92364211552280) (lf 117108525670547) (lf 117108525670547)) (node (lf 140750441922720) (lf 122607492284452) (lf 140750441922720) (lf 140750441922720)) (node (lf 1958063) (lf 7231889370199221420052) (lf 1958063) (lf 1958063)) (lf 3285391)) (node (node (lf 1269911) (lf 8043735265026314502172) (lf 1269911) (lf 1269911)) (node (lf 8929188018558074372242) (lf 945860937054306354) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 1062977062656868388) (lf 16577781943) (lf 16577781943)) (lf 116559171977240)) (node (node (lf 57728185999397) (lf 9150422830154240180278) (lf 57728185999397) (lf 57728185999397)) (node (lf 8191345281055680184474) (lf 1099000919389798492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 1062970465587003440) (lf 2056431) (lf 2056431)) (lf 1116999922186387510)))) (node (node (node (node (lf 1204359) (lf 107215269396544) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 1116998268757999680) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 139103053766813) (lf 747672307484622856) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105537) (lf 1099005860212703288) (lf 2105537) (lf 2105537))) (node (node (lf 1155085) (lf 981880382318559248) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 945860934504169484) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040911015) (lf 765688905688498188) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 31337759285257) (lf 1135007169977434136) (lf 31337759285257) (lf 31337759285257)) (node (lf 126457193447558) (lf 134155384815652) (lf 126457193447558) (lf 126457193447558)) (node (lf 16846332147) (lf 972892978165727252) (lf 16846332147) (lf 16846332147)) (lf 3359103)) (node (node (lf 12953329821) (lf 7822239234749645635624) (lf 12953329821) (lf 12953329821)) (node (lf 134704470319253) (lf 129755190755384) (lf 134704470319253) (lf 134704470319253)) (node (lf 1121531563521933528) (lf 118758664765482) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 981870486713819164))) (node (node (node (lf 2483200005) (lf 117660831187030) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122137102) (lf 1135026961187078234) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1585337444088922144) (lf 8560036922513145774088) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3326229) (lf 1062968272603676742) (lf 3326229) (lf 3326229))) (node (node (lf 95667109314694) (lf 954868679756480528) (lf 95667109314694) (lf 95667109314694)) (node (lf 12550824107) (lf 1004400583371014164) (lf 12550824107) (lf 12550824107)) (node (lf 16712016041) (lf 1098955282677366796) (lf 16712016041) (lf 16712016041)) (lf 3490127)) (node (node (lf 1286173) (lf 1117009263874179096) (lf 1286173) (lf 1286173)) (node (lf 1941707) (lf 1004410480452206634) (lf 1941707) (lf 1941707)) (node (lf 13724936103172250566740) (lf 107756703318052) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 107214061027344)) (node (node (lf 100617059377319) (lf 954855486422417448) (lf 100617059377319) (lf 100617059377319)) (node (lf 12618104422856248672278) (lf 990900782491205702) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846119099) (lf 118759201587248) (lf 16846119099) (lf 16846119099)) (lf 963877533915988008))) (node (node (node (lf 9597689991) (lf 95660598820880) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 105012487716872) (lf 1466419) (lf 1466419)) (node (lf 1990851) (lf 1044909887320424456) (lf 1990851) (lf 1990851)) (lf 3195173)) (node (node (lf 14161191059) (lf 756690501989793816) (lf 14161191059) (lf 14161191059)) (node (lf 532543) (lf 1044957719029415956) (lf 532543) (lf 532543)) (node (lf 1941613) (lf 1044953870201847820) (lf 1941613) (lf 1941613)) (lf 3473761)) (node (node (lf 14832345229) (lf 9297915703657241051164) (lf 14832345229) (lf 14832345229)) (node (lf 12322920488879339945998) (lf 14967046192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298276040563618513108) (lf 1044942872669356068) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 136352529055760)) (node (node (lf 22542605918217) (lf 864786792409727022) (lf 22542605918217) (lf 22542605918217)) (node (lf 136354006221012) (lf 120960776134748) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445872513900345131228) (lf 1062958370958917680) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 95668451147822))) (node (node (node (lf 92368171745412) (lf 1134992876326060048) (lf 92368171745412) (lf 92368171745412)) (node (lf 1499191) (lf 860268902083624972) (lf 1499191) (lf 1499191)) (node (lf 16443580645) (lf 7748299120674179547148) (lf 16443580645) (lf 16443580645)) (lf 3309875)) (node (node (lf 954848892909928580) (lf 1116985074618007576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 614467) (lf 122608700391460) (lf 614467) (lf 614467)) (node (lf 1958125) (lf 891794094777827348) (lf 1958125) (lf 1958125)) (lf 3277173)) (node (node (lf 1237135) (lf 8043744272225569259548) (lf 1237135) (lf 1237135)) (node (lf 51132995625029) (lf 990896933328093234) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 801731996492890150) (lf 66528440393833) (lf 66528440393833)) (lf 119859854393368)) (node (node (lf 57727649128457) (lf 864791190456238134) (lf 57727649128457) (lf 57727649128457)) (node (lf 1810525) (lf 1099008064269221996) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 7748515314347014651954) (lf 2023647) (lf 2023647)) (lf 963877535123947578))))) (node (node (node (node (node (lf 155653) (lf 1135009371618508858) (lf 155653) (lf 155653)) (node (lf 127554691580040) (lf 1116992771199860790) (lf 127554691580040) (lf 127554691580040)) (node (lf 51133398294557) (lf 630578718380752904) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 118760543928376) (lf 2105473) (lf 2105473))) (node (node (lf 11275411588) (lf 92364211552272) (lf 11275411588) (lf 11275411588)) (node (lf 93696104730989123407855638) (lf 1004393985764278284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892455) (lf 76969035464716) (lf 1892455) (lf 1892455)) (lf 3178809)) (node (node (lf 5838675991) (lf 954858784151683096) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 115461539381284) (lf 1728707) (lf 1728707)) (node (lf 2105577) (lf 1062930883168043028) (lf 2105577) (lf 2105577)) (lf 3424633)) (node (node (lf 1318945) (lf 1134992876326617116) (lf 1318945) (lf 1318945)) (node (lf 64327135158293) (lf 107764957872184) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259417144) (lf 1044926379994841126) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 783715955829489692))) (node (node (node (lf 1597579) (lf 119859854393422) (lf 1597579) (lf 1597579)) (node (lf 2885984269) (lf 1135026961187029070) (lf 2885984269) (lf 2885984269)) (node (lf 1135028616763703452) (lf 882780298319003656) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3318163) (lf 972892981386952772) (lf 3318163) (lf 3318163))) (node (node (lf 10537246853) (lf 864791188308672528) (lf 10537246853) (lf 10537246853)) (node (lf 35737953443865) (lf 1044957718492545036) (lf 35737953443865) (lf 35737953443865)) (node (lf 1908841) (lf 8560054939110678544396) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 1946378259) (lf 105558351282200) (lf 1946378259) (lf 1946378259)) (node (lf 7047012361) (lf 122606687027238) (lf 7047012361) (lf 7047012361)) (node (lf 16846315731) (lf 118758396182564) (lf 16846315731) (lf 16846315731)) (lf 3506559)) (node (node (lf 1368227) (lf 837761894902612008) (lf 1368227) (lf 1368227)) (node (lf 119311307415701) (lf 1004413780731969604) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389615707) (lf 8560172049193664806954) (lf 8389615707) (lf 8389615707)) (lf 1116999920441557020))) (node (node (node (lf 13221568645) (lf 1117012562409111587) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664260750) (lf 127558314950719) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 106994141370981130044981282) (lf 8560054936911655288840) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 1044956074325377116) (lf 3391773) (lf 3391773))) (node (node (lf 10035244966473436856328) (lf 1135012667535654928) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1581243) (lf 891817739512496148) (lf 1581243) (lf 1581243)) (node (lf 7181262891) (lf 7305793435686459179020) (lf 7181262891) (lf 7181262891)) (lf 3342675)) (node (node (lf 10478164982626875817996) (lf 1135026961187029016) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15906463885) (lf 1044957720505810986) (lf 15906463885) (lf 15906463885)) (node (lf 16443662549) (lf 127550328537124) (lf 16443662549) (lf 16443662549)) (lf 107214866432016)) (node (node (lf 100617059360903) (lf 7084369475098456277038) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804250415303) (lf 122610043666506) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366109) (lf 129749620293680) (lf 68727329366109) (lf 68727329366109)) (lf 1135014319756378152))) (node (node (node (lf 13355835527) (lf 6442647568) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 1004413776705437704) (lf 12282388627) (lf 12282388627)) (node (lf 7315726437) (lf 972886380290555912) (lf 7315726437) (lf 7315726437)) (lf 3162407)) (node (node (lf 15944596496403) (lf 981870486713761816) (lf 15944596496403) (lf 15944596496403)) (node (lf 1564859) (lf 105014500835364) (lf 1564859) (lf 1564859)) (node (lf 1941733) (lf 9003074034455920082956) (lf 1941733) (lf 1941733)) (lf 3228003)) (node (node (lf 188431) (lf 7084369465202851627036) (lf 188431) (lf 188431)) (node (lf 102158438002440724053245970) (lf 129757338239024) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 1062958370958917668) (lf 16712130803) (lf 16712130803)) (lf 107213658325016)) (node (node (lf 31338833174537) (lf 1116988373153349678) (lf 31338833174537) (lf 31338833174537)) (node (lf 51133398212635) (lf 134154915668084) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138689183988937637950) (lf 1062964968028782640) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1135014320159031342)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868685058244672) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1116994970223116346) (lf 1400875) (lf 1400875)) (node (lf 68725987057693) (lf 8707493781512778776584) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034785) (lf 1044946171204288568) (lf 8658034785) (lf 8658034785))) (node (node (lf 5033517067) (lf 92365419511824) (lf 5033517067) (lf 5033517067)) (node (lf 135801968418983) (lf 860285394758287372) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274535) (lf 909804095509135372) (lf 7047274535) (lf 7047274535)) (lf 3473723)) (node (node (lf 14429642899) (lf 837769590141796376) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276495052932) (lf 120959097602084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255348851) (lf 7748515297854340235284) (lf 8255348851) (lf 8255348851)) (lf 3187075)) (node (node (lf 6509830173) (lf 7084333443002902364200) (lf 6509830173) (lf 6509830173)) (node (lf 64327135043605) (lf 122609103093816) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283625) (lf 93462246850602) (lf 141303956283625) (lf 141303956283625)) (lf 878304192388087836))) (node (node (node (lf 872488965) (lf 138551552344142) (lf 872488965) (lf 872488965)) (node (lf 7315267621) (lf 981901273442500692) (lf 7315267621) (lf 7315267621)) (node (lf 778327) (lf 118756382900232) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 8560280149878373056580) (lf 3375377) (lf 3375377))) (node (node (lf 3154255887) (lf 1135007169977434128) (lf 3154255887) (lf 3154255887)) (node (lf 11511056563710617518104) (lf 105013292859412) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8121032745) (lf 882782497342357516) (lf 8121032745) (lf 8121032745)) (lf 3457353)) (node (node (lf 6107127819) (lf 1116998268757737496) (lf 6107127819) (lf 6107127819)) (node (lf 1663051) (lf 122610043371558) (lf 1663051) (lf 1663051)) (node (lf 68727597867123) (lf 882798990016725028) (lf 68727597867123) (lf 68727597867123)) (lf 13086425104)) (node (node (lf 1368103) (lf 7822284270745919422504) (lf 1368103) (lf 1368103)) (node (lf 9003002018649834406084) (lf 1044957722250641476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980599019) (lf 972892979642122282) (lf 16980599019) (lf 16980599019)) (lf 878297596123529256))) (node (node (node (lf 882786900221427845) (lf 136350381572192) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3288719377) (lf 105012487553032) (lf 3288719377) (lf 3288719377)) (node (lf 1876163) (lf 891787497708060680) (lf 1876163) (lf 1876163)) (lf 3359007)) (node (node (lf 5570207763) (lf 116554675683344) (lf 5570207763) (lf 5570207763)) (node (lf 16980074653) (lf 945860935041040404) (lf 16980074653) (lf 16980074653)) (node (lf 15906726059) (lf 8560172032700990390284) (lf 15906726059) (lf 15906726059)) (lf 3391835)) (node (node (lf 10537361549) (lf 6420223628153316507676) (lf 10537361549) (lf 10537361549)) (node (lf 1941725) (lf 14965735472) (lf 1941725) (lf 1941725)) (node (lf 136905641205973) (lf 107756703383588) (lf 136905641205973) (lf 136905641205973)) (lf 13086867472)) (node (node (lf 8486322024707362447522) (lf 7084387489496965791790) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9076798002144061571222) (lf 990907379560972370) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227553884) (lf 990899676335603760) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 878304193596047406))) (node (node (node (lf 1122313) (lf 783712100156669968) (lf 1122313) (lf 1122313)) (node (lf 133602945163411) (lf 122610043125768) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852630117) (lf 1044953869933412360) (lf 7852630117) (lf 7852630117)) (lf 3408175)) (node (node (lf 10182981046450943836164) (lf 783718697226534936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11806492703664705568800) (lf 12818186276) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449731119) (lf 1062930883167944724) (lf 7449731119) (lf 7449731119)) (lf 3178857)) (node (node (lf 1319055) (lf 7822284264148849655836) (lf 1319055) (lf 1319055)) (node (lf 133605361361107) (lf 882810542271004722) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 127557845188644) (lf 16577880279) (lf 16577880279)) (lf 107214866432024)) (node (node (lf 26940786647049) (lf 7822257256844736544822) (lf 26940786647049) (lf 26940786647049)) (node (lf 138003407855819) (lf 1062970471157170268) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 129756868476976) (lf 2105567) (lf 2105567)) (lf 981891933365026870)))) (node (node (node (node (lf 1335429) (lf 981890282822516800) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 8043735284817523802176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121510733455517) (lf 7231790284410349322248) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105597) (lf 129756868476984) (lf 2105597) (lf 2105597))) (node (node (lf 11476787339) (lf 837765192095219728) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 1004410478438940684) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15638257863) (lf 1044912086343516172) (lf 15638257863) (lf 15638257863)) (lf 3375425)) (node (node (lf 963870385950048390) (lf 981884780365135896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6912925767) (lf 129755190755364) (lf 6912925767) (lf 6912925767)) (node (lf 8255332403) (lf 7748524305053594992660) (lf 8255332403) (lf 8255332403)) (lf 3416479)) (node (node (lf 4362346513) (lf 9150368779262130241576) (lf 4362346513) (lf 4362346513)) (node (lf 119311307530389) (lf 120959097602104) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302812360920) (lf 990885382684278826) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 107212853329948))) (node (node (node (lf 1409392645) (lf 1117009268907638868) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 1135023662652194900) (lf 26941189349415) (lf 26941189349415)) (node (lf 1585337444088922204) (lf 747672308155727880) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3178773) (lf 972892981521170502) (lf 3178773) (lf 3178773))) (node (node (lf 5301985295) (lf 1116994970222805008) (lf 5301985295) (lf 5301985295)) (node (lf 11584834533905444192282) (lf 105013292957716) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16712016101) (lf 990868890009862156) (lf 16712016101) (lf 16712016101)) (lf 3359055)) (node (node (lf 14698127515) (lf 138546787237912) (lf 14698127515) (lf 14698127515)) (node (lf 14698504331) (lf 860285396771553322) (lf 14698504331) (lf 14698504331)) (node (lf 13724936103172250681444) (lf 1062942977795899428) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 92369915805712)) (node (node (lf 88859811120685952419553314) (lf 9298023796645367906344) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 9003002017000365523092) (lf 1099000917779185732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846315707) (lf 882803388063301680) (lf 16846315707) (lf 16846315707)) (lf 878307491728326696))) (node (node (node (lf 4764803079) (lf 1135043458626453624) (lf 4764803079) (lf 4764803079)) (node (lf 3288670225) (lf 105012487651336) (lf 3288670225) (lf 3288670225)) (node (lf 1892515) (lf 1062924286098276360) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 10134659219) (lf 136347495694352) (lf 10134659219) (lf 10134659219)) (node (lf 2072733) (lf 990896931314827284) (lf 2072733) (lf 2072733)) (node (lf 16846250155) (lf 8707754992490189996044) (lf 16846250155) (lf 16846250155)) (lf 3375457)) (node (node (lf 14832378013) (lf 7822176177757792567324) (lf 14832378013) (lf 14832378013)) (node (lf 15906414733) (lf 122608834625584) (lf 15906414733) (lf 15906414733)) (node (lf 16980549861) (lf 129749620293668) (lf 16980549861) (lf 16980549861)) (lf 119859854393360)) (node (node (lf 1384489) (lf 7822284274044454305838) (lf 1384489) (lf 1384489)) (node (lf 136354006221012) (lf 1062972121699680338) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980549869) (lf 118760543928368) (lf 16980549869) (lf 16980549869)) (lf 107214061289518))) (node (node (node (lf 2751602697) (lf 981870486713761808) (lf 2751602697) (lf 2751602697)) (node (lf 16443138197) (lf 1062972116733624328) (lf 16443138197) (lf 16443138197)) (node (lf 7852564517) (lf 666609713080860684) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 10537312389) (lf 954855485616750616) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 12818251812) (lf 1597507) (lf 1597507)) (node (lf 16040943791) (lf 8560054943508725055508) (lf 16040943791) (lf 16040943791)) (lf 3482023)) (node (node (lf 1269903) (lf 954848889352650780) (lf 1269903) (lf 1269903)) (node (lf 8929206032956583854226) (lf 1004418177570586674) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 1099008059235991588) (lf 16577650871) (lf 16577650871)) (lf 116561319460888)) (node (node (lf 57727112224777) (lf 864791189248278582) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224371956933029675162) (lf 1062977070374420584) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 1098999263142838320) (lf 2056415) (lf 2056415)) (lf 1135014320695902262)))) (node (node (node (node (lf 1335431) (lf 1116998271643877440) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 1135012667535917120) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16980353237) (lf 765686706262540296) (lf 16980353237) (lf 16980353237)) (node (lf 3162371) (lf 7748524331441874059332) (lf 3162371) (lf 3162371))) (node (node (lf 1946263563) (lf 95663954444304) (lf 1946263563) (lf 1946263563)) (node (lf 66524816023607) (lf 1004418175020449804) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577781959) (lf 765688906225369100) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 10330320810210796666888) (lf 864793387331960856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1035945575395639430) (lf 860280998456541222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662547) (lf 1062968269248233492) (lf 16443662547) (lf 16443662547)) (lf 3383707)) (node (node (lf 12886220956) (lf 819747497601056808) (lf 12886220956) (lf 12886220956)) (node (lf 121510599237829) (lf 129757338239032) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153058410315186392) (lf 990885382684344362) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 981874339434151964))) (node (node (node (lf 4630683653) (lf 1117010368419266646) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 9298276025712291807322) (lf 96218744414351) (lf 96218744414351)) (node (lf 843877) (lf 765686706665242632) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 8707908146763358076998) (lf 3375385) (lf 3375385))) (node (node (lf 26939175837705) (lf 963875879145439248) (lf 26939175837705) (lf 26939175837705)) (node (lf 12550758555) (lf 105013293023252) (lf 12550758555) (lf 12550758555)) (node (lf 1117020816129425576) (lf 882782497342423052) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162451)) (node (node (lf 51129237069845) (lf 1135023662652096536) (lf 51129237069845) (lf 51129237069845)) (node (lf 1663117) (lf 891817740988891178) (lf 1663117) (lf 1663117)) (node (lf 139104933028083) (lf 108856349163556) (lf 139104933028083) (lf 139104933028083)) (lf 107214597963792)) (node (node (lf 96218610196615) (lf 1116985074618466344) (lf 96218610196615) (lf 96218610196615)) (node (lf 12618104422856248573974) (lf 1044957722384859206) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298289549712696230074) (lf 107756703383600) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 981891932425502760))) (node (node (node (lf 10134560903) (lf 100059182202896) (lf 10134560903) (lf 10134560903)) (node (lf 11289668611578869858322) (lf 122604673761288) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1990819) (lf 1062924286098341896) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 14161207443) (lf 783712100156669976) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 1062954525352886292) (lf 516155) (lf 516155)) (node (lf 1639378441399517284) (lf 1062968268711362572) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3490145)) (node (node (lf 8117288054694580748428) (lf 6715398554930970476572) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12322920488879339913230) (lf 120959097602096) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2023543) (lf 1062957271447273508) (lf 2023543) (lf 2023543)) (lf 138549404860432)) (node (node (lf 57727112241189) (lf 9150449847353957941294) (lf 57727112241189) (lf 57727112241189)) (node (lf 16644776150) (lf 122610312216668) (lf 16644776150) (lf 16644776150)) (node (lf 1056891) (lf 1098987168514752560) (lf 1056891) (lf 1056891)) (lf 107214061436974))) (node (node (node (lf 9195012228) (lf 783718697226534928) (lf 9195012228) (lf 9195012228)) (node (lf 31339772796967) (lf 1004384090159480844) (lf 31339772796967) (lf 31339772796967)) (node (lf 15638241477) (lf 8559955859918876213260) (lf 15638241477) (lf 15638241477)) (lf 3326259)) (node (node (lf 1237015) (lf 1134999473395925016) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 108864469516324) (lf 680003) (lf 680003)) (node (lf 1958121) (lf 909808493555744788) (lf 1958121) (lf 1958121)) (lf 3309941)) (node (node (lf 1564823) (lf 981870487116922908) (lf 1564823) (lf 1564823)) (node (lf 64327672045651) (lf 1044957721042681906) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440393785) (lf 91263223595046) (lf 66528440393785) (lf 66528440393785)) (lf 13087014936)) (node (node (lf 57728185999369) (lf 9150449851752004452406) (lf 57728185999369) (lf 57728185999369)) (node (lf 53332555817045) (lf 5460866824533992112136) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023615) (lf 972892980178993202) (lf 2023615) (lf 2023615)) (lf 981891933633462330))))) (node (node (node (node (node (lf 155655) (lf 1135014320964337722) (lf 155655) (lf 155655)) (node (lf 127554691580040) (lf 1135007169977778230) (lf 127554691580040) (lf 127554691580040)) (node (lf 68725718605853) (lf 7231754255613330292744) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 990900775847247928) (lf 8658067577) (lf 8658067577))) (node (node (lf 1138699) (lf 954855485616750608) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 860280996711710732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7449944167) (lf 76969572335628) (lf 7449944167) (lf 7449944167)) (lf 3309881)) (node (node (lf 5838659603) (lf 95663954444312) (lf 5838659603) (lf 5838659603)) (node (lf 1613893) (lf 122609640030244) (lf 1613893) (lf 1613893)) (node (lf 140753462198504) (lf 1098959680723877908) (lf 140753462198504) (lf 140753462198504)) (lf 3449251)) (node (node (lf 2214830105) (lf 9298275991627431346204) (lf 2214830105) (lf 2214830105)) (node (lf 64327672045637) (lf 122608700391480) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554793) (lf 972885282792177702) (lf 136905775554793) (lf 136905775554793)) (lf 878297595318222876))) (node (node (node (lf 1597587) (lf 10939531342) (lf 1597587) (lf 1597587)) (node (lf 7315218469) (lf 136347495694414) (lf 7315218469) (lf 7315218469)) (node (lf 1826911) (lf 891787497707962376) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 1044953873959944260) (lf 3326211) (lf 3326211))) (node (node (lf 85771370446980) (lf 954863182198259728) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524816023593) (lf 1062972117002059788) (lf 66524816023593) (lf 66524816023593)) (node (lf 8121032807) (lf 8707628891700623392780) (lf 8121032807) (lf 8121032807)) (lf 3293509)) (node (node (lf 3959660571) (lf 954868679756480536) (lf 3959660571) (lf 3959660571)) (node (lf 7046995977) (lf 1004410480183771174) (lf 7046995977) (lf 7046995977)) (node (lf 16846315699) (lf 1044926379994693668) (lf 16846315699) (lf 16846315699)) (lf 3539327)) (node (node (lf 1400995) (lf 7822257249148155150376) (lf 1400995) (lf 1400995)) (node (lf 134704738771093) (lf 1004418178778546244) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389615675) (lf 972886382572257322) (lf 8389615675) (lf 8389615675)) (lf 1134996726765027356))) (node (node (node (lf 10000375941) (lf 1117012567442522202) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 1004379691844468744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1892581) (lf 8707628889501600137224) (lf 1892581) (lf 1892581)) (lf 3473693)) (node (node (lf 1204243) (lf 6443089936) (lf 1204243) (lf 1204243)) (node (lf 16980123835) (lf 1004411578487455764) (lf 16980123835) (lf 16980123835)) (node (lf 16040960235) (lf 7748515293456293724172) (lf 16040960235) (lf 16040960235)) (lf 3424599)) (node (node (lf 10478164980977407000588) (lf 136347495694360) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1810629) (lf 1062954526829281322) (lf 1810629) (lf 1810629)) (node (lf 139104933028069) (lf 129749620228132) (lf 139104933028069) (lf 139104933028069)) (lf 105564055535632)) (node (node (lf 127005875364007) (lf 7822239238048180518958) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311441649815) (lf 1044957722653294666) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658419804) (lf 891820483057057840) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 819750800632234030))) (node (node (node (lf 11208417415) (lf 136347495104528) (lf 11208417415) (lf 11208417415)) (node (lf 16308953267) (lf 945860934235734024) (lf 16308953267) (lf 16308953267)) (node (lf 7852597349) (lf 8707754990291166740488) (lf 7852597349) (lf 7852597349)) (lf 3211559)) (node (node (lf 46731190542357) (lf 85768349646872) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564855) (lf 122606686879780) (lf 1564855) (lf 1564855)) (node (lf 2072813) (lf 765693303332306964) (lf 2072813) (lf 2072813)) (lf 3260771)) (node (node (lf 86441664369572614215221262) (lf 8043600157037493141532) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102158438020455122562727954) (lf 134153237332016) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 1062960569982205988) (lf 16712130791) (lf 16712130791)) (lf 95668450738200)) (node (node (lf 57728185999399) (lf 1135002771931267118) (lf 57728185999399) (lf 57728185999399)) (node (lf 67626072694859) (lf 134155385634932) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105595) (lf 1098993765584617520) (lf 2105595) (lf 2105595)) (lf 864791194952532022)))) (node (node (node (node (lf 1106053) (lf 954870336271843392) (lf 1106053) (lf 1106053)) (node (lf 3959808043) (lf 1135009369001033786) (lf 3959808043) (lf 3959808043)) (node (lf 68725718556701) (lf 666607514057605128) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 118761349333048) (lf 8658034753) (lf 8658034753))) (node (node (lf 9597722763) (lf 1116985074618007568) (lf 9597722763) (lf 9597722763)) (node (lf 855784546461073558) (lf 105012756152332) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6912794663) (lf 945832893064970252) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 12282159239) (lf 864791188308672536) (lf 12282159239) (lf 12282159239)) (node (lf 1630279) (lf 122610311200804) (lf 1630279) (lf 1630279)) (node (lf 7852679251) (lf 972885281584218132) (lf 7852679251) (lf 7852679251)) (lf 3219847)) (node (node (lf 2214797329) (lf 783718699374067752) (lf 2214797329) (lf 2214797329)) (node (lf 121510599237843) (lf 122609640030264) (lf 121510599237843) (lf 121510599237843)) (node (lf 141303956283609) (lf 882798990016774186) (lf 141303956283609) (lf 141303956283609)) (lf 864780749122306076))) (node (node (node (lf 1409359877) (lf 963886881576763476) (lf 1409359877) (lf 1409359877)) (node (lf 7315267597) (lf 9150566961834990714964) (lf 7315267597) (lf 7315267597)) (node (lf 778319) (lf 990866690986508296) (lf 778319) (lf 778319)) (node (lf 3408145) (lf 8707908145663846449220) (lf 3408145) (lf 3408145))) (node (node (lf 5301739535) (lf 864793387331960848) (lf 5301739535) (lf 5301739535)) (node (lf 11511308769138242404392) (lf 122605478903828) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 13282196222757368004648) (lf 891789696731316236) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244363)) (node (node (lf 6107389979) (lf 1135012667535654936) (lf 6107389979) (lf 6107389979)) (node (lf 58829979639883) (lf 1062954526560845862) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727597867109) (lf 891806189405683748) (lf 68727597867109) (lf 68727597867109)) (lf 89620666875920)) (node (node (lf 30239724216359) (lf 8043645199630836695080) (lf 30239724216359) (lf 30239724216359)) (node (lf 8117540287063797563540) (lf 1062957277017636932) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980599003) (lf 1044953872215113770) (lf 16980599003) (lf 16980599003)) (lf 878301994170105896))) (node (node (node (lf 1105927) (lf 136352529055840) (lf 1105927) (lf 1105927)) (node (lf 26941189333009) (lf 122604673597448) (lf 26941189333009) (lf 26941189333009)) (node (lf 1925351) (lf 118756382998536) (lf 1925351) (lf 1925351)) (lf 3408159)) (node (node (lf 3422740499) (lf 1135023662652096528) (lf 3422740499) (lf 3422740499)) (node (lf 1581213) (lf 1004418175557320724) (lf 1581213) (lf 1581213)) (node (lf 16040943819) (lf 8707745985290935238668) (lf 16040943819) (lf 16040943819)) (lf 3440987)) (node (node (lf 14832345243) (lf 6715371533333206204444) (lf 14832345243) (lf 14832345243)) (node (lf 1810573) (lf 107764957872176) (lf 1810573) (lf 1810573)) (node (lf 16712114405) (lf 108856349229092) (lf 16712114405) (lf 16712114405)) (lf 116561319460880)) (node (node (lf 8486285992611741450374) (lf 837765194645454894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9076798002144061472918) (lf 1004423677276291154) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025498824900700) (lf 1044942872669356080) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 864786796906020910))) (node (node (node (lf 1677795335) (lf 819740897712504848) (lf 1677795335) (lf 1677795335)) (node (lf 8929061901273685835922) (lf 990896930509520904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7315693637) (lf 1062968268442927112) (lf 7315693637) (lf 7315693637)) (lf 3457327)) (node (node (lf 10182981046451145187332) (lf 819747494782369816) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11806492703664705503264) (lf 14965669924) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1958123) (lf 972868788909555732) (lf 1958123) (lf 1958123)) (lf 3211625)) (node (node (lf 1564833) (lf 9150449837458353291292) (lf 1564833) (lf 1564833)) (node (lf 8929206034056162730178) (lf 1004410480989077554) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 129756868476964) (lf 16577880247) (lf 16577880247)) (lf 107215269134360)) (node (node (lf 57727649128485) (lf 8043618185729653817398) (lf 57727649128485) (lf 57727649128485)) (node (lf 138003407855771) (lf 1062972122370768988) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 134154915053616) (lf 2105535) (lf 2105535)) (lf 100066497658934)))) (node (node (node (node (lf 1597573) (lf 981891934036115520) (lf 1597573) (lf 1597573)) (node (lf 1053944579064422562) (lf 954868680561950784) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16980353243) (lf 7305577260705321746440) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 134154915053624) (lf 2105593) (lf 2105593))) (node (node (lf 11476885643) (lf 864786790262095888) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 891817738975625228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257831) (lf 1062926485121433612) (lf 15638257831) (lf 15638257831)) (lf 3408193)) (node (node (lf 31337759301653) (lf 100062001020952) (lf 31337759301653) (lf 31337759301653)) (node (lf 126458200121538) (lf 129757338239012) (lf 126458200121538) (lf 126458200121538)) (node (lf 7718199347) (lf 8117459186528457113620) (lf 7718199347) (lf 7718199347)) (lf 3506557)) (node (node (lf 6509830161) (lf 9297942731852075089960) (lf 6509830161) (lf 6509830161)) (node (lf 134704470319301) (lf 127556167467064) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153058410315284712) (lf 1044928579018031146) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 954852741669879836))) (node (node (node (lf 2483134469) (lf 981902379597906006) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 981902372954128470) (lf 61026049777679) (lf 61026049777679)) (node (lf 1585320401457348640) (lf 747672308692598792) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277077) (lf 990910678565617734) (lf 3277077) (lf 3277077))) (node (node (lf 11745222795) (lf 1135009369000722448) (lf 11745222795) (lf 11745222795)) (node (lf 11585104751532957909018) (lf 122605479002132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241449) (lf 1044912086343614476) (lf 15638241449) (lf 15638241449)) (lf 3440975)) (node (node (lf 14698373275) (lf 981901273039798296) (lf 14698373275) (lf 14698373275)) (node (lf 1053962173196812426) (lf 105014769418282) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724918087124272316500) (lf 1098971775351734308) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 107213658325008)) (node (node (lf 88859811084653856798556166) (lf 954855485617061928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9003002018649834291348) (lf 1004418178912763974) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16846250203) (lf 891810587452260400) (lf 16846250203) (lf 16846250203)) (lf 107213658636328))) (node (node (node (lf 2617368583) (lf 85763786211344) (lf 2617368583) (lf 2617368583)) (node (lf 4362477585) (lf 122604673695752) (lf 4362477585) (lf 4362477585)) (node (lf 1990891) (lf 1098953083654111240) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 10403094675) (lf 138546787385360) (lf 10403094675) (lf 10403094675)) (node (lf 138551351525532) (lf 1004423673115541524) (lf 138551351525532) (lf 138551351525532)) (node (lf 15772246187) (lf 8707809035685718540300) (lf 15772246187) (lf 15772246187)) (lf 3408225)) (node (node (lf 10537312397) (lf 756690505747988508) (lf 10537312397) (lf 10537312397)) (node (lf 15906611341) (lf 115461539381296) (lf 15906611341) (lf 15906611341)) (node (lf 16980549845) (lf 891820483057057828) (lf 16980549845) (lf 16980549845)) (lf 10939531280)) (node (node (lf 26940786663461) (lf 7896071250339426730030) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564376788) (lf 1098993770618060882) (lf 14564376788) (lf 14564376788)) (node (lf 16980549853) (lf 990900775847247920) (lf 16980549853) (lf 16980549853)) (lf 954870335063883822))) (node (node (node (lf 2751668233) (lf 85768349646864) (lf 2751668233) (lf 2751668233)) (node (lf 2007189) (lf 1098983321566609416) (lf 2007189) (lf 2007189)) (node (lf 6778560549) (lf 666609713886167052) (lf 6778560549) (lf 6778560549)) (lf 3195187)) (node (node (lf 117108525670533) (lf 981877083783626776) (lf 117108525670533) (lf 117108525670533)) (node (lf 565315) (lf 14965735460) (lf 565315) (lf 565315)) (node (lf 16040911023) (lf 8707628896098669903892) (lf 16040911023) (lf 16040911023)) (lf 3178869)) (node (node (lf 1564827) (lf 9150539909450900865052) (lf 1564827) (lf 1564827)) (node (lf 8929206034056095482002) (lf 118760075051058) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 765703199339659302) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 117658683621400)) (node (node (lf 31339370061833) (lf 7822284278442500816950) (lf 31339370061833) (lf 31339370061833)) (node (lf 9224371956933029609626) (lf 1099005865245966440) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 1062977062656868400) (lf 2056383) (lf 2056383)) (lf 864793393975787578)))) (node (node (node (node (lf 1597575) (lf 1116999922857476160) (lf 1597575) (lf 1597575)) (node (lf 3288686629) (lf 9298276011418640646208) (lf 3288686629) (lf 3288686629)) (node (lf 14832803997) (lf 74770012209160) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 972886384317087812) (lf 3219847) (lf 3219847))) (node (node (lf 1946296333) (lf 1116988373152940048) (lf 1946296333) (lf 1946296333)) (node (lf 31339772715033) (lf 118760074739724) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577781927) (lf 7231889365801174908940) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 10330428900450345598996) (lf 954865381221548056) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1035945575395639430) (lf 105014500917286) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443662515) (lf 1098997066267262996) (lf 16443662515) (lf 16443662515)) (lf 3408255)) (node (node (lf 303139) (lf 9150404808059149271080) (lf 303139) (lf 303139)) (node (lf 134705007239381) (lf 134153237332024) (lf 134705007239381) (lf 134705007239381)) (node (lf 1153058410180968664) (lf 1062942977796014122) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 981891931620196380))) (node (node (node (lf 4630814725) (lf 1135024766928781398) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 1135043453861691488) (lf 131403384971407) (lf 131403384971407)) (node (lf 942181) (lf 7231889363602151653384) (lf 942181) (lf 942181)) (node (lf 3424537) (lf 9003056051943247773766) (lf 3424537) (lf 3424537))) (node (node (lf 10035172900632860393480) (lf 981890277923356688) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16845856939) (lf 122605479067668) (lf 16845856939) (lf 16845856939)) (node (lf 1925227) (lf 891789696731381772) (lf 1925227) (lf 1925227)) (lf 3227987)) (node (node (lf 51129237020685) (lf 1135024762163740696) (lf 51129237020685) (lf 51129237020685)) (node (lf 15906463941) (lf 118760074985514) (lf 15906463941) (lf 15906463941)) (node (lf 16712114419) (lf 115454224236580) (lf 16712114419) (lf 16712114419)) (lf 102258473984016)) (node (node (lf 127005338443943) (lf 1134999473396383784) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311441748167) (lf 1062972120894373958) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 108856349229104) (lf 2072701) (lf 2072701)) (lf 92369916264488))) (node (node (node (lf 11208302727) (lf 102258473893904) (lf 11208302727) (lf 11208302727)) (node (lf 11289920813158002606098) (lf 882810539452432392) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1597603) (lf 972885280778911752) (lf 1597603) (lf 1597603)) (lf 3260709)) (node (node (lf 14161240211) (lf 819740897712504856) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 1062972117538930708) (lf 516151) (lf 516151)) (node (lf 16980484331) (lf 8560280119092047478796) (lf 16980484331) (lf 16980484331)) (lf 3514795)) (node (node (lf 270363) (lf 7084333436405832597532) (lf 270363) (lf 270363)) (node (lf 1728595) (lf 122610311200816) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 1098986069003108388) (lf 8121147479) (lf 8121147479)) (lf 138546787147792)) (node (node (lf 31339370061863) (lf 9298023799943902789678) (lf 31339370061863) (lf 31339370061863)) (node (lf 16644776148) (lf 127558315868264) (lf 16644776148) (lf 16644776148)) (node (lf 1056879) (lf 118760812396592) (lf 1056879) (lf 1056879)) (lf 1116988376039227438))) (node (node (node (lf 92368171745412) (lf 819747494782369808) (lf 92368171745412) (lf 92368171745412)) (node (lf 65424767508519) (lf 105012755988492) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443613413) (lf 8707529812508821061644) (lf 16443613413) (lf 16443613413)) (lf 3359031)) (node (node (lf 1677910035) (lf 819750793317302296) (lf 1677910035) (lf 1677910035)) (node (lf 1614019) (lf 122608834625572) (lf 1614019) (lf 1614019)) (node (lf 17248919785) (lf 945837291111579668) (lf 17248919785) (lf 17248919785)) (lf 3342709)) (node (node (lf 1826967) (lf 9150566931048665137180) (lf 1826967) (lf 1826967)) (node (lf 51132995624981) (lf 1062972119552196658) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 118758396264486) (lf 66528306077753) (lf 66528306077753)) (lf 136352529055768)) (node (node (lf 128104447402121) (lf 9298023804341949300790) (lf 128104447402121) (lf 128104447402121)) (node (lf 68725987057755) (lf 630578717038575624) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 118760409694264) (lf 1958111) (lf 1958111)) (lf 102265520914490))))) (node (node (node (node (node (lf 155659) (lf 105564055650368) (lf 155659) (lf 155659)) (node (lf 127554691580040) (lf 9298276005921082507318) (lf 127554691580040) (lf 127554691580040)) (node (lf 68725987057749) (lf 972854494452875272) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 1044943972181000248) (lf 8658067553) (lf 8658067553))) (node (node (lf 5033271307) (lf 963862685005709328) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730988573316399126) (lf 105012756086796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7986815079) (lf 882782497342259212) (lf 7986815079) (lf 7986815079)) (lf 3359035)) (node (node (lf 5838921751) (lf 1116988373152940056) (lf 5838921751) (lf 5838921751)) (node (lf 11953940565910645915652) (lf 14497079332) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990771) (lf 118757188370452) (lf 1990771) (lf 1990771)) (lf 3506553)) (node (node (lf 2214830097) (lf 6715398561528040243240) (lf 2214830097) (lf 2214830097)) (node (lf 51132995510293) (lf 108864469516344) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775554777) (lf 972892979373686822) (lf 136905775554777) (lf 136905775554777)) (lf 878301993364799516))) (node (node (node (lf 7158066364012550996100) (lf 13087014990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315218445) (lf 138546787385422) (lf 7315218445) (lf 7315218445)) (node (lf 794719) (lf 909801896485879816) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 1062968272469459012) (lf 3260681) (lf 3260681))) (node (node (lf 1140973579) (lf 100062001020944) (lf 1140973579) (lf 1140973579)) (node (lf 66524816023577) (lf 1098983321835044876) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274537) (lf 9002776796880513089548) (lf 7047274537) (lf 7047274537)) (lf 3342661)) (node (node (lf 6107144219) (lf 981890277923356696) (lf 6107144219) (lf 6107144219)) (node (lf 180326886850568) (lf 1004411579695415334) (lf 180326886850568) (lf 180326886850568)) (node (lf 16309182643) (lf 93461709930532) (lf 16309182643) (lf 16309182643)) (lf 107212852977692)) (node (node (lf 1466531) (lf 837761896110571560) (lf 1466531) (lf 1466531)) (node (lf 121510330671253) (lf 122610043617348) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255135803) (lf 8560181056392919564330) (lf 8255135803) (lf 8255135803)) (lf 1135014318951071772))) (node (node (node (lf 13221601413) (lf 1135026963804553306) (lf 13221601413) (lf 13221601413)) (node (lf 3288719401) (lf 860268901815189512) (lf 3288719401) (lf 3288719401)) (node (lf 1925349) (lf 74770549178376) (lf 1925349) (lf 1925349)) (lf 3490077)) (node (node (lf 1812111379) (lf 138546787237904) (lf 1812111379) (lf 1812111379)) (node (lf 1532061) (lf 909832138022010900) (lf 1532061) (lf 1532061)) (node (lf 16846266603) (lf 972885281047347212) (lf 16846266603) (lf 16846266603)) (lf 3490135)) (node (node (lf 10478164982626875768844) (lf 138546787385368) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1941701) (lf 1098983323848310826) (lf 1941701) (lf 1941701)) (node (lf 139104933028053) (lf 134148203610148) (lf 139104933028053) (lf 139104933028053)) (lf 107215269134352)) (node (node (lf 127005338427527) (lf 819750796135940142) (lf 127005338427527) (lf 127005338427527)) (node (lf 9076798002144061571270) (lf 118761350226002) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227619436) (lf 945863679390810160) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 878301994572759086))) (node (node (node (lf 13355901063) (lf 138546786795536) (lf 13355901063) (lf 13355901063)) (node (lf 12550824083) (lf 1004418174752014344) (lf 12550824083) (lf 12550824083)) (node (lf 7047258181) (lf 9002902895471056437256) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 10182981046451145187346) (lf 1116978477548142616) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1564847) (lf 105014769303588) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 81367081975828) (lf 1957999) (lf 1957999)) (lf 3309923)) (node (node (lf 1319067) (lf 819740900531290140) (lf 1319067) (lf 1319067)) (node (lf 120410953392339) (lf 105015306289202) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130775) (lf 118761349333028) (lf 16712130775) (lf 16712130775)) (lf 107214061027352)) (node (node (lf 57727112241161) (lf 9298276001523035996206) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033349713947) (lf 1044956072647655516) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105591) (lf 120960775323696) (lf 2105591) (lf 2105591)) (lf 878307492667850806)))) (node (node (node (node (lf 1138821) (lf 963875884313002048) (lf 1138821) (lf 1138821)) (node (lf 129205167055019) (lf 9298276008120105762874) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832853205) (lf 6272559592575707807752) (lf 14832853205) (lf 14832853205)) (node (lf 8657838145) (lf 1044950569250865208) (lf 8657838145) (lf 8657838145))) (node (node (lf 10403029131) (lf 1134999473395925008) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974220161190) (lf 122604942196748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16040927463) (lf 118756651335692) (lf 16040927463) (lf 16040927463)) (lf 3522875)) (node (node (lf 14429642887) (lf 100060793061400) (lf 14429642887) (lf 14429642887)) (node (lf 5839118407) (lf 127556167467044) (lf 5839118407) (lf 5839118407)) (node (lf 7852679219) (lf 8117450179329202356244) (lf 7852679219) (lf 7852679219)) (lf 3375485)) (node (node (lf 4362346521) (lf 7822203205952626606120) (lf 4362346521) (lf 4362346521)) (node (lf 119311307530437) (lf 14497079352) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641238745) (lf 891806189405732906) (lf 136905641238745) (lf 136905641238745)) (lf 878307490923020316))) (node (node (node (lf 2483101701) (lf 981901277938794580) (lf 2483101701) (lf 2483101701)) (node (lf 7315169293) (lf 9298140914424935563348) (lf 7315169293) (lf 7315169293)) (node (lf 1827035) (lf 1044909887320260616) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 9003056050843736145988) (lf 3457297) (lf 3457297))) (node (node (lf 5301723147) (lf 102259816349712) (lf 5301723147) (lf 5301723147)) (node (lf 1531963) (lf 1004393986301149204) (lf 1531963) (lf 1531963)) (node (lf 16712016103) (lf 945832893065068556) (lf 16712016103) (lf 16712016103)) (lf 3260747)) (node (node (lf 10537361555) (lf 116553870327832) (lf 10537361555) (lf 10537361555)) (node (lf 12175328519691862294538) (lf 1099000915765919782) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867093) (lf 118758664650788) (lf 68727597867093) (lf 68727597867093)) (lf 107212852920336)) (node (node (lf 56628540203047) (lf 864783493874843688) (lf 56628540203047) (lf 56628540203047)) (node (lf 9003002018649834406036) (lf 1062972120760156228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980598971) (lf 1062968270724628522) (lf 16980598971) (lf 16980598971)) (lf 878304193193394216))) (node (node (node (lf 1006706695) (lf 138549404860512) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622097) (lf 1004393985495842824) (lf 35737416622097) (lf 35737416622097)) (node (lf 1990887) (lf 990866690986606600) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 3422773267) (lf 119853210615824) (lf 3422773267) (lf 3422773267)) (node (lf 2072769) (lf 118760074805268) (lf 2072769) (lf 2072769)) (node (lf 16040943787) (lf 972886380558991372) (lf 16040943787) (lf 16040943787)) (lf 3539291)) (node (node (lf 88521223348365) (lf 6862945485923151052828) (lf 88521223348365) (lf 88521223348365)) (node (lf 1941645) (lf 122608700391472) (lf 1941645) (lf 1941645)) (node (lf 16712114389) (lf 14495973412) (lf 16712114389) (lf 16712114389)) (lf 117660831105040)) (node (node (lf 8486322021408760414342) (lf 9150422825756193669166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798001593970114710) (lf 1044950575089516626) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599029) (lf 1062957271447273520) (lf 16980599029) (lf 16980599029)) (lf 878307492130979886))) (node (node (node (lf 22541666230281) (lf 864776894657298448) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466517) (lf 1044940126038065160) (lf 1466517) (lf 1466517)) (node (lf 7315693605) (lf 8707908112678497615880) (lf 7315693605) (lf 7315693605)) (lf 3506479)) (node (node (lf 10537312403) (lf 864783491727163416) (lf 10537312403) (lf 10537312403)) (node (lf 96718788228421268019740704) (lf 105015306240036) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1958119) (lf 765693303735009300) (lf 1958119) (lf 1958119)) (lf 3244397)) (node (node (lf 1826977) (lf 981870486714171420) (lf 1826977) (lf 1826977)) (node (lf 8043744303020015894674) (lf 1004411580500721714) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 1062970465587003428) (lf 16577781975) (lf 16577781975)) (lf 13086867480)) (node (node (lf 31338833158153) (lf 837769592691966006) (lf 31338833158153) (lf 31338833158153)) (node (lf 9224371956933029675210) (lf 1098999268176199772) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 1044956066809086000) (lf 2056439) (lf 2056439)) (lf 107214598307894)))) (node (node (node (node (lf 1138823) (lf 105564055797824) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 9298113881832055013440) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832853149) (lf 8559955857719852957704) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 1044956066809086008) (lf 17249018049) (lf 17249018049))) (node (node (lf 13624500363) (lf 954858784151683088) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558569) (lf 1004411577950584844) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040911047) (lf 1098955282677268492) (lf 16040911047) (lf 16040911047)) (lf 3473729)) (node (node (lf 31338296188949) (lf 1116992771199516696) (lf 31338296188949) (lf 31338296188949)) (node (lf 117661100425350) (lf 134153237332004) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577896691) (lf 8560181044298291658772) (lf 16577896691) (lf 16577896691)) (lf 3539325)) (node (node (lf 6510092321) (lf 7084369471799921393704) (lf 6510092321) (lf 6510092321)) (node (lf 117112149942421) (lf 127558314950712) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058410315284696) (lf 1062942977795948586) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 963877533110681628))) (node (node (node (lf 4630618117) (lf 117658683703382) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 9298140915524447191126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12987084341976450695200) (lf 7748380183268449107976) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293461) (lf 1044953874094161990) (lf 3293461) (lf 3293461))) (node (node (lf 11745222791) (lf 105558351282192) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751532957843482) (lf 860285395295158292) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136904835899561) (lf 1062926485121531916) (lf 136904835899561) (lf 136904835899561)) (lf 3457359)) (node (node (lf 8043618171440365453450) (lf 116554675683352) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663173) (lf 882810541734133802) (lf 1663173) (lf 1663173)) (node (lf 13724936101522781798484) (lf 3758489636) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 95668450738192)) (node (node (lf 88859811120682653817520134) (lf 1134999473396236328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761367) (lf 122610043633734) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 945853783786012720) (lf 16846250171) (lf 16846250171)) (lf 954870334661230632))) (node (node (node (lf 4765048839) (lf 92361661284368) (lf 4765048839) (lf 4765048839)) (node (lf 35737416572945) (lf 1004400582565707784) (lf 35737416572945) (lf 35737416572945)) (node (lf 1925315) (lf 891787497708126216) (lf 1925315) (lf 1925315)) (lf 3178789)) (node (node (lf 12013707411) (lf 1135043453861691408) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1044940126843371540) (lf 1564735) (lf 1564735)) (node (lf 9224444023324234301610) (lf 9002956940865608237068) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440993)) (node (node (lf 14832345237) (lf 9150341751067296202780) (lf 14832345237) (lf 14832345237)) (node (lf 1062970471896088716) (lf 14497079344) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16443547861) (lf 118760409694244) (lf 16443547861) (lf 16443547861)) (lf 13087014928)) (node (node (lf 31338833174565) (lf 8043645202929371578414) (lf 31338833174565) (lf 31338833174565)) (node (lf 136354006221012) (lf 1099000918718709842) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980484317) (lf 1044943972181000240) (lf 16980484317) (lf 16980484317)) (lf 981891932828155950))) (node (node (node (lf 79790579942186610048679940) (lf 1116978477548142608) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16376021140) (lf 1099000913752653832) (lf 16376021140) (lf 16376021140)) (node (lf 15906709733) (lf 7231790286609372577804) (lf 15906709733) (lf 15906709733)) (lf 3277107)) (node (node (lf 14295474325) (lf 92365419511832) (lf 14295474325) (lf 14295474325)) (node (lf 581699) (lf 107764957872164) (lf 581699) (lf 581699)) (node (lf 16040960233) (lf 882786895388868628) (lf 16040960233) (lf 16040960233)) (lf 3195253)) (node (node (lf 1826971) (lf 9298113862040845713436) (lf 1826971) (lf 1826971)) (node (lf 1744981) (lf 122610043469874) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 972870989140803622) (lf 2039929) (lf 2039929)) (lf 117660831105048)) (node (node (lf 57728186064937) (lf 8043645207327418089526) (lf 57728186064937) (lf 57728186064937)) (node (lf 9224371956382669815962) (lf 1099005867393450088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 1099008059235991600) (lf 2023663) (lf 2023663)) (lf 878307492936286266)))) (node (node (node (node (lf 1204363) (lf 1135012670153392192) (lf 1204363) (lf 1204363)) (node (lf 3288686605) (lf 116554675683406) (lf 3288686605) (lf 3288686605)) (node (lf 139103053717661) (lf 801715503818375176) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260675) (lf 8707755023276515573828) (lf 3260675) (lf 3260675))) (node (node (lf 1946263557) (lf 1135002771930857488) (lf 1946263557) (lf 1946263557)) (node (lf 66524279136297) (lf 122610043158540) (lf 66524279136297) (lf 66524279136297)) (node (lf 15503777959) (lf 7305676342096147333132) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 10330428900450345598984) (lf 102261024309272) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7047012421) (lf 122606686961702) (lf 7047012421) (lf 7047012421)) (node (lf 16577880275) (lf 91262686642212) (lf 16577880275) (lf 16577880275)) (lf 3441023)) (node (node (lf 319523) (lf 9297978760649094119464) (lf 319523) (lf 319523)) (node (lf 121510599237781) (lf 134155384815672) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056315) (lf 7305793452179133595690) (lf 2056315) (lf 2056315)) (lf 89620667432988))) (node (node (node (lf 9463472261) (lf 119857706958938) (lf 9463472261) (lf 9463472261)) (node (lf 855780147877691534) (lf 12818571300) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 942183) (lf 7305676339897124077576) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 1044953874899468370) (lf 3490073) (lf 3490073))) (node (node (lf 10035244966473436872716) (lf 105559559241744) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 138001260109995) (lf 882810540257738772) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742795) (lf 1044912086343680012) (lf 7315742795) (lf 7315742795)) (lf 3277139)) (node (node (lf 10477894764999764770828) (lf 119853210615832) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624713357) (lf 990896932791222314) (lf 13624713357) (lf 13624713357)) (node (lf 139104664576213) (lf 14495907876) (lf 139104664576213) (lf 139104664576213)) (lf 102265520603152)) (node (node (lf 100616656707719) (lf 9298275998224501112872) (lf 100616656707719) (lf 100616656707719)) (node (lf 135804250415315) (lf 1098987173548294214) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084829) (lf 14495973424) (lf 68727732084829) (lf 68727732084829)) (lf 107213658783784))) (node (node (node (lf 13355786375) (lf 105557411430416) (lf 13355786375) (lf 13355786375)) (node (lf 11289920815357025861650) (lf 1004410478170505224) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929278100447367282850) (lf 8707745983091911983112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 14161436819) (lf 864776894657298456) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 1098983322371915796) (lf 516143) (lf 516143)) (node (lf 1941739) (lf 8707854071681992327180) (lf 1941739) (lf 1941739)) (lf 3539297)) (node (node (lf 221207) (lf 783712103512260636) (lf 221207) (lf 221207)) (node (lf 50033618231379) (lf 127556167467056) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 118760543928356) (lf 8121147447) (lf 8121147447)) (lf 138551552344080)) (node (node (lf 26940786663433) (lf 95663954706478) (lf 26940786663433) (lf 26940786663433)) (node (lf 51133398278219) (lf 129756869156972) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056831) (lf 118761349333040) (lf 1056831) (lf 1056831)) (lf 1116999921649516590))) (node (node (node (lf 92368171745412) (lf 837761893560287248) (lf 92368171745412) (lf 92368171745412)) (node (lf 65424633258007) (lf 122604942032908) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443547845) (lf 747674506507878412) (lf 16443547845) (lf 16443547845)) (lf 3424567)) (node (node (lf 1677910023) (lf 837765192095219736) (lf 1677910023) (lf 1677910023)) (node (lf 1630403) (lf 111063492804644) (lf 1630403) (lf 1630403)) (node (lf 1941737) (lf 118757188304916) (lf 1941737) (lf 1941737)) (lf 3252619)) (node (node (lf 1826959) (lf 9298140883638609985564) (lf 1826959) (lf 1826959)) (node (lf 64327135158341) (lf 1098983324385181746) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515496) (lf 1044926379994775590) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 138551552344088)) (node (node (lf 11342758024) (lf 1116992771199713334) (lf 11342758024) (lf 11342758024)) (node (lf 53332555816989) (lf 6272523563778688778248) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 909835981346619448) (lf 1958079) (lf 1958079)) (lf 107214866743354))))))
set_option maxRecDepth 524288 in
private def p21648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5b60b68e5e833b06742ce46dd807e39ba368c03b1ced1ae601f807c84b7068412d42ef85b20bba11bc2df046d1a760c98e4e850b0b7414241b7833e06da0d9c19f036506d60cf81b48363067c0d8423985be08e2143c2dd050d06a60ce81a884bf068412f436385b23912175c2d905d50c1e17a830685f70bec1b1436185f60d821acc42d06b1193e34e864e8d371a7434d468f8d3a1a3a340c69d0d0119c634e867082cb1b740b246478dba191a348c6dd0d7118c636e86308c7f1b7431f400b8d22002a330c6910cc119ee348867a8d831b4436046b78de61ada355c6f30d5519b6379866c8d8b1c1436246a98e0a1aa237cc7130e211b2e38986ca8d131c4c34446e58e361b92312c71b0c491b2638d86c88d671c6c35946878e361a1a33ec71b0cf91bc637886f88d5b1bfc35646e18e161b8230dc70b0c351aee38586ba8bc71c842f1471d8e4a178a38cc71d0bc51ba639185e28dcf1c7c2f146e58e32178a221c6e508851b8e37184428dc31b8422146558dd2110a329c6e70885059632981648ca319440b2464f8caa0592325c64f02c91896325816480171894005461f8c3e002a30dc61b00150ace16d82b2856b0b6c15a42b785b60ada1f4c42907d10ee621583b8877710ac1dd435b885a0d6a197c2f9065d0d9617d83649d5b109c21b4433884e10ca21ac427086934660cb8d1886170bf41854e59885e396274ec1a31d593a3623d8e8c9cfb183c73e4e898a4e3a22734c2f51cd13a062178e809cbb0b9c72e4e5788f6395a120c2e70481084e0d28212842f069410b4215834a08521f7c42f07dd0cd61808334851f0b94147429385ca0a4a14ac2e505290b0617182c0839f068c0e741cb8346072a0e8c1a303a108660d2821886eb0c0c1ba436f86060dba18dc2ff06350f3e21883ce879b10c41e643cb88620f2a146c2e505190a46172829084db069c136421b834a086a18cc2ff06310c5617f8314862f0bfc18b437386060dca1e3c431078d0f2621883c887ef10bc1fb43f3885e0fca1f8c42f07e10fd621783f4863b0bfc18e436d86060db24cec1a51d39117622e899c9cdb0b947364ed784ba3a2c0754ed5823a18f636b82438e0a18f20e4c1c9039e1264121464d8c9a0592363c6dd0d8d19fe382867e9da33b4429a4ed389e21412768c6a50df53b3e31b86fa9d9b127424a8594863b01a424f831c9d9702dc05a80269d93114400e81cc9a33109c30784369a1b34641c1837f1a19346668c838b1c450dc618183709d8f0624762c12502813b0e3058409132e3b060c58ebf8dbe0504324c69d0c913ace0cb8eb29d7b04b42d3835f07d110e621384388617010c1854ebb892a12ea75cc4ef09da117a75bc57f1d6b1b5c381c7050e05265e213818b081210da48bc917132e23bc14d88ec932f0a9c1508996922f0aa414f82a512190dc6293837091f3245c47c43b186060bf41d8437181be0dc2759c4270c1e10dc73f8e4c93f725144dd806f11a52676228801d039d245e48b82a30532267248bc9b1053a27ea47cc91711f20a5c4954eb1802a007403c4eaf88620f5a756c05d039d0db6217843106d93aae24e84990c0109760d0825c9cf3184c73c4ea986060dc2314c6d10c513a9e3da876f05462022752c04100fd3a8e17f849306313a860d1849503953a7e05582389d3b135404b8218848b0b9c12244f589ea13cc22f4e379c6e38941918e1c9c6f0c941908e369d37234c04e89809d33239c04e88649d2f11b418346a58da21a9231bc6d10c6d3a5617a813d1cd239dc35386398d2218e2749c44d089e16ea748c447089216ea176c60705b2065c1764e8f8c120baa746c4771ab53a2e33986329c6316a430886008ce71c2c3394d5d9aba11cc2378e309abb356c2358d5c9d13037c1ba428385ba0a0a73ec2d91cf909ae0138e5104d60a42743c4310216009c09781808cd31c6c3344e858daa190e38986428b5316ac2d4845e839b068c0e642f185c2185c1784e8385c20bc2740c5b106d60fca73fc6990db71b7436d4e7d832e0bba069c04501a6009a73dc2e30b6e39e627686009cef0e2c06480ea8b3b11a40d445998b3a179c2cc4e758c261762739c5c3071214da0a4c0a50292053c0c04e71863e37f2350c6a10ddf1bfc3774e6f82a20292310c6210df214da736c57302220a42735c017001e01ea734c47100760e2c1834e678706032c0754e658316059421b864b0e361b4a731c0eb0c6b19742c5c6f10c6916162c2858b0c01398631f86dd0e0d397e0b58169048a17dc1494e5d89e2091272dc2dd0202157c14285830cfa1c6c3804e598b5a0fca386c70d045608a4605470d97fa08b4618408381220292040c083001a020206ac5890b221802069c0d501a60602376c2e704851afe31086be8c3b187437646778c4219da35ec6ad0dfe1af2332c6650e1a19d2358c70d0cc908fe173823e8c47188c3584e5787463952331c70b0cc5395617e830a9ca71b64317c6f30c5d042e085810f004d39460868109004d393e055824f01811c3e343871b0e1d393616c82ec9c97329464c822f1b2d32961158229043a3292693cc831a8a089c6934e499ada34fc1168c8e9c8f35cc6a3822d192d318e0d1801d08a20742606c31f064a318a01ace47006a00ac0178c72806b391c606803517f5391e016803300722ff2722c19705d5) (ReplayFast.packedGroup 6 0x29b41a5834d0e193f1e5538bbf08e60b9454082e71d42074c01781a9177e00bc72b8aa708e62a0417282e7092a074400c800d1f6a197c3528fe506420c1c1bb83851f8e2ee27f2cfe115013f561728a8105ce3a840fe8a689caf0b9454082e7092a07440068e571e3f0d1c1a48e48977f2a0417282e7092a07440068ea103fa3ed457d8fd515ee395c5834aa795020b94173849503a200345df847b154e3c7c58b4aa7977e0d2413a8b6504522a9a5dfcbbf1fc72a0457b8fe19fba2d325dfca8105ca0b9c75081fd177e09d453a4bbf95023ed41908275177d3f7e01e803114953f7610e8fcb166d3f6e17182e51f4e09b428e8bd49fb329a45328fab84ee11e42ea8faa9faf0b941738ea103fa3ed457d8fd58642292a7e9c0c901962bbc7d38b029fa30f6c28685770a693f3e57580bb14f93f3603b832116a202ec54a4b8785ca0b9c75081fd14b23ed41908b869f970b8c17282e71f5f08547d782129f9301740e84fc782ae03e206bc2e305ca035c1364fc58de214d27e1ca750afa29627e0c3a50b353efe048821a8beb17d417185ff05ca0b9c7df844d09ae074400b82129f7f0b8c173822b044a08545984b75805e06725b8c50f0a1a2dd41c78b709f7b00bc0168aaa9f7711cc0d44fb9885a02cc0b24fb790b60a6c42f4635819218d27dac2e505ce3ece24f806903a13ec601c81190c693ebe226801703a12c6e0ac82d495c71a941834a8195c62c6c5718fa31f422a027d6c35302b53eae2c78fa98a3615627d3c2e305ca2c7606f852704d92c6e58d821d16393e967d289fc8093012472b4fa5854224b27d1c2e305ce3e6a7d0c2e305ce3c227cac0491f293e7e7c981a89f3b11ec72a4f9b8122084a31ac0e90c6a06727ccc03901d218d40d44f9788fe0e841854f9588fe3c7a7c9c535165b1bc432e4a81965a08bc5404f91809239527c7c47f06153e3628785349f1711ec1854f8985b616943724f879a560c7c6964f85834a068c1204f838c2a12e428245218a4a14827c0c5a50b953c5e0598f169eff179c2fb85049e7306540568f3908713df609a85b907e53a563038e949dcf3b9c1774f7b824a169415a4f798c0e0ff475640ff832a03fa7bbc19508713dd61068f0a8773040c2ae83b89baf375c1908dcc9ee707bc6a14f718c861b5475641eb9ee23dcc6a881eb1b813dce0fc81f31a6d3dc66238c5903da3082340c1910d013dbe3918eac9edb102c0a1468188720a1434086de9ed7394401382630521034e04881a501a53da60c5812707fe3b8e7718eac8b4f062c2d340dd85420372142c2a10202157c1424f2f9e5e08bc1168d429e5f32d41158c9299833304654822b19093306117822d1a6d27be66082291aa5259e6b88df504523382380c967140a27bc38081250b4a3cba738c3db1c933924738822f045632c2738cdeb0452336a708ce111ce2380a7b3c111079d23a61fe88e89ecb168c74f4f638322047a7b0c55d0b0103760808f5a81b7037406d81809ebf010c03f4d6f845a35ba7aec367078d3d6e3058efd83223bf27acc6191d053d5e62983211bb13c760388f1c9df725241fe8940825f107477d812f004d3d562d183fd0b953b960cb86931dc93d4e1118aea9ea308347764f4f8996085a7a6c1971dc93cbe34382b68b4f04942d383ff056e3cbc0a14f4b815a061c7a4ce4f1ca602fa7a3c0b703860912328c651017d3be60ca8ef901813b6601f80a4827f061c76c813e9e8b109c0818e7708713d0e038811e9e83134c10c4f3f8b46172a79ecf2f02813cee020807a9e730d6435bc6b70db104be09780f102b53cde20381911d293cd608883cc9d2b3ab474a85c89e670dd41d94e9f8c0e3a7a780c30306020fc235acf010d693cc674185e70bd23c92324c64902853cbe323868c9e5b090c3254f2b808a020a794c04501493c9e19583f49e4b06e4122817905253c8e03581ab0946081a790ce951d593c7e1d48e548e2f085c10984d50e2d1b2e36586d481ff02b405f40fd81fe03f412e86770c3d3c76080811e8ca318bc3284f1b8c123bba78cc56b0c013c5e27583588a431484300423789d608da78ac6990db610e2789c05f00f53c46269821a9e1f18247264f0d8c0e3ab2785c1250b4a0ada784c4cb04293c1e23f8e549e0b06e414981791cb93c0e10682b68dcf1b9c780c6c507753bfe0ca80711dfb10e431e811e9df7028c07a815a89e708fc12284f304313be672984389def19a4315463f85d618fc08f4ef581660d6a779c5b907ed3bc612780ab1ddf393477380be8e2f04d41fa46498c921c5a776c12d0b4e0ada775c49503993ba609983f49dcf18c434c4ee58c1e3932771ce8502853b8623c84ba9dbf04940a1463f8c7e1a62193c30f064d3b76737807c86bf049c2d1835f07d13b6e27886ec847313ac11c4ed98186191631786449d7b168c1f44e9f9d5a3a5e2e58e958df21b52747c6a50ca539e637286d29cef18943694e7383323a0a737c05900b60602732c1650dd1397e05680c09cb734e42388d469c9f181c722c40b1d59245e65a8df5044e365247cc1030e411c9627882408e471a3c36f4149808a0522135c2e504d51c862138e648393068c0e444378c1610da38fc46b1ce51c6e1508e5a8e2710a475e47118b5639e2385c2df1d3d1c1648b88f88dff0b6474746f385ea3a5a2cec03b1d29)) (q (ReplayFast.packedGroup 6 0x5ec13d81ab05ca0b9c2ac8fab088e2c3c52381e515ce2bac1008233130d0336577817b04f6033421e846d08e22c4c0678b16827f0f7c1b240cf85c60b842e982d504ea04e455580c900763b5a066caef02f609ec53e82e505c20ad455580cd019e27d4153827515de05ec13d8045162e143c29a81550dea03e433980c504b9033e57782b5155603340678b17027e0b5c581413f8a1e05ec13d82e505c2034412e86790ce61b0437a83650a6e14d41538b0701ee0e7c4b184051615033e1d28b06819b2aac0bd827b147e04fc06780cd01a22c0c0ce82d787262c1a0cec2d705ca0b9c17089c513ea2294055824f0326194209fcaab02f609ec1cc819d160600c428a825d0cf21b041b2864105c60b9407b86bd1216216c46e812d027d06760bd827b07320674581464185ca24421ccc17b04f60b9417382e107322c5c287825d0ce61bd429b8b070726271445289f50156093c0c98f1a87330b941cc8910856b2bbc53e817b04f6190401f8aeb11da0ad435e48ed8c8205ec57581dd0076013402f8afb091a06dc57186668d7b0b9417382e1121a23f4127885a8c8305ec57581dd03560b9452581ff023223b21aac1b3087e09720cec51504ba2b8c33c40d7833a035c32042b5823201ec52540d7833a2bdc5328a7d06aa035c555803b05c60b9413680c51f4e2c0c1bf850d14de14d473486a70c7203ac0748185056a2bca1aacfa716060dfc2868455148e2b9c5408b1316360d541a18b0b15fe022c26183df06ca1af41974b1b9fa62c6a540ca81163709bc5554a819f4e2c0c1bf850d17621bec29b85bd05c60b842e18a7596362c2a537cbb10df529960ce8a6508e22bda532c19d0c8309c458b419d833a11d42398a80833b29d4137819d02f619045328a6f16aa07545af4b55807a2ee2537cfa7179e0e04065803d02f60b8c1728bf50a3a09b45ca80110032075c0d4865f0c6e03a408c807b14dd29965328577007a3e9c0bd8bbf071639a435386a30cc21bc40d4853503aa14345aa4bbf807a3e9c5df89e9860e1a9c330803d13d206a25dfc381178e163c5ea4a659f4e29941bb8381070e0e2c5ea8bcb08f214742ea855894cb27a4139c03d04e527a6532817a8c832b5c55d8fa7159600f40bd81d70352197c352864115be0dfc183464185c60b9428e826d00220064320858f159d19060bd81ab05ca0b84382807b03fd0ad62948fa704b20b8c17282e105420a9c4f489f5024a0ecc1fc81430c821a1c15a8f7b0a1614da5dcc1a90cbe2ec63528e6894eb29d45484b8783aa2d3253acb4d1f46087459b4a6583aa075c5a44a4785c60b9c7df45fb83ae09ce59d81a8833b3e9c0bd81db0bf600f4523827301ae141c0ce865d0de22e1c1928a6514ea3f0c5cec37f0a692e1e251817b03562dc61008080968315f429a4a478bf62d0453c8b71064a291a5b8c03f063e3c4c5614b418bf600f40bd81db033a197c3528e6916812d462838534968300f40bd81db033a3e9c5a08fdb002200645a8832514c92d46251817b0356080403e4b418cbe1a941c0830696772b8c32f45fb82f6076c2fd819d007209bc55f45fb8cb218740bd848b03b612b42fd8a8184e22ec2313c233169917ee2be8b828beb021c1ef832e82f705ec182862715022cec2fa85fa96772a047e586270452088c598417b8c4e05ec5408fb51f963f8c5a0821d063e2cea5a0c17b15023ed418f8b508bf72a047e58627150a08942fd45f586a60cfc2fa85fa94db00fc03d4a5d8722166a0bdc17b15022d7c313821d1f962d02313ca6d0c4e2972536ca6d14fa2c4c5b8822715cd2dc67e58a80954f017479d4a6d8c4e0d1c57b462782f62a047da8b0f063e2bea0bdca811f6a0b941738ea1092a07f40e981d1001a0134553817b15f6292c5798aab1f7a04647e98a6d0c4e162c0748b711fae2bda5b8c3771f3929b603b83211f9e29761a48af682f705ec23a846f0bf72a047e585fb169a2d84598835304462a1a2fdca811f9608a410e8fdd150a0d4c5a2417b85ca2a041738ea103fa2a9c2fd81d302f606a22fdc0391f7a291a0bdc17b154e2a0417282e7092a074400c800d1d4207f432f86a50bf6291c01c8a5c94d311e41d08e5494bb29d423c8a6d14ba39541d08a6894db291c1838377070e0e045368fdb1fb117ee32f86a50c5205ec5538a8105ca0b9c24a81d1009a3a840e98fb51f7a17ec5b8830706422b0c08c83871f9a0d345dc4b7195022a9c0bd865f0bf60b941738fbd092a07440068fe10c6e11ec72a8b8706ee2f8c567839502322dc45e34b8786ee0e841c78adf17aa04645b8c0cb01d117ee17282e7092a07440068b9d08f22e1c5c18e5507422e3a0bdcaa705ca2a041738ea103a62efc7de81a9154e2efc32f86a502f62a047da8e6906422b0a0bdc65d0de23f9454082e505ce12540e8800d08f639541bb834508f614a41728a8105ce2a9c24a81d1001a05ec13b8fa7075e39520bdc47b05ca2a04173817b092a074400c800d1f6a0b8c2fd8e55071e0f3c1ed85770a6a141c1368b70977f2a9c54082e505ce12540e8800d1d42074c0fe8a47007206a432b865f0cba1aec31b86a50de239a452e847b1faa39541bb838f07362994536850d0196399c29b840506c92a9e1728a8105ce3a840e981fd154e2efc2398e571f8e29745298fdf0352197c3528307070a) (q (ReplayFast.packedGroup 6 0xf7c328400b80162a545ee80b18862153c1ed40af8a1a2a04733400b815e002c1a48baa815f002c5d580af17ba2acc5dd8aa3086205bc0bb842f07aa0e6c1c783a317d22f4456c815b027a02c45e2833d87be25bc187897881632aac19e8b43044e2fca057c0af178a002c19b8baa815f2a8c538802b00162eac0578bf7127e05bc0bb842f05f2021c0588be917ba2a341c783a317a22b640ad850d07be032c09e879906ca01b41f4c6bf0c3d02c600580b0815f0ddc54a400b97ee002c1bb8a8a8017002c01e8b1080172fdc23883070d461bc4005850d015e14d21dcceb50b0502be218857714f9002e0578bf708e20c1c35186f10d3e19cc353893f148610c4212842f17a20c0c7448b7b00162b6456b8bdc8017143c31c847105ea1b4406485370a6a061409388ed04be097420283e902021b34367867f0d1e193c142800b1e1502be5fb8471060e1a8c37886a70c721a7c33982f5127e290c218842f159e2f441818e8916f606842878ad317d22f7456b8ad90da2032429a818502760974057840b0a6d02be2188425085e28d45108107077202bc362864a95af0e4c4f54ad397ee1a8c37886a70c7211c456985bd15ae0e345ee4ad7886210bc1818e8916f627ac2118ad902721b42569cbf7086210bc1818e8916f6143c29b4acf97ee11c4183869f0d7614341b280cb15b22b3c5f485eb0bf216545ee839f1d5d2b3e2f585f9159e2f742ca8eae959f2fdc1ae83f9060a0eac23883070a1a1a8c3788acb88622b1e29a857707b52b0e028861a95170e2c1bf8a8b15b128be2e18a2e957f0dbc1b68abb8022112472a4ab7872a28fa559c43112e1188631086a295630e5c4f54977885e25dc51783ff14652aae2178a99812e135419a493f927e2f7454a8377073e0e6c1c6839d15b22eac5e88bf7019610f601d843d1cd12a5e00b80a4952b2f74546c43107a92a2e4f58bd081630d145d540af815e02c430d4935885e24d2542c431085e27a2541c431085e0c5418b844d002e0cd2540cecf0a6d250e0e0845e927f17ac2fc893f0b2a10c453e493f97d210bc5408a83114b2294542893f0816250a542c3ff080a251a541c4310aaa2a0a49ac935126e0ffc4704a81972e2a045f44a838a920f5c5ee4a8182fa17e421782d304e20b341488a81127e244c49389430536101c4a0854f12692a062178a81128e24a448a8401053624dc2a7894495030ff41fd892d123224ec14d854f1df529f61ed8bdc94f316541ed443d887a1a9a11bc0b3046d29d64f483b294df13942824a6580ba01fa523c0d906e927ae218842f13d528fe28d836c93d703641b749e986063a224e2ca97063a2a0a4b8c05f062d173630385cc91fb0ff44b848ed8a26169412f48e983460802471c427080e14bc21b8eb50b01229647188e911c91c2630a859a8d7b032428780e91d16097a33cc2af0431199602b81b48cab088c6224627857208622fdc5ad07dd175e1ee85d50c2a18022eac3dd0ace0f5221ec63901d106ce2b98f66809b197c352803d08ea0c1a00fc04d003e033423a803d06ee27a206bc2b50b01013606680d7009a05ea00fc0cd01ae05ec00f804d96d62a4455f8fa30072032459b804d0366189c044435588e6143c0d4825d05af19cc32b41b3970e05ea044c0890cae06a421e843b04ba19940d940898cc619cc1aa404d81ae2dac0bd827b1705007e06680d702f600f423a8089151629e406482d7150a2a3413d81d70352195c331867304ba10fc2838515036e2a640268057152a2a7417182e7077a0c6c754844d003e086a16bc2d7151a05ec13d867889873c3c1a0c6250d250b5e0648475007a0e0454c8a9d151a05ec13d81d70352195c331867304ba10fc0db804d00ae2a541de831681130b8c170808905ae2adc1c3838b16f21af45bf42d781121c2416b8341070e0e141bc8ad715be2b2c56784790a36163c2ac85d3044a2b6a1a0c0890e120b5c1a083810716130c5f78be717962f6423c851b0b1e22942ac44c3898609da1a0c17b15a6130c56f834103aa2aca1a0cacf06fe2b2c0bd83410906123456183bd0629130e0ac82e305c217ea16bc5d505ad0d0623a803d05ea05ec0cf850f0352195c37084c306822b1a16bc17b0916076c23a803d157609ec0d486570cc60b5c0d945d582f6076c23a803d070e0e2c0d486570cc617540ac817b09162e4c13d86550365175617182e105aa175c2ea88a58ba608945f545d785c20b8c16a8bef0bae08945fc47099f460b8c1708ab1070e0e2c59f8b470d7b05642fdc5d505a902260448fa316662cd40bd82e505ce0b8413d89c513ea0924598408984ee022455b817b0cf209ec55d408988ea00f40bd82e305c208942fd80c90cf209ec5cc85d3011119e617182e505ce27ac10689c48bf711d401e817b0bf62d9a328c0d10ca119561198b5a8ca314541b246419f721ba21cccfa3166d0b5e1198ab2856b1a6c384419d807e3c4a067c25f0cf61952066c0d715ee0334579408985aa04e402ac0eb0b161a8c183400b833e022402a800a819b29f406680cf16060e041bf8aab04ea2c5a067c0cf05c60b840ce8aab070e29d20cec377008a055415a40cf833a2c0c16982d704ea152406742d786ee09dc02282b581b203e20cec37f06f22c5c2ea8b0a819f0ddc555838107160e1c5818b1716162c1c2ea851b15de) (ReplayFast.packedGroup 6 0x303462e423f82e613cc11f4b7398ce31c418f8c6096df019c1e2831a96d717a42fb854d0b292d9e2af81011cc92d8e3058b5f832210e254bc00d152d2c466b88b111ac52d5615c8a4e96a7052c0524b519ae22c3c6184b4b9856355c1908d5e968f09bc73644b78bd217dc2a684b70b2913ce15d809509e52d0e15d82189667063c5994b419daa10e259fc19716652cd619183251c3d0d8e68c8e7f06c52cce3078f1506c52cae20d85d896530ee421c4b238db610ca590c55f0b052c6e7478e68962f017c7514b11863e356a587c3231ac52c2e064833c87d306841f440af870602ba581c1911e892bfe0c98eee84d711641354afb88ca2d0221dc03d0875238e30288e295e70ff47b24635807218d24b3cf2f12cd2bbe0c58f6c95c7181c79b4adf831a3c7256dc1931de11cce1258732945b0ffc5164ad9807206a209fc37d027d2b5e01b830686bf100c1af4437884e10da55fc1fd157d2a060868a808eef15cc3bb4ad583123c3a569c18b1c9d0d8e30783628e67091c399413182620b02567c013002a3ae2565c1eb03d207dc6174a2f88ce00f45174ac78ae63cd255fc4790b1e3aea247c48f09221802141c55f05052aee048808d0dd92ad675686b706b50fce09983f29563010c03d4aa380ea0a747b14aa182e205a40ad4a95892e0c62545c06303012a060df829294fb07d40fd8f7294f7122c0da4a7182f607640ea8a528eef3d9c088839107991dd63ba877708bd293e0488218948f17a42f885d8945b049c4e2c18b028516fe14d829912890d863058f60867b143c12e431d863a05bc0bb84a306c216fc55b89c5153e2f2406c80e1068a056c25180d917b604f4218842f066e0cf45e149c5869216fa09fc0cb027d16fe1b085bf063925e635d82fa92df0554795461f819603245b9436d886210bc28d837486c310c42518361138a194a1b0c8ed0c3e25bc5d78af908d2293c5d2836106da032c4bc8a930ba628b4518c0391cc606a2516c42f027204f45d4839d084525e630f88ed12de0d3c5d7496f8c3e23b457c822b169d24fe7c8865286c3187c476836115f123b61d08a8c8d1f07b45a544878c163da21b6c31d063e0ddc3478a3f090e0db45d2837d17520d2c5a7822b175d1a3e1b680e1086210bc30f8bb307062e941818e8904ed187e18f831c890f0db42438af907162c62243c48706ee28fc582448786da0ddc1c0868e86db187c1bb844906da11fc1a284868c3f0ddc185831d06ee0c8c5468a6a890f121c5f883831799121e1c4837d17ad0dbe1be8bc8863b0c74218861e863b29c418e8a3106de23b4286896f145a00bc0f9846908620ddc49f81a90cba1bc4563436f89460dbc13a865286df29ec4b78a2d03e6291c7d88978863b0c744768a3f072224fa18ec431085e0c0c744831d14fa2a041bb838b06de0db455d8486950325bc51681f316ea1974378893f0a1e11a45654a7d8946194c56b893e890f10c42434a7b86ee29c6546893e949f0e4451f4a47819603245238a310a4e0c724b7cab315fa17f42f584a316a614141a7822912dd291e218842f018a032c1ba8a308cf3055479444a78ce60684370825f097a19e2252c6ed03a10c76218831c887710ec21f84a5094e3e7a521cb2d0351290601c80e8946b1bbc26d431d96de0c745904a3188622ca418e8bb4945f07c40d44a2d8862298418e8a4e938b0e941ea497988622e2418e8b2292eb07cc5ba496f88622712421c091042d1b9e02e8f5e8ca7002c06c8a7b0ca60d2456045bf863e2e9a241c34f1541036606c83390b7e120c06c8aab044e2ba22dfc00b01b22b745418bbd063e2f842df8bae8ca7194c18f8ac489070364114800b09062a0c5a94483866e0c7c5a740d9890608a406c848306961b3e1178b628907036424186cf0dce2f841cf8a8c8dcf0d2c06c46cf845a2bb2357c4cb0431192e13d8b248c3f2b9418e8afc85df065c30782ef1cfe3462241c0d909060d14560831f0015120e06c800b158a2acc5248345064a2b0206cc00b0c96036456a8ac909062b0430f8ac50ca72acc1928a488c3f0c7c56045f58bea28b2241cae10016120c56845f594620ffc4ba448388ca164c566850d06f6120c56284890be9120e2188315090617d60048347097e2b722c9c431085e0e3c55f41058022395206cc64b0d9e03642fa861f0b7e2ac400585eb0bf2164c212842f14822f945e483df10861abc082461f8d9e192c06c85f51562002c30f865317ca11945e4850d06ee002c25280090d5f12fc1a38be08ca72f942f985eb085e2f241bd83df068e17645178be08c4725bc5f2461f8aee10c41d183d28beb2f0c2dfc3a315190366325861f01b114c60568ef880130f7c17c85f50d5e188c35f865300120d92243cb25063a2e821b0c1ed169d04161bd83df0a1a119417c85f50d5e188c37886bf0ca614c41b08365090a121c24485bf0b820414373461f8bd617e42ca86d087d30be430f80d107d1036606c8ba687c30f8c1f08e6481b317e432585eb0b261b3c0058be501b225be2be8b90927f10c4595831d176d23b62188b2f063a2f0206cc0d917c91e66218842f148d036601b8467085e0e1418386a30de203641d58a2d14620ff429c40d9870a119c218842f01b22d441ba46d188620f6a367cb0d04522d72366c3790d1f2a345d3464b84ea2ab41148ab48c3f)))) (q (q (ReplayFast.packedGroup 6 0x33c466875b0ebe231c45a88ab1d7202cc09281011d06256c390816719822342067c60b0322109c16f840b1d5a1b5c369867f0e061a1c7ba873d0e822284457855f18ce02cc37285810a2614b4067495f826a398a4adc3ff024e1c82471c40f1ef9224e205860b090e08b479f411f859e047a448c89704a6263a340cce5044233aa08fc4f1095617a42fb811f05423a0c0b481990d02256c3c287831c751a062f48e8302d2059c0c184ab0d02271c44889c90c1602741618987024a2702340c4ed0bfe17c42fe85e90bee0f2c14882931d5636bc6b08eb906021ce41fb809d0fae121c3ed411f89e22b3c08f8681059a257a340c2cd12b61a04745411f959e139c0c282c3023e226c4f289df138e273430285a5085a02b416e8b10823f0614213860b023e238c44f88911126102c2d282dd0abe39e475648e38c16061404e88e3024a261c34089c8930f102c7b88aee91c71a044e0411f8c160614471887b113e047c44848e384a626544c689871312102c05682dd11c52b3e16684ab0bd217dc1618e891d060f2c0b48d61159e3ae401180a519093a2e43582531295265e30589969d13133c10a4e81845608a463e4e63881e3a02730c06b041133061fc8e8093df33044f74cf58456087467a4997932e057c71b436b88260daa71bc0e51d851ade15086808cfb1db415087e687732dac2ae83b885070c3c21c86b71de9048e1b183f91c6d033e2af810105be18140c2867d0c4a1b9414282830246033a72bc42109ca291a729c1111ac1393e148828f021a0732595c5f10bd22caa08fc40b023e1b5c7564b2b89ca2caa340c19116d63ad430586809c77358475c4e3789ca176231ec1d103fd14fe29f85d88797068c0d3828e878f133c421411b8812039421a863d02350dae1b583f2821f0f2c1e3810f0631389e18182ff078d36be0d383030a4e117a0b6cf31037205b2340c68101ba3c8c5904d6184ca0a424cbc19101ca3b544cb4ca59ac20c846ac4acb959607d40f54c5d9b36092c4ec49939326094c123889c9327264c125888c938b271421a4ab5841a169a2d0c18b08122ad2175c5a105d52a8e0808aa28d6b02cc08386b48c9b1a2432646ff854e1bfa35ac30f0ac21ad2594c3db16520f722d0c21d045636ba0d7c6071df9033e2d081af019d2de61c783ce96530d9c0d94b11824a2d9a471c12502021c8245dc21d188912de6528b7889572ca42788b111b3613c45948b111aaa13c425584b516522c4427188bb049212dc599889c9177139c45b889510be02cc0c884b711822dac36b86d30d8a1acc62e835b11760c3418483dd1c922b1c1a488a31c6e03722f0c19111c614bc2f08ae29b3722fc6b1c2491135355642c824910bd2c4659484ab096a13c42738255049624044ec89d1031a02b425b89db16d61b4c359835b061a095412589d9120206344ed8b6b0dae1b1430580ad09c601c462e8bd101ba275404c8229138606cc5638b11071e0f7220cc4191dd12ca625584b509e211142f485f71d060824100816900ba0744148827116512dae30584389653138c5588480956b3afc21a44ab89e212ac4c5c98b156a09441238894956b262c43d82491101262e12982550496262a255c4f116d6366c55a824710b222741548075095613c45b5889d059e227c166886b113618140c28ad308163d6c59486d502be17843218e9f045a2bba55acd9b10ae220c278887b16d62234166886909ce138c1678d551116102c30280b3030a2b4c6b186d3156a0374343830f1c4d38e6130887e9ac71814059818515a6102c6b186d70da62ad408c87030d0e0c3c1918b211c4f3dd4443887d10fe387e1308e6c9b370b34278824b04a623ac4c6894b031a01c4056809d017a18bc36c84f1059a252c1678d5515a6264214ac1110529358e303840b17962ad404c822d04520c841918e8d12cd2dae2598b6a9aab2654125888e83f33c842e6411f8202090c381811f03f22c8269ac06b040534a67608eac992f34d410f8c96993706440c6888a938b3a144e24c859a52321410e8c9a9a5308a410f8d289a67087c64346b58d6a0d6a670c5f70bd21652640c1030c7d2cce1538b3298e3102c1b14c6f83720802635c1011df931760818c5c98cf04041414c6183163b7a62ec30f181b15741dd4bf9843a08a45f14bf782c60d6a279ce3709e52fd619283231aa92fce01e830697e3157c15085828613155c184463f8c1e18fa5f7c3dd06ce0f6a5f5c3b707b52fa608f8e610b012f9e088829297c72ffc64f832319452f7601e81a897b7006403d4bd999c2302c1918cd297ab31bc71683211c752f460ca8439179f394c05e4665891a19925e6c2c3042906260c486fe8c93049c3248f3e82bb31b471383211c7105160a2815d028d2f2e2058ad31d0a051a5e3c5a508163a7a5e2c41d06ad2efe1ee83db071a0f3a5dec2211a512eee1108d9a97730ae413b41f783ee07746924b838c1a18fa5bccb79170518fe0c7863e86130c242404b53811e2d4a5d8cbb11ab52c465d58967063e2c445d8c22d190d2eae6448ba9845a358a5ccc60b16512e5e20a85d8972b0c8c6444b93826a0b025c3c06903990bae6b682211a5d0ad615a82ea96ff3e1c6984b5196fe2d441108d31064634b25c1cd33043e32525bfcc3116f7088460d4b79845a08846404b7585d60ad42c144f398d6) (ReplayFast.packedGroup 6 0x1b1c34883ba93cb27946e4438b96ea372c6f9838b1a0132f61c38dc6972737045c98d369977372c6f083811a0132de0c3809d0c91321e2f885e50a0931a60708ec698cf12cc25785a898b308dc78b86910cdd0c7625884b50b5103b618e800a81cf11d41c080cb1f31000e076800301cd31467ac816b1cb9311606580c91bf130e665a82231b292bbe23a8aee938313644e047418c161d02618c56d1ac130661508c66981713ac77a44198b5a10625f3c57317cd2e1e24f8b8687c310a41f040fd820203f25fcccbf197a0c7c65d4bbb9b822eec6dd4bf7873e09da5e7c9ef1b8634dc1178ca8979735fc0eb8d4297770c7c6de4b9383b635ea5bfcd8503ae355a5bcc011003201fa02fc05f152925ae50a896b07fe284a596cb2d0a712dd65ba8d05070a33da5bac389070e37425a8cdef1baa0c7c6e54b03896e2c445814b2b854a251224cc49903952c4669382251c952c0e65b8d450446365a4e8c9d1044e08bc60d49f39b8236ec1928c4683f70c941908e3c83e715542a483dc83c72fe45bf821f0a4e2ff20ecc1d903c630bc60c81e51841078e0f181f103ae30e20f1c9f318b107660ec81fb03c607bc69241d983b234840f38d5083b307cc0ec8d8295df11b42338d70959f11a423784751c59286e24c81cc93e7076c61a49ed9cb611cc23a8dd093cf36441128dea93cb37b41c58cfe93bf31440f88c1c93bb143429b49db983a089461d49d9831627124ebc1b307b527564ea8c5118960c7c62449d59bae0c8c1928dc48a83154c2a08eb893a731346e483211ba527465ff822517f9243e14d890e8cab302c32a8c30939f33a408c8d4e939b08bc65649cb9a7232ac1118d8c9393089c65449c78a1a14ca293cc870642322206fc52701bd27062368d5c932f36ec6de8321188d26367ab8dce931336341128d3892c334ec1128d8e92bf0a844f9495d87ba2de41ed48bb92ba22ea345c68b0cda08da4aec2a710b922e610682368b7f16fc45c82a712291cf61ee891a8cfb19f439e494387b61d6a48dcde91ba60c7c6e4475b996234fc1118d908cfb1d6c153867c9217049c09289ec9213183c78a8e7c9203065c47fc60f087239fc7a648db879604445f38d61128523161ee836907b522ee4b4829911cd1c8e56987231e1522e62df8a028e7b1cf43be415f82be0aca45bc52f080e3a52458c07b040522be0938b029153015c0db48a18c0a391244ec42b0aba399244dc7570fb6093c40c47418c1a1d0244cc1970871225e5e78eac8773182c1dc489382a2066a06fc0df06e51c662af829b0e312246294857e90df21bc7db82a70542228a437c8c110ca0a64454486d832a2e620b1c60b00e23bfc0b18bd090d73a0c0b482928a7f17c42f4853e90bb237c14d88dc90b304944e2485592360a6c485475b8cfa0a6c3b447418c0a286a39ec81d05321fc238cc60d16e91a365408f6a8c8f123400445e19c6a390c1918c6884d72a0413545cd83162f2a2a8c551148d023e047808d030115ee448824b1109018e0318318877715741878bf7077512ae45d8c3086d7133c10b436396a208741158db11b520c8c6224147834a069c4098b930fe905162d28ae2819f13c40678123059e0514067824b09e2048c43382cd10aa218c06781450496219430284f10246051c161885c828f102c7ba836b0d1a08b43238c60828b13c4067890510b2048c1678909028a0b3446d4145813a102c56986d50c86318416188fe8247355412582551201033e09184f1028a033c0a3824b06c60b3443b4363824613c40a280cf028e092c1b188d686d73dd43878f8086c7092c4698ad30da61a1c7ba82c31165051e2788123028a033c44e84f113ce278c0a382cd12c1051e04e840b15a61b54161864318c2273a0a2c11f028e092c12488bf0956092c12487450e8e3ae446182df0322051443783631172101c2978e950b4a0b1c45643638be212ac3a287471d72181445b842d09ce10741b588bd0b460ff474a8ead0da61b5437286f9058e15ec79f8e89177505160c886050492092c2058ead0da61b5434386430df23dd444988ad117a257c45c80e50a5e051411685cc828f047c25585f1028e1ce444a8737113e3ae444d82a718e217841b1886b112e0ff41b58898828f09544ec811f09ce09544e889dd0c0a3ddc36986d50c863ce419584ab0f9a1f3c75c842d0be217dc0a3895d058e272c7c4855d0abe275472989c2828f063404e840b15de3da40a3812113ae03941fa840f13a5048e27884ab059e047c38c812304aa1f343e78eb918ba182c7bb86d50c86150416489cb09ca395c523895d07f2027463041238e3213c4167811f095617c42f48739112a1cdc75c82a71b361504091471989e20b3c08f824b049222fc255824904961d143a38eb90a820b2445687191cae21ba38cc1251c6e2cac45c411f823e227412a89da823f092c12488c0819f0b3c08f80cf04960b7c25585e909ce17dc46a87570eaa23143028eb9085a0b3416188751d0622c40b48f750b4a358434488a70abe1c62067c11f0496091c25580cf0bd20b342fb872d10d21cbc75c8e8302d2358435b886c819f047c278860b0322092c25585e90586033c1508e8302d21cf445588a108163dbc7ba473d8bee358414883cb1d7209643af87431ef6102c7b740cf89560b0c305824b05be17a42738997159e)) (q (ReplayFast.packedGroup 6 0x1f9c3b680f90202039468a8d0f0642046a1afc40b0316181c1af86cb1d5917561ea85d5079d28b616687868c8b19145164e9f85fe0c0c08081031d1f1fbc746c1b310713a2e20483fb0ea71cbc72b87529d0b0f4445b4e7785fa0c0c07b83ac83ef35ec0fb47bb8f760ffc3df4e658f0e06cc3cb4e27813a3d2a2fdc301060617ea6bdc02308ae0b0c10c8c619eb205ac76d479d8f3a101420588408f3b1e841fe879c83ef13c40fb48b78ace389a44bc2ff0606157c2ae87e703662042193cc250ace1f9c40881071cee10d20fbc81906020bf4193874703ee0d5c0118015014a225c1698820912f395c40a80991012065405682fd0606181c1fe85a3112e01cc3d98f83103a3a5445b81550a520ecc40641f7832a136427288210c0e318436a86f903ee1e3c72b8f55102932de07b83b283ef102c0fb4c6195a63de473243f79cae2052193c34b064d07de0ca86071d5a1b543218301060635fc65b81f7024220542cf83f68a5f105c20e8815101a14bc6bd43278e8e20640ca8c610842105c20e8821102a20347bc85a30dae090c3548e8b1d0a0c9c7464e8b98c21d1c74580731d1b3e0c3d94e8b8842208440c8747032a105c40a85a3083a2034742c8b7103931861fc8c60864f202417f83030c2a3b4c2518327102206cc3f38aa30ed939f61fc843498c31e3c3a38819032a008c00a83010606029404e8e7d1f0620743058ead0daa190c63087f719ba28b440a4e7d8e8e007400a87b300fa01cc1298c0099b30c0418185ad19b139e63fb85a319ba2052732c8151cae1e3a731c20d1ab5396e3078d589caf04cc7804e538e8e092c3e74e4b84aa092439c4d5b81fe3bdc11b4d5997221a64690c6db1eed341e2b4829102d20bc25efc445089e12bc1cc4bad8ad20a3c7668e4e960f2c1c4454b6b88360eca1f5c60107d61842577c47d15dd2d5e1308a908c23147c1b941f78816062c74f41e18c2216542cd854707a907560ea81f703c1131626284c70c012cf608082a11ec52c1e12a89ae95df13d422f84cb0dd92b3e46082511119118e5678aef1ab6118c6ac4ad795763b62049c4cb012508ce6c082331b31249623884671c3107b6287825e83c3075469081e11aa107560f681d48537220414d887c8187030c49240938d5e08540498244953b132c5274a4b832a2daa4a4c4e50c263b4a14ac573052924ee2598d549273073c75080610dd924be0208a649257010448ec05d00ff07f403f49038c6e000a471c1b904891926202864890c3238c4308a9c91c73e8c59e8b07043a2d5a430c86117be3e8459e8223160d23861c28ad690c3218459e8fa3153a08bc5834861844a2c1a3b8c4311e31193e3b882cf0c9d1dce22784490975193e327877192560954432464f928a193c16688e68c9f252409c8ad31d0a2524473840b1d323184161892086cf0d9c47145458a4209b229dc2dd0202193a0efc17b1496077c57540c390c214ec4798253059a238404e8937030e01cc061862f0db22b4c5d6453b923a24e429d8f83069e392a29dc8610ee61dc448e89391a0e240c12582cd11c2027425c893719c224bc7a5893b0a8a14ec75c4e4b90c21dcc3b8891d1272341c481824b059a238404e89371f0613941a5893b081632ca683c2f102de12e430b82e109e23b4c62884e309be06f46aa845f1b06165248ec861059a23840c3893716d61b543218861059a238416782c31276247420581251afd332612580ab017d2eb6167893a969b037c0d94b3781a233221aac0d106a92bde6fe8e0d0702341a548c56905210e6675c850483632bdc5d68b4d045a08841cc8a908113022432b80050cc606c257bcb4d1f422cdc10e8af697db163c7704b5d831e064c43146b589d61ad2586c58f07a5120e2418b0c948710c471646e783fa1b9a241cbed16ba08a424149dd88e6290c4ee4bed97da08ac5ae41f98c0e07e2722c0cb07060d9628683649c8718642824e3d8816062c74a471388021c4a71dc1691d0538de0c58ee29c6b09c47364e2d89260c524fbc51b072a1562493c58f07b9244e49382a70536244a493c927054227da6fcc3a107b9368e0b58f589b3f11e42ac4cdd826a3bca66cc41507dd16c62d885b508bd15ae2168429084e2882248c4910ad6117a668c0471ca91b0636086fa999f07c456c4cc98a2a0972197c4bf065d309617285690c0101a60348c24994f12cc257845e994b159c2ca4c97992e08a410e8ca6987b367c6d18323187930be6638ccf063e3362611ccdd19a20c8c18f8c09156233225facc2317ea3292612c49f0631308e6178c23063e30921b4c30306d23b2a6ebc2bd1e81366e6cd82409b8b113422384ba9b63049479e8f0a8a47005c05a81cf1cb9147e291851f0c0136a62b586010a460f3a6cdc0b50431365e751849300c601a472e4d95892a073a387c6050b4a3c2c38785c89b07146428b86009aff061c04e81429af7168c20085c49ae303bc0798eca9723064c12a8e4c847302cc11c4b8f97222e3c0c04d6189d606b43854d558aca158c22f4d278c2e39ca692c1931dce0302606c1031819347e0c68f4299d30a9c73e4b4584462d12672cc4d1bd20c946e44b9397262f2e5e581f103ca347a264c4c90669126e24d860099830c846e84cbf9f0a009c765805d048907560ea81e91b052dd618082fd06ad1b1e0c98e4c8777) (q (ReplayFast.packedGroup 6 0x214221fc5a50b461fea210c2d905be07dc3ed435f861e302a189c21716050bae20e841b0f4d0b5e3fc8cdd10690ab62d186090b9108ce17589e71a7d01fe03f834b0465091e1238ca104523642123c21d044632c2119c34d1c9103460bb860080ff01fc2bb83e704ea1164225802305fa0c0c1d6855905a6174c76c8b7480ff034403f82fd0606353c6fe8e0d1c2a11d428a837f0a6a1bf4330808903a61712068c27500fe0c0c706851501a2353c17e8dfd08ea0bfc70183e700460bcc57b82ad116e153c4168747048e2f743db8657062607f433184a71b0236fc1198664848f36fc12882470e290ab617e807f05fe384403f83031c1a14540688d4f05fa37f423a82ff1c060f9c01182f30d96074c0fe8bdd1b0236fc32b848d043a129c6cc407f80fe0ab416b81e903ba348a16bcd3f03ae35f2156c07f03a60f9c00e8ec903ee094469f81f11bd21ae4073c4ff1c91022623a8bdc80ff01fc21083e705fe0c0c69f8ddf1ba611d418f8bdd1bd2195c3398b3704f209ec6be81fd08b901fe01184570606039c03f81f7055a085c3418673166e359c10e8daa80ff039c21083e7003a0054124808905ae0d7c03f843e86bf1084073824901120b5c1f3801d002a0bfc6af831f00fe35aa044c2ff060602246b387131abd022623a803d01122f7216bc3031a46361c23a8b3705ae2f72073c27904f60d7c0fb825501ce1cd21afc02308ae318c10b8d23043a35da073c27b08420d7c1f38303053212240fe8d891a46361c073827519d9122617f85a1087f008c22b830308ea08745ee86570cb219cc30e843f1c7e36b40688515091110fe011845705fe0c0c18f84ad1c66369421f80d109130864157825e88430f9c01182f305fa0bfc1818e1d1c46355c06885150842158413c827b1b0a11740fe8dc91c4a087424484691b4212b425386ea8ac30bf42108d570606388c17f8e1d07ce2cdc33a86b10c3a0f946c285c503fa389424484690959108617e84211aad0d7e17e835f0ac21e3c22e8ec904f207dc12887b30cf637223d9c3031bbd19ee238850f0cf51e3e2b0850f05fa0c0c5bf84710f1e09ec0eb8d670cf72cdc33d86fd17391e3e69181e91af915861af850f0a52096418187c10b3209dc3c7856108e21ecc6918d8717ba0dfc7c947b392560f9a2b0c3e705fa15823c7c259035609ec3d6876d8ad20a3a1afc35f07ce0bf417f830303a61db470e8e231c4a07f46c2827b0e271c4c59b476d83a60d7c28783e708e21db41bf85350dea1bf43398661166e09ec5ee8d2303fa35aa3b6c1d307ce0bfc1818e331ace38fc01e81fd0352361c32b827b0cc60f921afc50f05fa0bfc181835f1c660c7c71147538b42355a1afc529094616641af82ff0ea60dfc18f8afb1abe1bf43308a2e8ea70f9c01182fd1aae37241148cc702aa3b623a3c2fd05fe384238ac1f70fa91c4e33a86b107c90d7e1af83b110651b2e22584510975171675883e68b43357c18f8d6a8ac324ac6c2452f80f60f9a210c1e91b911056303898687ef1ee418787b487cf0bf417f8b4b09e60f9c27f815d845605721f3c2fd05fe274a1f2c48d11510d7e17e83031a1a38a468e83811c810d6e3f981b3107909f61fc840b07fa1d4a0eac185086a1b6431782e903ee07543f1827d0ebd075616181d4864f136458841d5830a10d436c862f05d207dc0ea87cb0e8609f604e8cc883ab181c0c284350daa1be4369868710b23e041138f0a823707545c9402583ee1f3c3a380ab004a208416f82ff0606184c08d827d07f2108420a878f102a20640c3812708520d7c4048e7d0da61b6436d86b30c4a18bc1ad835901f60c3c4088431079e156c2f785f7064e207430586e907ca027417e8303017a0c84662435f869a09f61af880d004a208427287470bf62dd440a8099103206541fd880904fa1e3c09389c486bf009441084e50e8e106c2fd8b75102a026440c8195101209f43c7812707fe271213ec0990e8e009441081f70f9e394c1658d5b041a1fda012c35f004a2064303827c86bf14bc2b08025903200943c783f907fa0fda13ec747032a3ab436b82430dbe1b4c35988190e8e06540fb87cf0156181c21380250f1e0d7c16f801d08a2005417f83030236105c372881510120d641418811036607443f3876d00f62b7c29d807104fa0f9c61b456189b2206430381f70f9e2dd404c87470156065475686d90c5e394c05f452f903200943c7852f1cae20541fe860706be3a5c219452f823620643038427004a1e3c1af81f70f9e0b7c17f830307f2105c20e8815101a168429785c5103a14a430a86cb0dae1b4c12186c90dca158440881b30fce1db455187b3097232922b0c55b0c2a07dc2b087130fce1fdc130859509722eb2365c3f91032181c75681950e8d16861fc88190c0e2c8c38a4025804a20621afc3010606169473c40258236009440e8605112e07dc3e782df06020c0c213818b08163ab436986db0dd23e2473c411b83ee1f3c2758808804b0d7c40c8607004a046c40a8e85102207dc3e782df12b6040c3b6435f83ee1f3c05587468237009474288111032102c30381f70f9e0b7c180830319ba1fdc0928809016623e43b64025903220340128303060233743fb81250eda03e607285a0804b203440c840b031604e42de802505fa005417f8303102a108c1af88110366) (ReplayFast.packedGroup 6 0xd5c04c87591052177409481f70fbe02ac16f877d031a0754422842905fe0c0c0fc81b300e21fc405e81010c5618bc31286b30db20d641f18434823b02fc3be8759031a10e436c862f017e04a40fb87df0efa1d640c6804f1992027404c87a309ca0472094c0bf105202fc3ac80ad109a0b6417480bf0efa013c0ea884505fe0c0c3078b3f0cfa06cc0da883b115e1e8a05fc283009e08d405f812916c61b5c38182ff060606cc30582fd050a040415082b501c2157c2c0852916d50a16038873a8253013c14182ff060608d40d980bf01ba1cec30582fd06021fa420d84e506ae02b404c8bd0817f013c14182ff060608d40d9872b025202fc251886d059e19f205fc28305d61b64317872b032a1cac027861305fa0c043b7841b09ca02b41ab8099050a02fa175cb6314961caa15ac19116810a0e141804f10721dec17f830303661fbc150810103aa21043ab818d056a18ec56f42b58eae014421484210c4a04b416487fe850b033c2824283876e08d60278555009e0bf4181841b07b60eaa0fcc01d002a0f6c29741ed859e00920eac4110bf506d620f82fd0606155465b4141814a048664281208257362c69b82251b8504a622c844b08ae114417f83030aba157c3ba81b30ed104866c58d37044632a208ec2fd06022f12081c6071ab1035e0cb86071e2a0bb2036c4eb0505013e027884d00da1e8407b88510c0a0bf4181841d1cee0ecc29480d681c7186473940d7909a035c3bd8e9f05fe0c0c3ab83db031a01c40d98be905421fba06bc2ff060615742af8e8e80ff10ac214883480db013c428804f0ef621343ab8e9f00a201b441384eb0fb607dc1538071170501b630281851d3e108417f8301060601b4420840f1e020fbc09081710bde167c1e7889d107101b630281851d3e108417f83030852168c093816516ce1ba43f7855d1d1901460568826809f014406b804f00fe01b407181f7004a102c303818b1d5a1b4c34381030fae0b0c7ba87fa8207102c303818b1d5a1b5432182fd0606103c1d98f0101c204840a040e38816181c0c58ead0daa190c17e8301060631c4153884519ba103c4008c69076501b6205860703163ab436f869b0daa1be42d1812700da009456a8987045a172a036c1270816181c0c58ead0daa190c1618d7f0816181c0c58ead0daa1be42d185cb024e261c3698687044e3c2c3a1405181ae013c205860703163ab436a864300fe01b43bc80510e5501b617e830106063374207876b07660494070814080a3102c303818b1d5a1b5432181271afd013e03f82fd0606013c0718760809f01fc17e8303009e038c3d1404f809e090c36b8b62809f035c03f82fd05fe0c0c02781b300a2038c3cb81031ec601ac1ed83e680a30bfc18181b3054e07dc01282cd0e5e1e140118457002a0b0c10d80a50496250a027c04f054228b433e404f8322181c17e830300a20ecc1fc8ead0dae1c0c0278b3d083a1e1a028c0e101ee04740808786809f0644303842705e60bf4181867f009e01b409481010abe30645f88285023a16040d080c908ca079c245805101c200b473383b30c660fe433186730dc23ab453d81b50da613a47c4412985fa0c0c3c380e381ee10741d9406d8a2214ac2c0404f8cfe064417e82ff0606013c08e81010f0e03dc68583211a25013e0c88607084e0ddc17982fd0606038401683b307f23ab436986df009e031c07586330ce604a4071812d025606d4394806d0c3506d62af8c1903da1602094c2f306020c0c66e84130f161c9c3c3812915860a12027c6c907f200b41bb830106063af40718cdd08261e2c0fc87871f12160c60c853b050a08d424280c9009e079c0da80eb0c6e199a071c2fd05fe0c0c3f58bf106460c9470d40d783aa0bac180830301ae049c092884919ba201206bc77f0322214c30581d507f23ab436b87030cfe090c03f837705fa0bfc18182b501c2038c1d883db076e06cc3f982a118322cf45f884a901ae143c19183250a6e386c4bc86f4856b064430583f91a5107563bf81d510a6064403f82fd05fe0c0c1d583b301c22d8c36b8243023a0a844eb87f283ab0bfc181810302020d6a03fc52900fe1dfc42981d516c61b5c381856101ad075603f88530c161dfc0c885290f4e0ad41fc8ead0dae1c0c06b82a703aa009215ac60b0322109c17f8303056a07dc3f182df06c21c1c06b82a10fe606cc41e810316c61b4c253895b01561d7a253c2df10923c04090875f015618921b0c6db16c5035e30582ff0606035a15ac60b03220bfc18182a7056a035e2c083610abe0d6a03fc51500fe035a21fc2ff06061ee40d987ac83f30bfc181855d0abe399206bc52903f2181c21382ff06020c0c205879d0ec21e8c66e8f0107de06443c5812102e217bc2cf82db079e1e4c3cb81030aba0ab43c281f70dfe0a9c06b42ad89d619020fcc1f9004a0c0418184a70b3e16942d183ef05861fea0fcc3010606065c68c8e950daa1b7c2cf85a30df21a6c1f782ad0ef101fe29483f9073a01fc21f819703f23acc138822b1a9110fe1fc8025081e129c161843e8a2b14a420e8e570b420ff44228779166614522d0c5a11a3214522d0ce570c0e1b5436f86f90d3616840c88515055b1bfc15688448b43395c3bc85a30b9115861538515859a0092253ce3d1d2a06443b044898972081222ec60f0c12))))) (q (q (q (ReplayFast.packedGroup 6 0x59413f85e28327006c124824b0e8906160c9840b0309064e3cd83fd0f3d0616202883e8283167c2d185a5028d04d634986690d320b7c05581930e160a040b24131834e068c3b6401b8036068c0d2872480f3069c0d2813080df01bc41f879f080620c2037c06f0f360fec3ca406f87fe1024417401d89b22c0a00dc7d900de007400d88ff0f9901be03c806f034a139425b407980361f3403c82550e6d01e63ec87e100361f34304801d1c9a1a6436d8f770e6d01be0098021014a0b4c00d87cd0e6e095404c87e10c122e4434c86310fb203fc3e8401d80361f340c7876480371d9400e87dd059e0b343f08783030a04d400e87dd059e1f8430282c30f921694166878300de1f143b282a100361a2437c8f0b0b8e08941108d36803b01e43d481a3003901e603787c50eca0a7401081a500260b340a0406f834e068c147828d0bce38ea00dc01b059a1e0a00dc01b059e1f8200dc139034e006c01081a300260a0c3b2876d0f8a00743d48737014a01e414e809d00de300a141c5290eca0a0c20587d8850706143ee82c30f92069c13b80e11d8a190c09ac6d511421f62012c135004909f63058b2084af12540fe8e9c8473134c42141f78b0e163430041ed9e7639ac02d80590291078627c85011b0506be23a84671a8504a62b284a080a300542d985b7194d013e201840d081228e2012c1a7034a16e41604023822215cc5df8ac6803b12e4100401583c2095c141804f002a0094011825503ed00560f0812900a2007422880151af606ba011c05100461d5c39d860718d61caa0d7c1d11161013e12b81e1009e007400a81af03da15243f182830ebe092c03d823883db06bc0f0804f00a207b43f187f30c2a329441586b5107907b60f681af1c9607de01182ff05fa07845dd41af84ae07840278129004615dc18181f704fa383c0d789251c320ab44e341af809e008c0f0830104fa382c1818e0f035e16342a488491da60f7c1a58e16855b074c01186fd0cc22f746a8427d84fa0c7c12b427d84ae0784027812903a6008c2bb82ff0606381c700846704fa1524704850d0a661bdc30e84ad05fe008c1818e0106fe10ec6a6427d85fe008c181804f1c020c046ff81e11092185476983df069638120fbc1f700460bfc66c82ad04fa36f2156c1f704ae0784011831f1b8209f612a875e84af095c0fb802305fa36ec12a8b3f0ead095e0948051003a11440e8820103c3013c25c8128835f04a402784b900461d1a094c051025206bc0f082ad003a11440e7873b04a2008c0fb8739035a3ac461a42398046311a0f0c015003a01f40d7802305fa0bfc1298996835f04a402887ad0e6a008c3b181011a3e063412186d70f7e008c0d7863f086a1f0c01283f905a217ec3dd8780825304a412b8762825301d411c405180a20784094425780e61caa0f0c2ff060606cc758802305fe0ab412b87630e6a0fdc0f0425780460bfc12b874f0e5609f43a542ad9d62008c17e82ff132d0a161908a5a84fb01d414240518252014402785691e0a392c10d87570046013c17783f904fa3a2c3af85470e99014602785691e0a392c01181931212013c2b48f051c9612e417f8303036601420f0c07118ad0146011804f0ef601440f0807108ba3492142c30f18ad0a0e01182ff06420c947034129809e009430b81f702523b2471d81d4846b13fc4ea402380461dec141823512010a0e011872b03ee00941418ec9002a007403e80230ece1d8c039804f0c2e08d40118e83186605a40d681d50ed10a0e0278235003a0bf400a82ff097201ec4ea4235804608d40fb872b04961d9a11ac02304aa1caa10dc6150972165203fc09d041a3262011c07f0046115c094823504363b2414182a3053a00940278023002a1854741816903320754052873b0f8e2c0c12684ff17950a0e01184570436007400a807b0f5e1cd43d58071041a092c61d423980e21cd211ac129003a005403d81f705d20a641518ea7087e1cd4187807105fe095462541f993a21952094c01d002a01ec09441b5864a369a094c04f0972082203fc1b5053207e403f873b031e1fbc3078f770db218bc1428255018101fe02781f9036a0b64181830119ba2d5c16480fb00fe11741638823104e256c3c9407f846a06d415181f90e6a013c130876d03720b2417f83030366063c1808cdd055e117403f87d7108201b4094407f809e0b24130876d03722d5c07d83030602337417f81b300fe063c11c87db10a20b1c3d08249050508e602782c908ba2d5c07d82d912b6226402782610eda06e436f869b058e3d341248784846b013c0da82a3046a0984164876d03721f0c08187be846b08d40da804f04c21db40d582c908ba0ab47bb86d30cd208e408187e28473093c11c42ad809e0b2422e82610eda06ac17487db113608e43348693172108d60fc81b5054608d40278b5701f60b24181830119ba0bfc0d9807f031e1f4c411882b049e0a0c163879285070b6409384c2846b0a0c02741f9836a0a8c14c804f03f208d405687e905071ed40dc82610ed908d611a81b505321cea11ac1b5054607e402782610eda06e439a41f983f202ac05687d283f31ce4059874a83ab15a414941b585860092027c04f003a00541ee852e82530c0418182d6823b14b42958b1a817f0b7c156404f817e213417e80bf009e106c180811d09ca) (ReplayFast.packedGroup 6 0x1741488ea514e90b665768b1f03ae0b621a1cb09009e0ea40278377009a2e9a1a0c4ff17c22d641158b08820f05fc0be816f02ee041a197ca770b8629ca195c34902b50c9e1a3834917c208bc54f418787f2013c0c3850706ee2f945d3824d16110b66027837713da2bb41398b4e800f0cbc0038364835b143428781ad16090b2e25f84c116022aac57442b186922aa2147c431085e2df44f48bd2846f013c0708039035219743788237071e2a7a11bc04f06ee0fe421883af1fa22a6a0d6ca8515e1064e0ed8272820721e443983fd10e902be233803b060d013e08180af009e10c42a483d2820f2e3c535811915a101360268088815f10bc08380af0bd605bc741896b035a05fc0be816f02ee08dc0c982a7171d08de08380af085e17d20d6c1030a92013a0c9c107015e24d2083c1030862041c1be8193035a2c3423f8f9115a106b6081819308fe041c1be893e83271b34083c103147e041c5d2838704ea2b32096c3250015041e0818a3f08fe041c7c88acc820f040c51f88ed06dd040e2f585f307f2013c08185d8809f02bc027810712ed013e217804f025a0fec2008982825b10bc027897f080e25ea081c12d046e064c4f581ad0712040a0d6cae1070e06b211bc37b06f206b61a38bb283272f5c1c28347174904b6057810709ca25da083c0af085e041c47e8972820f10bc20584051455040e11b8ad0815f06b40578a3f151a040c1b78ad082070b34169842f025a041c5158a130206064a096c2cd05a628cc4668e5b142d041e057817d0bf209c414882c7059a10c421283fd119628545048a1f1452280449b818d05b2182412a86c7025a02b40838340849b11c47688bf2815f2a34057423795c20dec1c28acd0b262b02057c3f902ee05bc0d6815b02722f945688389086210bc13b8b0913d211cc01c8bc9015e399c28685c30c66162c5f086bb0d460d0c1a9813f060e2e8a0d6c155151a2a7c584822916b1064e464840711a1062e5e183df1791061e1da87990755061623284691631051e5428b6c8287049c2cb414189be138c17e41278a9a14f417e40ab82a2020a03fc0cb07020bea03cc471070a170c31086f280df02747a440258b5a2e5a009c01b028201fc03c8013004a01bc3c6824b120101be0ca801b0316092c04e8cc90c5e1b6434b8ad31e9a207c3fa85af028d009600d80ab0ffa1e7c40b809d004a061c22d8cc9107e180c304860d0c5a049c427884b0c8616bc0a184e507f201bc2a385d88027050403f80790036004c3fe879f013a00941628187199220fc427862d024e0614010c6431afd004e01080790026029400d814100fe06940ca81930f12092c01282c50f361e941938af28327065400d818b013a332431786d915a6064c16788028327009416288468317065400d809d0c8a33220a0c07f00f21cb43aa873f004a1d441ff82c303263acc3a2407f80f200840d28013014a01fc14784b709fe23a203fc02100f2004c052801b031606b403f81410f3e08343458f748283006c106801b046e0504337418b80f2006c39687490eaa062c092820d046e19bc33586db0d123c0c2ed8438835b01e400d81ad104a1e7c1068187013a08dc77b8cc8835b006c055802100f2004c05281ad049a1e44403860f08b5093600d820d1ab608dc04e86691dca1e320d6c01b059e01fc22e87a480ff006c0d2807f0f2101e616680788283181c690407988be01e43aa89010e8901e600d807902822404427882505961ff41068c59046e0cac33584190d123d4441f41418036201c40f82cb0fea083462c8237065619ac20c86891ea2204a03cc01b034e068c03c8141032a181c48088070fca0a54036880e82cb13fc58141418036069c0d18817104a1fb430482950d8e20dc09ac6990d220d7a03cc01b05be050440b88250c1210b42758adb0d8e1a6434986950c621a4433486f90d3a3c5c11b824d00d61ef40b287fd00f200942cf883f044e1b9479f83e3026905960d18f890abe122442541419202065400d880702821fd401288131ef22bcc36986d90cd218bc11b822701fd050600d84eb0282181c0ca842701560b7c0d381a3034a122c40d84850f6206b41268d751af20ac40b2448b803613ac0a08607084e0b7c2af871d0ce222e2242c607032a069c25c84851d5a101c40580f70a9e09da242c1a30db218bc69a8e5e88bf0b340c9445d813a398a033c0671515116e04e825515fd001675d8e5c8003000400280e888b3338428244578b460ff437286d31e19114626982fc8897125c24d4015802a2bba21fc01517bd10ee00a893a886b00542d84421802a12421ccc0150731107e00a8cbe863b005418e4415802a319a208c0151aa9102600a8d708807005465343f7802a15021f3c01511b50ede00a868c876300547b5412f802a04ba069c01501a50d8600a84f486b7005475c4359802a38c2181c0151d0d0c0600a85a885ff0054728410b802a042a013c015004d0bf600a845e82eb05d472342f3845208ac6664175845208ac67140d182ea0342177c18b178d0bb60c58414849b09346b0426b88b609aa175c60f1131077e53881de85af13c447142d188e2238215ac469199d0ab60cb8b5c851f1ccc00d42838122375a140c0150462006c76540fd834203f213fc2e9117509ae2b6826a84930a8456f422188da136a0b2c66f0cda)) (q (ReplayFast.packedGroup 6 0x2141d4805301da002c1bb808715ea2e142348192810f014c04280ed00ae013c1d2800b03ca0d0a042c057010e10c41ed80530016188c0c383271611015e0428057150a09da042c04f016202fc029800b01da07943298085009e0ddc2188107018a2e9c04580af04f61a7c33183e512e22eda062c0530bf205f407681ab05262adc02985eb0bf2166c3298085017e0fe40b78177085e0d2419b815b153e062c09e897d0542259205fc0530016013c1bb83f9017e2e1423380c5076a03b40c98af4818b10c41ed8053009e17ac2fc854f0b2902fe029804f0bd610c42fc80bf02fe05f40b78177171d021602980850ca60364027842f0aaa03dc452408580a60364076800b010a076c234804f06ee2b647cc865f018a18dc1b6836481b3014c005808508d2013c1bb83f901b203ac0f8811501c218d41d98273028d0456029865300a6002c04280eb03e203642fc85eb0b2a11a40278377085e09cc5d9857d01ee239c4a083ff128903ae06c805300160214234804f06ee2e145cf803d17e61a9c330868f1f75036604280d906922a3c1a3822f1735036602980d90ca6013c005808508d20ddc0f882b50c6a3e6432f865d019618dc3788003027a0ac411b857d06a614e42e1828e81b3013c04283a3064d02fe1d08a78810b02fc04280530016013c1bb8a4d15ea2be40758b19069206b453f80d9027a2bec48186fa81d73e5c58440bf80a6002c0428a4d15660c7c57e408b809e0fe41d68a8516ed021602980850ca6021c21883db00a60214005865301160614043804f06ee10bc3118941128a2c245f283fd165a25d2045c0530016013c07683a503ce0d0a043c053009e17ac2fc8fc10b290216029804f0bd617e40708085010e022c52e8594811703840428087150a05bc0be802d00a6002c027837702fe10c40bb83db16ee2e3c06480e9064a18dc5d386fb156e2f942878afa810f014c0278057025a2e941d08bc8810b01ac07080530016013c1ae805701da079c04283df010e153c029800b08620f6c5418323176d021e029804f025a2e8c1d0818a810b014c07681ab085e081c47a405780a6013c1fc85eb086217e42ca83db075d014e029834700ae0d0402780530746022c04280bf14e502160428341009e014c1d1808b01d6021c08b8115066e2b2208bc05300ae298c555833f14a2089c522411582320cdc5c540eb8116015c1a0804f00a60e8c1d0832f017e170c5cf811915c102fe56e81191735022e1a0804f00a60e842f585f307f217640b783a302ee10bc19588a4810b0d0402780530746015c1c783a114860fe42f985eb08622ed45668b8d14ce046404580850bb224cc187893c81170d04027805307460e3c5668b8d00ae299c08c83a117ae05bc1fc8177085e16f42e188a51f5a2f4a043c341009e014c1d085eb0be60fe426c85d90746290c218842f07be288c51b830f17822b14286813f0d821c7a042c34700a5015e1a0804f00a60e8421885f907b6086c04040538682014c042843107b615dc02783a500ae2ecc1c98ba50a1a0ddc57c84730a6a1bd4339826f170a05f42fc829116da095c3258b36810b0d040278053074a015c5d98393174a14345c28377085e297c07b8af9005e11cc0f78085035216f432e88a50de209bc29a8b6d05420d52042c02f03de277202bc053010a010448e805700a6021c0d68471068210c41ed857703ae013c1bb8ae50a6a12340cf81ad08e20bdc37a86fb0dc21a9416582d1162a0d3c53f40878682013c1d28b18810b015c0eb83211499015e027837708ea09cc02b81d303de07a452a8341009e014c1d2804114ca0b6202bc0530682013c1d28b9f07262e34286837708620f6c2bb824d15e9014e0eb804f07f20d7c1d98a8500a60214043803b00ae2e7c5b4850f0b3a01e4547834f1735015e043803b02fa17e4542829104ae013c1bb805717022cbc13d808b060e11d458c408b819210c4217869f0cc619cc1f2825d03a6141c5bc837480af05f42fc8a850522095c1a0804f06ee10c421784711cd21a8c3788057011603141ba844f0a0e112429a85770976074c1398af08117013c1bb8e690d461bc4353863908e200ec2fe817f08621094217843d01d6045408b813d02760f6c2bb85350a72091428585090b82170c176864913c202fc51040579cd21a7c33980c900ad021e0be85f9150a0a4412b804f06ee2af45708ab9155e11c413d808717e62ab2043c50f086210bc34f86a30cc619cc37883e5067a14d40e980c50aee1dcc1ba408580a6013c1fc835f0766075c1b7808506422922042c285150a0214064832114ad02160438085009e0ddc319869f01d239a408c8a76810f013c1bb8a571702046421e40858ce6013c1bb808500af143c02b8b0a810b0c8453b405788e239a421e86a305423f12029c17d0bf2013c1fc835f07662a1414881d705ee0ddc2178b8515822ecc5b681a10192143c1c0805714be014c08c86bd01d20abc31986370c361bec042871f175e13245d1808701162a4c54e8b3880af03245c281d704ae2c94246805704f60cf433a86b1036e07745a74381958200e457c436f86de00ec0188a4886df2b040168a5e86cb2904138861e86bf0d042c786d083af290c57e8a431742013c1bb847504e60d045218b89009e0fe40be84310bf210bc0e981d703de2c9c5308abf04ae) (q (ReplayFast.packedGroup 6 0x104118801b0c3201a47ac8169047a03f419e423d828230c40e740fd9596005c17380bf093a3a4c07e8bef0b2a09d45fa8381045209a461181c788ea0ac205bc04101020d3c26580410462006c1738347038e397405a80b7047a375c2718501010e0e5c1ba84110e0a0d020e3c34706962b2c1a784cb0462006c271850100d22fd419e822904d211d4139837707ba0fb417b8275038e0e041c38c2284d3330c66583231809056e6998d2a81d7322410f8d2c808301040758c608083010407587251db601840ad8a6d096d056e02080eb06b21c92020c4e50081016e5f1821d066a2e545fe40418462006c0758edb00820b54204816b02e60d3c0ad404181d61c9476d806102f205ac0b982310036010476985e50582082425b803f00b5010610480eb0e4a06f476d806102e608c400d807b00820fec134814087f70b0413b847d098e0c2e2d982fc81d7252410484f101d6390c1858e6b0d5d0c2e16180ea85a3003416841078ee215bc17e40eb820e0824075820109e23e0c1ae837712ce08240e981bb00f6010c23182f3063e0aee1398069175503ae27882e714da2b5c15d815101d5041e0838209040206ec1854343877e0eca185c231003606f411d80150685041e1048e6b0d5e0b1c2788ad71bae0b9c271810706160cf41fac06904010fb61ee8ca507a90fae7d28a1c87cb0f74279430f93f20c3c50c43e38322217a1e4c13f07650f164ce835685b70b6c63643b598f62fec1928c7681b7036c75443af88360d5a1d6c48712250aee15d814b05a90eae604821f18810ea6679821f18f50e9e63b821f19e1056e1a5815a872f061c18c43818702344460b83211a2d0e061c08325063e30521c0cc13064634221bac5710ada0bf21b7c8771166234c39188d686db33d4340436589a2021a1afc6dd01d629b21aec3dd1c910bce1798bb086b301a41b142f997ea08ac17c435587ba0f6c1df834d0765044e118801b05ce083c15d82fd010a1dc408943439cd601ec357804117710d061a0822917f10d066a58d51063e353219ecc2f04521d4a0dac06917ea08740da40938126090219acd31043e324a123c247191e087c697433385760254357432f8a4a16ea195c3c3010d0c9e73683da8627029400b8318861f0a8449443018bda17fc28242f997aa2cd462f831f18c906d661e82f9036a30fa17cc31f0642310a17bc615024e0bc6208859485b7046468d42d990de0a9c150824b13850b5e0d5817b01da0a2c0be82fc85a3006420f414f8bde17942ca40d381223ca404880d9029e019406942cb882202c2159c3c5062d0ac61c38272852739ac7a7428f9cd63b62135c12719c1099e384859908fa10420f6c3010bb1001e04084b9000d079621a81e4800f0d2400340e19eb239ac36e405b85c6099c0478026800f1b9c02181ed000e03843738081068e004c2588b171f1611ec02183370a0613ec735807b00b609ac1898b0308aa084c0458575177229a41ca83c884d7016c540828d04d617bc17e84d704c2084a0fbc1f71a8d0a166488d6f1a8109ee21a83ee84bb284414c89fe849b25846ec42259a82364c1128df0843711cc56c4007868e001c7c5824d0746086c114822b0692336a12bc22b19a5079e58181e71339067e1148cde800f001c1a4821b068e0cdc645822d1ac9001e1a48f8b049a0e5c1d3808103fa0ddc58b825704ba324463f8c8d1912067c2468007068e325212ec24d04ae3e2c1cb83a70746086c04081fd06ee2c5c1a38d6f1abe09741168d6884bb14346b68d23097e11ac32342579f160ea410d834702e9093610d8349068e08de7408c73045a33aa087c567021d086e7c58347069207c41d18e4883ef32e41178df683e3339c63a822f1a0507b672e805900f507a669d8d8f044632b20f3cf7d15310796268833481a30fb406841e1886a0fd2028c2e300a2021a003c46b097e0be41ef850d0dc6110c35686bf000d07761708619022903f619983f081f32d8c73f8ce8813f2cf41918bf08137235443380130136235c04f82f1033221e416188b5024a153c07c88cc813f12e410d8ce10aca158c0a08f828137219c04d86b71155026e1668879058622d409282db1eb205ac305886703221d740ee82d7086e38dc44f86d3013e026c106868705660adc28980fd0e4202cc46341dd82da227c092860b07f20ffc46884390da61a1c3598f5902ce231c7818f170b3e3c9a0edc06500c2021203fc50d00fd075e7368fb2802b150c00a41b79bea373c192831f18a6017c6ec41ad996a32ac192831f1802017c65641a185c2341c08b80ed08a1064e4e78c2a8317156428b851909f6019e28180868017002c03341878016112a0c2c00b03d9060600581e082ff002c0fb417d801613120bbc00b07d505be005861081ab002c06a4149801615120a3c00b1b51023e005808e827f002c28f413b8016360a096c00b1db9045e0058c24822b002c24741078016175a076c00b0a41034e00580d281b7002c06d40eb801639ba06cc00b029103160058710817f002c75540b180160d62057c00b0b09022e0058e7a810f002c30040858016060202bca7d1596277a029c00b00ce0c62027c2b904c21292005c00b009e014c02b8aa5045629fa02bc053009e08a41168b1480a7013c0058aed0d9e2a22005c00b069a120a027c00b0696120a005c057009e) (ReplayFast.packedGroup 6 0x5ac76d80ab002205b430c84b50506021c00984b101c631440698167069a0cec0f0806707b61084107814907ba15ac1a4822d077e156c0148099041606ac0c184a30135029e610822b18b5026e294837702da074c167809b022601c405380a9017a280c51e8a0b1302289416e8101024a3c2c056864c817b02f42ef8605141a260c5028a27024a040412480ad1e5902f62bf871b0e0102a606384390c0e283c4c285a71475029e36b86d90d5218bc19480bd009a02a40538c2d1852309c1f48c1e8227193c45280c7128e2394387891e818f182c75b8f76813714a404d836f0c0a15fc38386db0872218c38d88a680cf033c55d80c6809f048c089800105ce003c25c80cf00260f6c1ee8147009e1c3402480f700ce179414a41478ae63c92027c1130002003c25c80cf0962128c25b870d13de07fc11b820b10de06ac0dd823b02320954327830f121a182c7bb855f0dae1b4c33f87030d0e15fc294827704b2013c143815f10a9048e0898e48823f04ec1e441138692044c0ac800f097200040ff81b9023e0f741ed81bb019e2aec33c80130946048c76d82b1036a193c437825505a60c3c48687411eee157c36b80a30e060da4134412387b6224c0678abb05ce004c11d80a30605044e00784b9096212d400081ff0372047c1ed81bb019e2aec33c809902263b6c15881b502e6193c437885d04ae09541d6830e82272aec052801111260a0c11d850302260b540f98190823f0d240078d9702b9031e052804700ef003c185815c8003000403b84b7018e39ac10e40c78002003c03b84b713de12e47248e6b030e0f6c70f821280cf003c11e83c300cd01de03b8001096e056c00784b9019e0f6c063812305c21864043857305863ebc0ff40c78002003c25c807707b61c3400789ef03fe046411b804904de075c11e40779c9200060008003869209ca000c11f059a003c25884b9062e0f6c000867904de005c736863c8003003c08f84b9062e0f6c00980cf0c320d3419d82c509620c2c17084b503a63a0c0b3816903c2051c17e83dd06ee0f6c1748099019e0b0c7cd8041056206d41b684d7114a00b42f783cf0722231413b826d04f20aac34286370c52000c00080e900ee031c12589d912090c5e00784b106160a12162c61905c212d4258831d0bb20b1409d8f9b0627135c17e430b862600347514295896a12c42f7831d01160b52134c891076506461a68e7505a9047e0078503097212d42588123032201040388123023e033c009800f09460a54134860b16c62ccc36b86d3112a1c0c3438bf111460b942b9808b010e22b421a820d1dda22f20c8c00f0a06033c1418fa301223e6c04386790572156c091811f001e128c14a81911732061c19381928603375c06a8e4885f313ec00742e388e211d44e08d7285b708f438642c19f460b0216cc28301a9064e0c9822b05b6384a160c283078e0352158c041036a04641b64285869205760ae8b4a84af0f745f78367081e396416a4247841e1082045c2e3010e022c185423d85e60c8411e82f30642095c293405b89fe003e02d808100b6003c123830101d509ce04c8e6b01d619e400f4247869e003a075c03f16a639ac1af400f801e03ac724400f80b6003c07584b7048e3e0c007805b1cd60f6c10b8213089a0ae41008e6d1f91091e735836a81d7016c007829307ea03aa114c61314dd067e142822b033d03ae25b834701d50876161821282b7134c17c40eb8582056c18f80eb043a08a464f422d87b60d0c1ee41e38c2614120dac1b51b3a08746a941b584562ef20c3c12305b2047a02dc05b0602004c00781870c2a10fc2828209131606d425b8363152a003400b8b530626066413941b5801e016c1e3836b045a005c54a4187801e016c0678e430412262a02dc4e50562003c0c3847d1316016c30c82e10026137c20884f9069e0d1c1a581e3010e076417c815b05820c941d5800f04ea153c0da83870af5061e00782b11316016c30c81218026138c26f82f080b7003c158898b0c32048417081811d06059c161847d0ab2004c26f834f06720d2c0a08215048e016c1c8818707e216ea090c00f0562262c4c984df069e2f3464b82c10afa04820adc15b043a08a464e42f9857a0852158c4e305610b4609f8ea885830cd410e822919450ac6101834f068e078e27c8501035605ec009800f09be01a40f18f4f042a005c15e80bf010e0dd40e8429598ba09546b1421f8c2a11620dac1b5076a087c607427380160c6c05c830284d30f6c119423d84522ea20dac3a7064a0ea2020c4ab04562dea007c0410102003c392823d00d206d41a9805b80b608a410f833501d60c8c60d423d801e0d6200dc2e704821bb4030801a846301840e74163802e0b42007c163001e08c40b1800f0c2e3b4a118c0cf1c85058e020808109e208c47a3800f02c608b40348319062e09142268295016a189a118c041001e3b4c30a8163046108b64b3822d0e19058e00784f1008202040b18f4706920be418c831700d211345aa829482c701040078ed30c2a1c1404c8acb160e2cfc47789b102c62202116c22d06462f641158c88845b08a41168967161e1c32118c70513dd03f60938594816f215c14c887c80fb0a644cf401b817e073a007c041016e0b0c357800f002e01f41a3834b016e0b3c16186af016a397400b8a9d0666)))) (q (q (ReplayFast.packedGroup 6 0x93c154829d04b627c44b482ef140d04ae04e827f12c6237c150896c80c72dbc7518063002e2a5c1288679025503fe167828505860b3c1438299041e027412580ff05de268a107c9570542253207fc0ff0c5618bc35986d9041e302c569899484970b3c161824a853301044464297841a36c212dc9e313f6282c74d820d17fd093e127829f1d322484473890712822ad44a2424f9232237442d89151216027417641e5931e26e44428d5b1369041e3508220812f135404b81e5020d092e4ca89a9111e26dc73189bc841f2544605894a826f01c409b418383060a8c107418390be0a94432413791de093c4754019803204da03ec183049601f212cc4d30b7507be14d888c82873c7c0008ce504b600046df8013028611542578001189a372401881ef1a7e022432f86a50282000469f8dc910c208dc6f58e490122096433c89e50de5096e0008ce501ce00046e48dbf03de34fc04486570ce6371427f80011a7e08dc04882190cf20abc16182b919fe1c146dc82790192096a14aca9706310a3642b888d054e2202143c99b054226ea142c00111ee215c46c88fb1c4e23c2139c495127109b65f38e5d1b461c1209bc017026e076a135ce4f1d4109a66298c1d045e300212cc4cf09a602ba12bc00118a509565dc8a4e83df31340f78d3e82a71014467414d8192032c6fd408582a6053404242538b9e0452128c151029602120faccf706f233f201bc4cd06c900ce019803b006e31d20d9c1f503650936172856902f9092e1518297123101f603e8182849315a411541dd8586084c5814163858e066a061c16303ba27d414e80c2848f3e3429a850d1b6d09161b08244806732ac0198cf683ef3a4c05f40518c2a01420bac17503ed089600082248483000448b423f8ae60f9a0a0c013028108f627084dd00260bf205fc1ab017d08de00089e684570f2c1d8422387223ea210ecce719de088c63a420f855223020face6d038a36ba0f9cd391b9e08bc65541f1800207c20dcc0130371048e09181f2801f003c0d1828c8247048c15182a9143107ce4d789bb054e23da0f5c5bf061d058e0b188f2828712bc30a843b028507761518297122106ee30a85948307060c496407d80fa23ea0dcc35b0625041e0838086836b185421f41a189e212620cfc3db0ae625720ccc4ed09de09aa0c8c5510321064e0d581cb017f05ec05f41918a7e0d6a0c3c47d0ab1060e4d9829d13f9057e0af8dee82db23dc4d782991335058e4d582991331015e02b81ea82bf313c1918dd482bb00044e5402380460f6a0acc445089e156204dc0010135051e7518315001a0f4472a412f89a60852095c01f02562d14589412b844e08bc573412589a6021a091cb2b1251044e2c48615034a3e8c02880d509a6293a080c615087e3dfc282859501d713b4093400b80160acc04240d380022a1c5b0822f15d5031e615822f180d026e04d8dce817b0004126898d01360c844ed40ad8a460852055cc1d1a760c8469c40a99a8634ec18f8d3880ef3e8403b40a78eee008c523409b8002262204ac001025501de0008b311ea62a1a03ac0010eb5016e0008d8b1392370a027c03b19cd010615482a110f9003e1ba82908003016c0004005812a2d0a000c075000a185c02782e700820004009800f09e212cc25784b70342148c18040058082013c03a800f06ba0ddc00080810e1a27bc7ac800503ea05ac230847b1cba0bcc19082ba800b3d640b5800480eb013c17380410002004c007807709e201d42578081096e1c3472480d513de375c26981190a46100c11b8265152201245b782da80eb003c03a8041000201dc040870d13de046411b8049009e13c43828f4705b6124c5a3831a80eb0104724404f8082013c25b8001001e262c170815b1c9213ec06a404f8082013c25b40678976108424981dd1d262fbc1e7404f801e00044c58dc5179901060208067001e000402786171d0605ac30b8013096612bc2788edb1cba0684055800d1b29013e02082e700ce003c000807709e2020455d867903260b6415840418002019c007808113160b8425784b30c3202640098e830332013c2c482c1008206d40fa809b05f201c408c80b1111621a42e6888e80cf033c053807500ce368c3764067801e00040338075014e02a424a80cf157619e414182e10c32021c1a48bed06a902a60678da30489029e007800100ce02046e288430082264c0da83db03ea026c1588071054209bc736887c813723ac125885680eb003c00080670102033c4c58abb0cf201dc1588dc5149e0ae4193800100ee003c2518705014e01c403a8acf110221f40c7871880ef01dc12a825311dd01de42f825110ad019e0008081001e013c6cb8284809f003c000898b0c323a0c0cc8081069201dc249815c80530b9c122824101aa02d46eb40018002003c01484b903fa013c72e80b502d608fc06781630026019c04d812f07b9026e000800f0052001c25c84b1096a07f4628804f1cba018c0bc8725047e004c1ed83dd04ae2a641ab83af177e091c16a4067800200a4724804f85ce03aa014c00f000200a402782371c920124033404f801e013c000802913de1c347ac816b1db6059c07184b50962004c08c8e490136067c16182cf133a0784452409b801e12e4000802906ba0e6c033cd9705b500a600784b9019e0004173804f1eb2) (q (ReplayFast.packedGroup 6 0x31e208ec0d5028503660008d04812300040ae81ff063e07a2046cdcb009a3502022c179052208c2013c045019a0234137833b002e0244013818507460f6c736800b1db6072408e81d0808b03dc7944027819a06141d283a3073e0e4c02285910b12009a047c40b02a5009e066834f002612e425784fb0966002c04581ed04f6049406c816b02f202340308027011d036606686ed0242005c03280d8808b0e941d1804501ee020c1a78481002633840a784d703c903361a68099069206c413a817f019a00045b2816d16b505fe0e9808103bd0546000825280ab0e1c01dc03b00a90516536813580ba2dc2096c265036d003e2698b6f016210d4062800e823b12c410441119d76002a029c15100a503fe040800a81fb105464340fb807e04b207ac14503f607ca06ec1d30102015a059c1cd0015029e0008dbe813f02040a1404180822234036c013020101062bb80411c86019c13f40419116215c5b186d30d661b5c38182431936020406e88850c1615dc03688871efe1cc427384f1110621ec60582df01663c5c1868041013e0c4443e81110eee029c0bf80231652067c4478381111203fc1fe81d5065a15e408e8e2a80830c343058887079a2b1c7ae80fb10fa010407a888881bb02040a183770aee0f72020c60b08661b5c381887d00820374191827c80db03f4446888b0c1604d44478613059e3b4c440887b032e01b4441413581fa16f409a8e430a0a063c42b40fd8c2a14144418ed310f606d407e86b510f903f6276861501f904d6278887b05be139c447842b111a18142ae81890dd207bc2d2886910fe0b0c09a4189831222320f7c88d0aba181421586e90b4a0b1c43f4135911a1574440860909e221ec16f888309de139c2158f7f031204d437481ef0b4a38e472741899106139c1dd4135826a06220c7c881031e1854445888d00ce0bac1dc8c810dae1b141918c0c84bb000448d42539a8237c41178cb28497134c10b42458002275206dc3c101b5031607680c5010d090675189d2844f2d34736421d80d22752107c2e31ab9083600089d2840f3df44ce82190b6a0fba0cac2ad032906361568207031a22fa103c2ad032a24a2102c8bd117e0ff446141af835e34e42348dcc83ff30e46a1410986e23aa40848290832b06541f141fb870a0de46f240b9811a02e20fcc265028107de4878922835713c450d417b817e07420a4c1ab02f6140427c81490382069a0f9cde106fe37ca0f2c41103750766000821c826300040f940fd826203f2078c0f104b901be000806e81a7004c122407780ee034a0dac453036907562148456823b0bd408e41478926051a07ec56901f9027e305809e834f069c16b4015802600520c5c479031503d62af83e081e30a9c4af402781ea03c401341b7889e15b472741ad85020d8437641839bc234041c18df282ff0e4c4eb417780222f6a0b8cddb198231520b6c3850099059e4df89bb0816255a0a2cdc71ba20dec6e5413799760df465e40f9937a26cc4df80f911f504ce14086ec825323ec47a83fd11ed04860fb81cc822704cc1f840ff96e607ec71083231c5d039622084da8187005c357406f832a01ba05bc25317d902760ad8b02812728d432d408f811e3ca203ec3850b86041a033c1830519018e18e8e7480b70efc0bb400b8002016c03180670eda18542b485950a3a07540bc859b02d205c45f382e5002601f4126847d06b60bf4005812880fb18542b485950a3a166c00983990a960f52033c06700b6018c4f980130202185427184df069e0bc403b807c80cf016c30a806300260664080820705c20b0c0498067024101f6031805b0026066429485490a9e0764102816d016e01f40618407032a3a542cf817f0285019e0a182c3059e349c00981990a52153c0bf81d90b3e0a140728067013a25644a78955028a254a072c2c3059e0a1412580ff19362b8c4c88955134e0394206829681ff263c4d2820d03c9031615f825880cf223c4458ae31109018e02d806303aa0b942578be70c2a03fc2b4859707aa0424435876d0966004c130826508060d6c0628117086a09bc16a841d00cd03fe25c858f0285018e02d84b900c60b840ef811302da02dc00082e114a6240407f411383be0b9c1708b4914b204dc13f406380b612e400984fb09fe050c2c480d500a2018c014812f160502de05b888080c7016c03184b3002613ec25784b909fe050c2c480b100a2163c08982d5069a1c940aa898b04ee0e2c58e80950766030a07fc07111dd018e02d84b90c2a3a0c161814302d6162472e84fb010e04bc27f805b0972018c0a1406787a2047c799405b80b6019c103814307b62f9c382826d035a18647418167059a0b3c00089d5061a0ef41a780010e0a0b0c78484d906720d2c07f83f1041d06b602d8067040e050c1ed8be70e0a0b0c166826d1c8600042778e8913aa06dc14a81ad048207e411383251b19019e0ff806684b7181c1f54107820e1bca033c05b028637141ed8be704da1c1416786191d060b0c0b4821500ce11dc031c0631605019e1ed8dc50026019a031c0bd0926018a02dc25b09fe016a13fc881167e222a02dc25b09f6140c14380011b7e2d241ed827f00b50a1e0ff8286824b3e8c0928a4e850f37140008095108609fe6cb899684b700044f9405b8002016c0ad832b132d093e0008996841f) (ReplayFast.packedGroup 6 0x1b4c36c86870c5e0adc0b080c0805f0c8467c402b95422dbc06c401f8056007c018402b803e0d3c10f401f869a0d2400f800709f600ec017802b1cba05cc0b580fb001500ae1a78013096612bc0038081019a17bc21a802b0462050c02280c913d20f5401383b2805f001c27d84af069200bc54b86b9016500be00380130146028404f80d5047203fc139802f05fe069201dc58f013d00e60038080806b070c124403180260d3c0da861501d61412017c061017100ae30a801309e23b4c37680510249007e0348349033a002a00ec0ad0431002611e85d8800f0024000801d000e13fc25a81d31c9237ac69f8cff19a2011c19f835106ee37746f384bf003e37b41ca8deb1a7e11bc67f8237010604e4138814d1461007e237821b0b86024a00ec00709fe39240038cff03a634fc6e481c7069a379a004c00709fe04dc7244007800200bc00f802b0012001c25a84b909fe12c40e980130a0613ec13a814b007212f40188035183a3514673846d070e0c1c08386a70b7a18e41118d3d0196007469b403583a613fc25c802b003e00bc13a84b1002613ec281814b097a04ec0008089009a196c1bb804f0dde367c2de8220806312f40008d411be2022432d86ef01e208842de8222805f00ac00484ff03a600040178151044a25bc1c5808c805f000400f802b001212e40e98031009a0e2c01780f48063000427f801f000e30746a28d47006201f42208078805f0e4c1ee401f89fe002400f80011b9d007e000801e805b047c1ee401f83a613fc004802b1b9634e40038c49005e00b401a846f096a12e4258809b035225bc67b8d3908de372c00986570cb619cc35d86ef0076136c2de822304e2014c6e38db3188a1944202801e807733dc22084bd05fa293c28e851b055e36cc622825e806b34e42378dd10b86026c4b78cf70436197432d86f10dde039438f402d801213fc098402b801213fc015834d026100ae047839f09fe00ac1a681f0805700ac047839d06ee002427f81d3007a083c59d821b069a05d2015c4ff0012023c1ce838d073e0ddc25c8001007234e46a28ce71a8e34f4379869f0d762fac03f401f946200ec69c400980120d141a484ff02a100261a48008803b0464074400980b600241c4802b005a13fc00983f9003e12d425881d30a0613ec00e8097014a12e45f580090196016c286801f005600b41c482fb0d8618e403880e8803b0e3c082803480130fe425a84b1002601641a4808f06ee13fc00983f900b614a40318049060a12d4258833704f6000467e8d0318ea33ec286801d0b8611ac25f83df001233e41888a2280b7023c1d084ff069205d2015c349000e13fc0c9401f803e0e84047401f89fe001c00f82570056001c00f85c300023152015c4ff00260fe403184b9003e0c1425188d711aa182c19486ab0db22d7c433401f803e0d24000808f074213fc01585c302e900ae27f801307f2023c1d0806300b612d4258833704f600ac46a810312020b34102408f89720f7202dc3f9096a12c40098058803f0fe425a84b10026007c02cc38f1caa004428184fb006b016c0d6816f03c20efc068401f8092001c25c801f1bf213fc0e983490242325463e8ce3006a016466a402b811e23441ff88d4803f012427f81d3005602ec070800107f2007c6818df700b23512070c04909fe0e840008d03027a0df40c582d310e102ee0008de2814b34f405d8c8c812f016404b80bb045e378a04bc001195d016610d865f0c6e195c35d89dd1c8a1014733400789f6140c00381fd096a12e427f84b103a6067c5f383dd06ee03840008059179e2c0c0988097009a0d5c641841d025501667358013007e0294536810b00b20692070ce6b18a203840ee419f89720f6a0c9c00104d104de09b8f2b0465000e493839109fe000c1ce8f971cd62c0c103818e831712e40c5417b8402082402e817a82ab0554581413782aa3922027cd03070e37c201cc039009e34e201cc03d007233da061c19f039d006e0c9849d039e030c00d408b81fa045a029c13703ea32ea00ec01d0926022c029829481171364098401d892613ec281801308f60d247518e2d1b2e005c1e1808701163c4400e414b88f204ec17e40538296014a087c493021e38b20c1c4790a0602bc08a84ba81b3107420b822707a9007e0c1801f19fa0dec06c412b825621ba0d8c1bd01a5007e0c1837d07123792007c01f001d014e00f805281f7007c07d40db803e036a062c01f0189016e00f805a816f007c05b4097803e025a0d6c01f05a1006600f8018810b007c04241a5803e094201bc01f006d047e00f811e8347007c165419f803e076a0c0c01f030105f600f817c82df007c0b740d5803e035209fc01f027d04ee00f813a822b007c08a40ed803e03b2058c01f016102be00f80ae810f007c043418b803e062a08ec7731b3d03c665d808c81bf293c1e240d39b36034a066c01f0239031e0638c6c81930f4411340558192015204cc38d01bd01de07881f71261007e0008aeb003e0d1c1a48b61045e2a1a00fc0cd003e026403b40cd819a01da0cbc49504d506560d1835b09e206dc0d0418f95320d5a0c6c4ff04cd051e23d81468313092c38b4185832a063204bc1a5012d016e02d82d0816f174405b417f802606b20b6c1b317cd054e17e83310371048609080d906fa335a090c37b0712))) (q (ReplayFast.packedGroup 6 0x8041a5834f00b60d1c01184df005a06f41498090805b140427c84ff0026138c0a0818105e200b2021c001068e08d4011c0690046020458b83f4804315f4010403188f60122014c0290061009602680a8803b088c0f34003800e000c2c780b70239000e001858f08f20e84088401b8ad23a82007c00f00850026003806d006a03fc03680350026001c27d806705a613fc309849500360074040834d052a002414180bc803b01a430984ff00da125400d8025006a01ac01f80070592059406f801d0836089c1e9406d81ce0d24169806d00022a5c120406d85a60a3a035c4ff09f6004c309800701fa022c01e8029010202bc2ec8ea1068a002a033c44f08aa11240d18772808f11ec023406580b2050a031c0c9158d01760bc805c80c3004c0a9405d82d2036a02dc0811e7601740038b70804326ec02d806102ce26fc4ab888d00de2b4c0b080210da9018600082cf120226c202dc2cd1362000416980d7137d0166003820880ab04d455840538586058a027c07300e204a2025c4790061011e24980308087029c24a8065000e073c1448043008d012624a8030808f006c13b40438086011c24a892f00922dbc1274049808624bc0a14047925e01240a14043800207f424a8dbf16de01244cb403f889a111c018403580920d1c1a4847b002613ec28180350bde00fc0da84150b1e10d40318276807f001c3b98dc508f63aec27d8503006a00fc0ad82bd01a500fe1a48347160500d606a81150063001c25d40198032073a014c0290057001c04f40298c2a3b4c26f80130319006e0038bec802b0054007802b05a6006c01482c718de080410481bf1e7601ec5368e6b02ee09dc021821305162c0c03a814909f214040438e9117de0fb420983b28057038c00d82d303d600ac018806b001e082400a4031800221bc29880768057183c12d402980360054071800f005200ac43780010062141430181eb00ee3984298403188fa006c00a800f00260b4c26f850103020d1c1a5833905fa080416380bf00d23a4c01a825c8057006c71a802b1ce200540078201038206040a0402b801e00541048013007e02841db834f1efd00a601480130a86155c1ad4029805613b400a801b019e17c42fb800f04ea011c014803107e638d4084404789e200542f885e9001e05ea018c00f002a006c06784f109da09d416982c7005208540c3820900be089c1eb82328057055c27784ed09e2005400d80cf0be217a4007801300560bf4014817a805713b4278847d058e08541a68b02805309e422485430a3a146c11f83d71b7237a467f8ddf166e19dc32e82b51a7d006e00780130036113c22a844905ed006e00d834f0052004c00784f905a618540158565069611341a38087088a0bc40c680150272153c163827107aa08041048e930362075c7358189000207640ae81ff035e2d4418f80551b6900ae0a0801a8053003c00a8201154e082200dc00f00d900560078013002a040400a8615001e004c0148199005609340be84c7003500ae00a800f002606640148615005606ec0a7856900370b1c00d402b801e00541a380290102004c093849f048900a60408023868e002a00ac047002a2f9c04083db0285005607180470102003c1698015170e03740a1898b0102048c01180f9165224040af83fd1359005602381c3038a13c400a86ed02f202d46188141008e003c5818f7f014608aa00ac00f01ba038c169800109e2019c10582c7002a14143018185024610e407c8901134223bc2d2807100610056023823b0102050c0e281f91cda0f6407b801504ed003e003802b008e0204014800b001e13c427684f714360b1c10a810d00c2013a007c02b000e011c04080290016125402581cd002e0434030800f04c2084c027847709fa069a007c007010200a40058495009607340158047021a003c14885ef00a5012e003802b010200a400580470096003c2f7828b00a7001c0c182768097001c0158047010200a400581c3001e014c37680b50456028c0254053800e0204014800b0476014c281808680a7001c04081430056011c00780290016125400982d30bca134c0a582c7133a09dc14480c5010a00d65f781128057001c040802900161254009809f0b1200d42598007010200a4005801300560d6c13281948057001c04f858909661854040802900161254009811700a200ac0e68197025e043403081a7009f0694581402b8026001c0408029001612542598615022e10d404f8589001e0b4c01580ed018a098c0bf801f009500ae003809f0b12004c0288615022e003c04080290016125454880450dda134c527802a806b072c0d082730a4603340288f40801f001c00780f707ba027a007c007010200a40058495001e072c0d082730a460162007c0f3000e0204014800b092a03bc07b86150966004c2b4809f009e13c401a8133010e0844007816d07a9013e00380810052002c2b484950c2a12cc00981cd032e04b400b826106b6084c0d381548053001c0408143009e014c27d834909fe0354014809c80a7013c257861508f6004c16984fb069213fc02d8569022e10d4029834515422a44031c0c51605016e27d804f095e001c0e582730a46020402ccdd70199014e0248f950b2d013e0038081008e050c23d80071d762f9c1ed4047859a1c1201ec41501a900ee00382028063) (q (ReplayFast.packedGroup 5 0x204005800300c9002e006800b073a0042005c00d068a002a006c01500460c24003800d06ae004c0048059003a027a00ac00d001701640058069010200241f2400b804a002a006c01300c201640118337002a046c02080190019004e01d8228801b3c1c0068f8f001201ac0ac83ef06320f7400940198742004200ac33708fe0164011827100c200240348081032a015c114804100d60fbc6fc801380b2178402780148023016404f4009804a00b4004800f80b2003c0a1400980b200b4004802500223bac00b800700460772008c0590286162400184b3095e0b3c30a800709e23d640668e7302d600d402a86ed007a03145fb842280131854004806700b6002627d800900b212cc2578029000e00e4011809d0199002601c8009001f00d40054009806a016425785890026014425980d500aa007c19780450012004400d80071db600f400c8423001e175200cc007095e12cc06a805500b216240098051003e0cbc02280091db600f40018011003600e4000857700460ddc1cf841d033600cc00c8279131a05c4017846b048e1bd437d86730d4a2c2c3798db2803f12bc25980d500aa162400d8615000e0164011803709a60d5c139806307aa10740214011800e00e425984af0c2a0164011813f009a004400f858901aa00dc005805509a60d5c1c6809904e60174548401f8022006c01c820c802300e402c81430c2a04fc02684b3095e03541c784d31f3a004402f401b9c5a159c00f8051095e12cc30a808700aa006c09f8259000e008c581401f80d200e4023800a802b001c01180c6800f0164040801f009201641a4800b092a012c03780150056001c0118143004e2a5c0e7806d0a060d3414a83b3045a02f41ed8b2907820314148406f8692002c0248495005600fc0258059004602540a1802704a90126000804880db01640d5404986920874005402b80920f7401540498692012202fc05f06e50166012805880bf008c02f4047808e043a035c47f13ed011e0a3804680cf008c28240618046321a02fc05500c100f6011818e805f30440178cf68027004c01e405b80260662028c01300a101560098434809b004c201403b80260fda00dc0130161002600d8196800f0d3401180071cea002464340078aaa154c668801307ee1524003803a8093002c03483e48077008c012811103c5001e003802303c6001c00f80130046033c0c883490e7a01a402f803a808716ac2db82d4804b02040038013004604040408007040201a4040800700aa0094003825c804b008c04081d3000e051402a83dd06ee00040128130805b004c0808023805a0d1c01184ff04b900b602184ff0102) (ReplayFast.packedGroup 2 0xc012800f0012001c02c80231606000c01f8495000200140e780c3002e014c10c4003800e000c0118175179e0094004805900ae00844b340018046001c5818009007e000400b81c3042d00060118007001200c409880250326000475180ab131a0c844e6400380b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21648 : (runProg 6 (evenMask 217) (s21648,get4 s21648 0) p21648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h88 h90 h92 h94 h100 h102 h104 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4508,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z5634 u112 112),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2354,(R Z6717 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3263 127),(R Z7654 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4773 u72 72),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1361,Z6038,Z1361,Z1361⟩,⟨(R Z2593 u82 82),(R Z6902 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3579⟩,⟨⟨(R u15 Z518 15),(R Z4955 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6204 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z7091 u88 88),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,Z3858⟩,⟨⟨(R u79 Z757 79),(R Z5188 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2145,Z6448,Z2145,Z2145⟩,⟨(R Z3094 u44 44),(R (R Z7338 u44 44) u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4552,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1080 22),(R (R Z5828 u103 103) u112 112),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u102 Z2394 102),(R (R Z6752 u82 82) u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3324,Z7740,Z3324,Z3324⟩⟩,⟨⟨(R u102 Z282 102),(R Z4826 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1404,Z6088,Z1404,Z1404⟩,⟨Z2645,(R Z6941 u44 44),Z2645,Z2645⟩,Z3635⟩,⟨⟨Z618,(R Z5000 u76 76),Z618,Z618⟩,⟨(R u36 Z1822 36),Z6244,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2953 113),(R (R Z7176 u82 82) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3884⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5247,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2176,Z6536,Z2176,Z2176⟩,⟨(R u63 Z3126 63),(R Z7448 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4696 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1177 u88 88),(R Z5934 u44 44),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2518 49),Z6789,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,(R Z7836 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R Z378 u40 40),(R Z4857 u72 72),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1499,Z6132,Z1499,Z1499⟩,⟨(R u49 Z2707 49),(R Z6980 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3704⟩,⟨⟨(R Z694 u30 30),(R Z5049 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u102 Z1959 102),Z6338,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u90 Z2998 90),(R (R Z7211 u82 82) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4003 u72 72)⟩,⟨⟨Z952,Z5431,Z952,Z952⟩,⟨Z2219,Z6600,Z2219,Z2219⟩,⟨Z3189,(R (R Z7509 u88 88) u92 92),Z3189,Z3189⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4744 u72 72) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1262 90),Z5996,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2541,Z6847,Z2541,Z2541⟩,Z3496⟩,⟨⟨Z459,(R Z4914 u76 76),Z459,Z459⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6168,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u120 Z2790 120),Z7034,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3765⟩,⟨⟨(R u15 Z732 15),Z5100,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2104,(R Z6394 u88 88),Z2104,Z2104⟩,⟨(R u63 Z3037 63),(R Z7262 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4052 u76 76)⟩,⟨⟨Z977,(R Z5499 u112 112),Z977,Z977⟩,⟨Z2303,(R Z6684 u44 44),Z2303,Z2303⟩,⟨(R u63 Z3237 63),(R Z7553 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4524 u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z5689 u112 112),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2361,Z6727,Z2361,Z2361⟩,⟨(R u63 Z3268 63),(R Z7659 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4779 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1381,(R Z6048 u88 88),Z1381,Z1381⟩,⟨(R u49 Z2597 49),(R Z6908 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3591⟩,⟨⟨(R u79 Z550 79),(R Z4965 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1755 102),(R (R Z6216 u44 44) u82 82),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2914 49),Z7128,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3864⟩,⟨⟨(R u15 Z761 15),Z5210,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2155,(R Z6460 u92 92),Z2155,Z2155⟩,⟨Z3105,(R Z7391 u44 44),Z3105,Z3105⟩,Z4142⟩⟩,⟨⟨⟨Z35,(R Z4644 u103 103),Z35,Z35⟩,⟨(R u22 Z1088 22),(R Z5839 u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6758 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R Z7762 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z305 15),(R Z4836 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1414,Z6100,Z1414,Z1414⟩,⟨(R u36 Z2661 36),(R (R Z6947 u88 88) u92 92),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3654⟩,⟨⟨(R u15 Z632 15),(R (R Z5008 u76 76) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z6272,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2965,(R (R Z7190 u82 82) u92 92),Z2965,Z2965⟩,Z3922⟩,⟨⟨(R Z888 u26 26),Z5257,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2182,Z6556,Z2182,Z2182⟩,⟨(R u127 Z3151 127),Z7459,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4708,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1184 22),Z5960,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u113 Z2527 113),(R Z6796 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩,⟨⟨(R u1 Z414 1),(R Z4884 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6140,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2732 113),Z6997,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3733⟩,⟨⟨Z702,(R Z5056 u76 76),Z702,Z702⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6354 u88 88) u92 92),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u90 Z3004 90),(R (R Z7222 u44 44) u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨Z964,Z5442,Z964,Z964⟩,⟨Z2237,(R Z6656 u44 44),Z2237,Z2237⟩,⟨(R Z3200 u30 30),(R (R Z7526 u44 44) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4751 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1268 90),(R Z6010 u44 44),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2545 49),(R Z6874 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3536⟩,⟨⟨(R Z483 u26 26),(R Z4920 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1606,(R Z6176 u82 82),Z1606,Z1606⟩,⟨(R u63 Z2821 63),(R (R Z7048 u44 44) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3774⟩,⟨⟨(R u79 Z743 79),Z5125,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2113,(R Z6404 u92 92),Z2113,Z2113⟩,⟨(R u127 Z3051 127),(R Z7281 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4072 u76 76)⟩,⟨⟨Z981,Z5587,Z981,Z981⟩,⟨Z2318,Z6692,Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R (R Z7558 u44 44) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4440 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4532,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,(R Z5730 u103 103),Z1065,Z1065⟩,⟨Z2380,(R Z6734 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3291 127),(R (R Z7679 u44 44) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4800 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1390 u92 92),Z6062,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2622 113),(R Z6913 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩,⟨⟨(R u79 Z557 79),(R Z4984 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u36 Z1771 36),(R Z6224 u82 82),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2926 49),Z7134,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3874⟩,⟨⟨(R u15 Z765 15),(R Z5218 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2165,(R (R Z6476 u44 44) u92 92),Z2165,Z2165⟩,⟨Z3114,(R (R Z7406 u44 44) u88 88),Z3114,Z3114⟩,(R Z4158 u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4658 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z5848 u112 112),Z1129,Z1129⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6762 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,Z7768,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4845 u72 72) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1464,Z6110,Z1464,Z1464⟩,⟨(R u120 Z2680 120),(R (R Z6954 u44 44) u88 88),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3668⟩,⟨⟨(R u79 Z647 79),(R (R Z5034 u76 76) u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u102 Z1905 102),(R Z6294 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2986,(R Z7199 u82 82),Z2986,Z2986⟩,(R Z3981 u72 72)⟩,⟨⟨Z938,Z5266,Z938,Z938⟩,⟨Z2186,Z6566,Z2186,Z2186⟩,⟨(R u127 Z3162 127),Z7486,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4720 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1193 22),Z5972,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u113 Z2532 113),(R Z6803 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3464⟩,⟨⟨(R u1 Z426 1),(R Z4897 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1542 94),(R Z6152 u44 44),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2743 113),Z7005,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3756⟩,⟨⟨(R u94 Z711 94),(R Z5065 u103 103),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u102 Z1968 102),(R Z6366 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3008,(R (R Z7235 u82 82) u92 92),Z3008,Z3008⟩,(R Z4030 u72 72)⟩,⟨⟨Z969,(R Z5456 u103 103),Z969,Z969⟩,⟨Z2271,Z6664,Z2271,Z2271⟩,⟨(R u94 Z3216 94),(R Z7530 u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4761 u72 72),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6020,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2549 49),Z6882,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3543⟩,⟨⟨Z492,(R (R Z4929 u76 76) u103 103),Z492,Z492⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6184 u82 82),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z7072,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,Z3823⟩,⟨⟨(R u79 Z747 79),Z5173,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2133,Z6426,Z2133,Z2133⟩,⟨(R u127 Z3062 127),(R Z7290 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4094 u76 76)⟩,⟨⟨Z985,Z5596,Z985,Z985⟩,⟨Z2343,Z6700,Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R Z7562 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4540 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u86 86),(R Z5748 u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2384,(R Z6748 u82 82),Z2384,Z2384⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7686 u92 92),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨Z247,(R Z4808 u72 72),Z247,Z247⟩,⟨Z1400,Z6078,Z1400,Z1400⟩,⟨(R u113 Z2633 113),(R Z6932 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨Z579,(R Z4990 u76 76),Z579,Z579⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6232 u82 82),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2943 113),(R Z7158 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3880⟩,⟨⟨(R u79 Z787 79),Z5240,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2172,(R Z6486 u92 92),Z2172,Z2172⟩,⟨(R Z3121 u92 92),(R (R Z7429 u44 44) u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩,Z4169⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4680 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,(R Z5865 u112 112),Z1154,Z1154⟩,⟨(R (R Z2479 u40 40) u44 44),Z6776,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3420,(R Z7789 u44 44),Z3420,Z3420⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4852 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u94 Z1478 94),Z6120,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u120 Z2691 120),(R Z6958 u88 88),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3686⟩,⟨⟨Z671,(R Z5040 u76 76),Z671,Z671⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6312,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2991 u26 26),(R (R Z7205 u82 82) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,(R Z3992 u72 72)⟩,⟨⟨Z948,(R Z5294 u112 112),Z948,Z948⟩,⟨(R Z2212 u44 44),Z6586,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z7496 u44 44) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4736 u72 72) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1235,(R Z5982 u92 92),Z1235,Z1235⟩,⟨(R u113 Z2537 113),(R Z6826 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3489⟩,⟨⟨(R u65 Z441 65),(R Z4904 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6160,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2753,(R Z7028 u44 44),Z2753,Z2753⟩,Z3761⟩,⟨⟨(R u94 Z717 94),Z5072,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z2001 u40 40),(R (R Z6384 u44 44) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3012,(R Z7254 u82 82),Z3012,Z3012⟩,(R Z4044 u72 72)⟩,⟨⟨Z973,(R Z5460 u112 112),Z973,Z973⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6674 u44 44),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3224,(R Z7537 u88 88),Z3224,Z3224⟩,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4767 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1341,Z6030,Z1341,Z1341⟩,⟨(R u113 Z2569 113),Z6895,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3560⟩,⟨⟨(R Z507 u76 76),(R Z4935 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6196 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R Z7086 u88 88),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,Z3847⟩,⟨⟨(R u79 Z751 79),Z5178,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2141,Z6434,Z2141,Z2141⟩,⟨Z3073,(R Z7307 u88 88),Z3073,Z3073⟩,(R Z4104 u76 76)⟩,⟨⟨Z989,(R Z5604 u112 112),Z989,Z989⟩,⟨Z2348,Z6710,Z2348,Z2348⟩,⟨(R u127 Z3258 127),Z7591,(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4510,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5648 u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2355,(R Z6719 u92 92),Z2355,Z2355⟩,⟨Z3264,(R (R Z7655 u44 44) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4776 u72 72) u103 103),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1364,Z6040,Z1364,Z1364⟩,⟨Z2594,(R (R Z6903 u82 82) u88 88),Z2594,Z2594⟩,Z3581⟩,⟨⟨(R u15 Z519 15),(R Z4959 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6210 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R Z7093 u88 88),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩,Z3860⟩,⟨⟨Z758,(R Z5189 u112 112),Z758,Z758⟩,⟨Z2146,(R Z6454 u92 92),Z2146,Z2146⟩,⟨(R Z3096 u44 44),(R Z7340 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4632 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1082 22),(R Z5831 u103 103),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2397 u112 112),(R Z6754 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3326,(R Z7754 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u102 Z291 102),(R Z4827 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1411,Z6092,Z1411,Z1411⟩,⟨Z2647,Z6943,Z2647,Z2647⟩,Z3637⟩,⟨⟨(R u15 Z619 15),(R (R Z5004 u76 76) u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u36 Z1828 36),(R Z6248 u92 92),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2955 113),(R (R Z7183 u44 44) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5250 u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2177,Z6540,Z2177,Z2177⟩,⟨(R u63 Z3127 63),Z7450,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4701,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1179 u88 88),Z5942,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2524 49),Z6790,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z7843 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R Z379 u40 40),(R Z4858 u72 72),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6134,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2719 49),Z6992,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3706⟩,⟨⟨(R Z695 u30 30),(R Z5050 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u102 Z1960 102),Z6340,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u90 Z3001 90),(R (R Z7212 u82 82) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R Z4004 u72 72)⟩,⟨⟨Z960,Z5432,Z960,Z960⟩,⟨Z2223,(R Z6612 u44 44),Z2223,Z2223⟩,⟨Z3194,(R (R Z7510 u88 88) u92 92),Z3194,Z3194⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1264 90),Z6000,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2542 49),(R Z6851 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3498⟩,⟨⟨Z460,(R Z4916 u76 76),Z460,Z460⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6170 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u120 (R u102 Z2791 102) 120),Z7036,(R u120 (R u102 Z2791 102) 120),(R u120 (R u102 Z2791 102) 120)⟩,Z3769⟩,⟨⟨(R u15 Z735 15),Z5116,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2107,(R Z6396 u88 88),Z2107,Z2107⟩,⟨(R u127 Z3045 127),(R Z7263 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4056 u76 76)⟩,⟨⟨Z978,(R Z5504 u112 112),Z978,Z978⟩,⟨Z2304,(R Z6686 u44 44),Z2304,Z2304⟩,⟨(R u63 Z3247 63),(R Z7555 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4526,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R Z5703 u112 112),Z1023,Z1023⟩,⟨Z2364,Z6729,Z2364,Z2364⟩,⟨(R u63 Z3270 63),(R Z7664 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4780 u72 72) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1382,Z6050,Z1382,Z1382⟩,⟨(R u49 Z2598 49),(R Z6909 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3594⟩,⟨⟨(R u79 Z551 79),(R Z4979 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1762 u100 100),(R Z6218 u82 82),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2917 49),Z7131,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3866⟩,⟨⟨(R u15 Z762 15),Z5211,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2156,(R Z6464 u92 92),Z2156,Z2156⟩,⟨Z3108,(R (R Z7399 u88 88) u92 92),Z3108,Z3108⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4648 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1089 22),(R Z5843 u112 112),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6759 u44 44) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,Z7763,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z308 15),(R Z4837 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1415 u26 26),(R Z6102 u82 82),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u36 Z2667 36),(R Z6949 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3656⟩,⟨⟨(R u15 Z633 15),(R Z5010 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1871,(R Z6276 u44 44),Z1871,Z1871⟩,⟨Z2966,(R Z7192 u82 82),Z2966,Z2966⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨Z917,Z5261,Z917,Z917⟩,⟨Z2183,Z6560,Z2183,Z2183⟩,⟨(R u127 Z3152 127),(R Z7474 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4196⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4714 u112 112),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u22 Z1185 22),(R Z5962 u82 82),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u113 Z2528 113),(R Z6797 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩,⟨⟨(R u1 Z415 1),(R (R Z4885 u72 72) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1536 94),Z6146,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2733 113),Z6998,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3735⟩,⟨⟨(R u94 Z705 94),Z5058,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z6356 u88 88) u92 92),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3005,(R (R Z7228 u82 82) u92 92),Z3005,Z3005⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z965,Z5443,Z965,Z965⟩,⟨Z2238,Z6658,Z2238,Z2238⟩,⟨(R Z3201 u30 30),(R Z7527 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4324⟩⟩,⟨⟨⟨Z141,(R Z4753 u72 72),Z141,Z141⟩,⟨Z1277,(R Z6012 u44 44),Z1277,Z1277⟩,⟨(R u49 Z2546 49),(R Z6875 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3538⟩,⟨⟨(R Z484 u26 26),(R Z4922 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1629 u30 30),(R (R Z6178 u82 82) u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u63 Z2826 63),(R Z7051 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3793⟩,⟨⟨(R u79 Z744 79),Z5141,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2115,Z6410,Z2115,Z2115⟩,⟨(R u127 Z3056 127),(R (R Z7284 u44 44) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4076 u76 76)⟩,⟨⟨Z982,Z5591,Z982,Z982⟩,⟨Z2338,Z6694,Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R (R Z7559 u44 44) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1070 u86 86),Z5733,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2381,Z6738,Z2381,Z2381⟩,⟨(R u127 (R u120 Z3292 120) 127),(R (R Z7680 u44 44) u92 92),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4801 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1392 u92 92),Z6064,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2623 113),(R Z6914 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3614⟩,⟨⟨(R Z562 u76 76),(R Z4986 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u36 Z1773 36),(R Z6226 u82 82),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2930 49),Z7139,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3875⟩,⟨⟨(R u15 Z766 15),Z5220,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2166,(R Z6478 u92 92),Z2166,Z2166⟩,⟨Z3118,(R Z7407 u88 88),Z3118,Z3118⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4668,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1130,(R Z5849 u112 112),Z1130,Z1130⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6765 u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3412,(R Z7782 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z320 15),(R Z4847 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1468 u30 30),(R Z6114 u88 88),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u120 Z2684 120),(R Z6955 u88 88),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3680⟩,⟨⟨(R u79 Z648 79),(R (R Z5035 u76 76) u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u102 Z1906 102),Z6298,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2987 u26 26),(R Z7200 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z3982 u72 72)⟩,⟨⟨Z939,Z5267,Z939,Z939⟩,⟨Z2187,Z6568,Z2187,Z2187⟩,⟨(R u127 Z3163 127),(R Z7491 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4732,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1194 22),(R Z5974 u88 88),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u113 Z2533 113),(R Z6804 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465⟩,⟨⟨(R u65 Z434 65),(R (R Z4899 u72 72) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6154,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2744 113),Z7007,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3758⟩,⟨⟨(R u94 Z713 94),Z5066,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u102 Z1969 102),(R Z6368 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u90 Z3009 90),(R (R Z7236 u82 82) u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z4032 u72 72)⟩,⟨⟨Z970,Z5457,Z970,Z970⟩,⟨(R (R Z2289 u100 100) u112 112),Z6668,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R u94 Z3221 94),(R (R Z7534 u44 44) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4763 u72 72),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u90 Z1324 90),Z6024,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2550 49),(R Z6884 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3553⟩,⟨⟨(R u90 Z502 90),(R Z4930 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1659,(R (R Z6186 u82 82) u92 92),Z1659,Z1659⟩,⟨(R u127 Z2847 127),Z7079,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3830⟩,⟨⟨(R u79 Z748 79),(R Z5174 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2134,Z6428,Z2134,Z2134⟩,⟨(R u127 Z3063 127),(R Z7292 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4096 u76 76)⟩,⟨⟨Z986,(R Z5600 u103 103),Z986,Z986⟩,⟨Z2344,Z6704,Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R Z7563 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,(R Z5749 u112 112),Z1075,Z1075⟩,⟨(R u102 Z2391 102),(R Z6749 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3317,Z7735,Z3317,Z3317⟩⟩,⟨⟨(R u22 Z255 22),(R (R Z4809 u72 72) u112 112),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1401,Z6080,Z1401,Z1401⟩,⟨(R u113 Z2634 113),(R Z6934 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩,⟨⟨(R Z587 u44 44),(R Z4991 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1815 u100 100),Z6234,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2946 113),(R Z7165 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3881⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),(R Z5243 u112 112),(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z2173,(R Z6488 u92 92),Z2173,Z2173⟩,⟨(R Z3122 u92 92),(R Z7430 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,Z5868,Z1167,Z1167⟩,⟨(R u49 Z2509 49),(R Z6779 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,Z7794,Z3432,Z3432⟩⟩,⟨⟨Z365,(R Z4853 u72 72),Z365,Z365⟩,⟨(R u94 Z1481 94),(R Z6122 u92 92),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2697 u100 100),(R Z6972 u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3697⟩,⟨⟨Z678,(R Z5041 u76 76),Z678,Z678⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6314,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2992,(R (R Z7206 u82 82) u88 88),Z2992,Z2992⟩,(R Z4000 u72 72)⟩,⟨⟨Z949,(R Z5308 u112 112),Z949,Z949⟩,⟨(R Z2214 u44 44),Z6592,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3175,(R (R Z7502 u88 88) u92 92),Z3175,Z3175⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4738 u72 72) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1256 u26 26),(R Z5984 u92 92),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2538 113),(R Z6827 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3491⟩,⟨⟨(R u65 Z447 65),(R Z4906 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6162,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7029 u44 44),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3762⟩,⟨⟨Z719,Z5089,Z719,Z719⟩,⟨(R Z2002 u40 40),(R Z6386 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3018,(R Z7255 u82 82),Z3018,Z3018⟩,(R Z4046 u72 72)⟩,⟨⟨Z974,Z5462,Z974,Z974⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6676 u44 44),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3232 63),(R Z7538 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4769 u72 72),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1343,Z6032,Z1343,Z1343⟩,⟨(R u113 Z2570 113),Z6898,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3561⟩,⟨⟨Z512,(R Z4936 u76 76),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6198 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z7087 u88 88),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,Z3848⟩,⟨⟨(R u79 Z752 79),(R Z5183 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2142,Z6440,Z2142,Z2142⟩,⟨Z3075,(R (R Z7308 u88 88) u92 92),Z3075,Z3075⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z990,Z5606,Z990,Z990⟩,⟨Z2349,Z6713,Z2349,Z2349⟩,⟨(R u127 Z3259 127),(R Z7618 u44 44),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4512,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z5649 u112 112),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2358,Z6721,Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z7656 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z194,(R Z4777 u72 72),Z194,Z194⟩,⟨Z1366,Z6042,Z1366,Z1366⟩,⟨(R u49 Z2595 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3586⟩,⟨⟨(R u15 Z525 15),(R (R Z4962 u76 76) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1712,(R Z6212 u82 82),Z1712,Z1712⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z7094 u88 88),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩,Z3861⟩,⟨⟨(R u15 Z759 15),Z5192,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2153,(R Z6456 u92 92),Z2153,Z2153⟩,⟨Z3099,(R Z7357 u44 44),Z3099,Z3099⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4634 u103 103) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1083 22),(R (R Z5833 u103 103) u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2401,(R Z6755 u82 82),Z2401,Z2401⟩,⟨Z3327,(R Z7760 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4831 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1412,Z6096,Z1412,Z1412⟩,⟨(R u36 Z2655 36),Z6944,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3639⟩,⟨⟨(R u15 Z621 15),(R Z5005 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1834 36),Z6256,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2956 113),(R Z7185 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5251,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2178,Z6548,Z2178,Z2178⟩,⟨(R u63 Z3128 63),(R Z7456 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1180 u88 88),Z5956,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2525 113),Z6791,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3455⟩,⟨⟨Z406,(R (R (R Z4879 u72 72) u103 103) u112 112),Z406,Z406⟩,⟨(R u94 Z1530 94),Z6136,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2727 113),Z6995,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3719⟩,⟨⟨(R Z696 u30 30),(R (R Z5052 u76 76) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6342,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3002,(R (R Z7213 u82 82) u88 88),Z3002,Z3002⟩,(R Z4006 u72 72)⟩,⟨⟨Z961,Z5436,Z961,Z961⟩,⟨Z2224,Z6620,Z2224,Z2224⟩,⟨Z3198,(R Z7522 u88 88),Z3198,Z3198⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4749 u72 72) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1265 90),Z6006,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2543 49),Z6854,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3500⟩,⟨⟨Z472,(R (R Z4917 u76 76) u112 112),Z472,Z472⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u120 (R u102 Z2793 102) 120),(R Z7038 u82 82),(R u120 (R u102 Z2793 102) 120),(R u120 (R u102 Z2793 102) 120)⟩,Z3771⟩,⟨⟨(R u15 Z741 15),Z5122,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2108,(R Z6398 u88 88),Z2108,Z2108⟩,⟨(R u127 Z3049 127),(R Z7270 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4062 u76 76)⟩,⟨⟨Z979,(R Z5505 u112 112),Z979,Z979⟩,⟨Z2312,(R Z6688 u44 44),Z2312,Z2312⟩,⟨(R u127 Z3248 127),(R Z7556 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1025 22),(R Z5704 u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2367,(R Z6731 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3271 63),(R (R Z7673 u44 44) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4782 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1388 u92 92),(R Z6054 u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2610 49),(R Z6911 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3595⟩,⟨⟨(R u79 Z555 79),(R Z4980 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1765,(R Z6220 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2920 49),(R Z7132 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3868⟩,⟨⟨(R u15 Z763 15),(R Z5214 u103 103),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2163,(R Z6472 u92 92),Z2163,Z2163⟩,⟨Z3109,(R Z7401 u88 88),Z3109,Z3109⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4652,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1092 22),Z5845,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6760 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3393,Z7766,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z309 15),(R Z4838 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1416 u26 26),(R Z6104 u82 82),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2669 u56 56),(R Z6950 u88 88),(R Z2669 u56 56),(R Z2669 u56 56)⟩,Z3665⟩,⟨⟨(R u15 Z634 15),(R Z5011 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1885,Z6286,Z1885,Z1885⟩,⟨Z2976,(R Z7193 u82 82),Z2976,Z2976⟩,(R Z3978 u72 72)⟩,⟨⟨Z922,Z5263,Z922,Z922⟩,⟨Z2184,Z6562,Z2184,Z2184⟩,⟨(R u127 Z3153 127),(R Z7480 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4204⟩⟩,⟨⟨⟨Z88,(R Z4716 u112 112),Z88,Z88⟩,⟨Z1188,(R Z5964 u82 82),Z1188,Z1188⟩,⟨(R u113 Z2530 113),(R (R Z6801 u44 44) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3462⟩,⟨⟨(R u1 Z420 1),(R Z4888 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z6148,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2738 113),Z6999,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3737⟩,⟨⟨(R u94 Z707 94),Z5060,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6362 u88 88),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u90 Z3006 90),(R (R Z7229 u82 82) u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z4024 u72 72)⟩,⟨⟨Z966,(R Z5450 u112 112),Z966,Z966⟩,⟨Z2240,Z6660,Z2240,Z2240⟩,⟨(R Z3203 u30 30),(R Z7528 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩,Z4326⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4755 u72 72),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1287,Z6014,Z1287,Z1287⟩,⟨(R u49 Z2547 49),(R Z6876 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3540⟩,⟨⟨(R Z485 u26 26),(R Z4924 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1630 u30 30),(R (R Z6180 u82 82) u88 88),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z7063 u44 44),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3794⟩,⟨⟨(R u79 Z745 79),Z5146,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2130,Z6412,Z2130,Z2130⟩,⟨(R u127 Z3057 127),(R (R Z7285 u44 44) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4080 u76 76)⟩,⟨⟨Z983,Z5593,Z983,Z983⟩,⟨Z2340,Z6696,Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R (R Z7560 u44 44) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4454 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4536,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1071 u86 86),(R Z5734 u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z2382 102),Z6739,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R (R Z7681 u44 44) u92 92),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4802 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1393,Z6066,Z1393,Z1393⟩,⟨(R u113 Z2624 113),(R Z6915 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3615⟩,⟨⟨Z568,(R (R Z4987 u76 76) u112 112),Z568,Z568⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6228 u82 82),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2932 49),Z7141,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3878⟩,⟨⟨(R u15 Z767 15),Z5221,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2170,(R Z6482 u92 92),Z2170,Z2170⟩,⟨(R Z3119 u92 92),(R Z7408 u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4676,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,(R Z5853 u112 112),Z1148,Z1148⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6767 u92 92),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3417,(R Z7787 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z340 79),(R Z4848 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1470 u30 30),(R Z6116 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u120 Z2686 120),(R Z6956 u88 88),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3683⟩,⟨⟨(R u79 Z660 79),(R Z5037 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1923 u103 103),(R Z6302 u92 92),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2989 u26 26),(R Z7201 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z3984 u72 72)⟩,⟨⟨Z940,(R Z5285 u103 103),Z940,Z940⟩,⟨Z2188,Z6580,Z2188,Z2188⟩,⟨(R u127 Z3164 127),(R Z7492 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4733 u72 72) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1196 22),(R Z5976 u88 88),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u113 Z2534 113),(R Z6805 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨(R u65 Z437 65),(R (R Z4900 u72 72) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6156,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2745 113),Z7025,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3759⟩,⟨⟨(R u94 Z714 94),(R Z5069 u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u102 Z1970 102),(R Z6378 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u90 Z3010 90),(R Z7248 u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨Z971,Z5458,Z971,Z971⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6670,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨(R u94 Z3222 94),(R Z7535 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩,Z4344⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4764 u72 72) u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6026,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2551 49),(R Z6887 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3555⟩,⟨⟨Z503,(R Z4932 u76 76),Z503,Z503⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6188 u82 82) u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2850 127),Z7080,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3842⟩,⟨⟨(R u79 Z749 79),Z5176,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2135,(R Z6430 u44 44),Z2135,Z2135⟩,⟨Z3068,(R Z7293 u88 88),Z3068,Z3068⟩,(R Z4098 u76 76)⟩,⟨⟨Z987,Z5601,Z987,Z987⟩,⟨Z2345,Z6706,Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R Z7564 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4548,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1077 22),Z5752,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u102 Z2392 102),(R (R Z6750 u82 82) u88 88),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3320,(R Z7736 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u22 Z261 22),(R Z4811 u72 72),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1402,(R Z6082 u44 44),Z1402,Z1402⟩,⟨(R u113 Z2635 113),Z6936,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨(R Z588 u44 44),(R Z4995 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1817 u103 103),(R Z6238 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2947 113),(R Z7166 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5245,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2174,(R Z6490 u92 92),Z2174,Z2174⟩,⟨(R Z3123 u92 92),(R Z7432 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1171,(R Z5871 u112 112),Z1171,Z1171⟩,⟨(R u49 Z2511 49),Z6783,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3434,Z7795,Z3434,Z3434⟩⟩,⟨⟨(R Z375 u40 40),(R Z4854 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u94 Z1482 94),(R Z6124 u92 92),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2700,(R Z6973 u92 92),Z2700,Z2700⟩,Z3701⟩,⟨⟨Z689,(R Z5046 u76 76),Z689,Z689⟩,⟨(R u102 Z1956 102),(R Z6330 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u90 Z2995 90),(R (R Z7209 u82 82) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4001 u72 72)⟩,⟨⟨Z950,(R Z5309 u112 112),Z950,Z950⟩,⟨Z2217,Z6596,Z2217,Z2217⟩,⟨Z3177,(R (R Z7503 u88 88) u92 92),Z3177,Z3177⟩,(R Z4238 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4739 u72 72) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1259 u26 26),Z5990,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2539 113),(R Z6843 u44 44),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3493⟩,⟨⟨(R u65 Z450 65),(R Z4908 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6164,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u120 Z2781 120),Z7031,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3763⟩,⟨⟨(R u15 Z726 15),Z5091,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2083,(R Z6388 u88 88),Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R Z7256 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4047 u72 72)⟩,⟨⟨Z975,Z5463,Z975,Z975⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6680 u44 44),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3234 63),(R (R Z7541 u44 44) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4362⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4771 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1350,(R Z6034 u82 82),Z1350,Z1350⟩,⟨(R u113 Z2572 113),Z6899,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3572⟩,⟨⟨(R u15 Z513 15),(R Z4953 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6200 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2896 120),(R Z7089 u88 88),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3849⟩,⟨⟨(R u79 Z753 79),Z5185,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2143,Z6444,Z2143,Z2143⟩,⟨Z3086,(R (R Z7315 u44 44) u88 88),Z3086,Z3086⟩,(R Z4116 u76 76)⟩,⟨⟨Z1006,Z5607,Z1006,Z1006⟩,⟨Z2351,(R Z6714 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R (R Z7647 u44 44) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4498 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4522 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5652,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2360,(R Z6726 u44 44),Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R Z7657 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4778 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1367,(R Z6046 u88 88),Z1367,Z1367⟩,⟨(R u49 Z2596 49),(R Z6907 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3589⟩,⟨⟨(R u15 Z531 15),(R Z4964 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1737 u38 38),(R (R Z6214 u44 44) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2912,(R (R Z7113 u44 44) u92 92),Z2912,Z2912⟩,Z3863⟩,⟨⟨(R u15 Z760 15),Z5209,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2154,(R Z6458 u92 92),Z2154,Z2154⟩,⟨Z3100,(R Z7383 u44 44),Z3100,Z3100⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4636 u103 103) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1086 22),(R (R Z5834 u103 103) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6756 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3355,(R Z7761 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4834 u72 72) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1413,Z6098,Z1413,Z1413⟩,⟨(R u36 Z2657 36),Z6945,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3641⟩,⟨⟨(R u15 Z622 15),(R Z5007 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z6260,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2958 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3902⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5254 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2180,(R Z6552 u44 44),Z2180,Z2180⟩,⟨(R u63 Z3140 63),Z7458,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4706,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1183 22),Z5958,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u113 Z2526 113),(R (R Z6794 u88 88) u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩,⟨⟨(R u1 Z411 1),(R (R Z4882 u72 72) u103 103),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6138,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2731 113),(R Z6996 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3722⟩,⟨⟨(R Z697 u30 30),(R (R Z5053 u76 76) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6346,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3003,(R (R Z7214 u82 82) u88 88),Z3003,Z3003⟩,(R Z4008 u72 72)⟩,⟨⟨Z962,(R Z5439 u112 112),Z962,Z962⟩,⟨Z2236,(R Z6654 u44 44),Z2236,Z2236⟩,⟨(R Z3199 u30 30),(R Z7525 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4750 u72 72) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1267 90),Z6008,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2544 49),Z6855,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3505⟩,⟨⟨(R Z482 u26 26),(R Z4919 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,(R (R Z7039 u82 82) u88 88),Z2806,Z2806⟩,Z3773⟩,⟨⟨(R u79 Z742 79),(R Z5123 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2110,(R Z6402 u92 92),Z2110,Z2110⟩,⟨(R u127 Z3050 127),(R (R Z7278 u44 44) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4064 u76 76)⟩,⟨⟨Z980,Z5508,Z980,Z980⟩,⟨Z2313,Z6690,Z2313,Z2313⟩,⟨(R u127 Z3249 127),(R (R Z7557 u44 44) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1064,Z5707,Z1064,Z1064⟩,⟨(R u102 Z2379 102),Z6733,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3274 63),(R Z7675 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4783 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1389 u92 92),(R Z6056 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2621 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3596⟩,⟨⟨(R u79 Z556 79),(R (R Z4983 u76 76) u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u36 Z1770 36),(R Z6222 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2921 49),Z7133,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3873⟩,⟨⟨(R u15 Z764 15),Z5215,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2164,(R (R Z6474 u44 44) u92 92),Z2164,Z2164⟩,⟨Z3111,(R Z7402 u88 88),Z3111,Z3111⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1095 22),Z5846,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6761 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,Z7767,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4841 u72 72) u103 103),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1447,Z6108,Z1447,Z1447⟩,⟨(R u120 Z2678 120),(R Z6953 u88 88),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3666⟩,⟨⟨(R u79 Z645 79),(R (R Z5029 u76 76) u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1896 u38 38),Z6292,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2977,(R (R Z7197 u44 44) u82 82),Z2977,Z2977⟩,(R Z3980 u72 72)⟩,⟨⟨Z935,(R Z5264 u112 112),Z935,Z935⟩,⟨Z2185,Z6564,Z2185,Z2185⟩,⟨(R u127 Z3154 127),(R Z7481 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4208⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4718 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1190,Z5968,Z1190,Z1190⟩,⟨(R u113 Z2531 113),(R Z6802 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3463⟩,⟨⟨(R u1 Z423 1),(R (R Z4894 u72 72) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z6150 u44 44),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2739 113),(R Z7004 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3741⟩,⟨⟨Z708,Z5061,Z708,Z708⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6364 u88 88),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u90 Z3007 90),(R (R (R Z7233 u44 44) u82 82) u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R Z4028 u72 72)⟩,⟨⟨Z967,Z5452,Z967,Z967⟩,⟨Z2241,Z6662,Z2241,Z2241⟩,⟨(R u94 Z3210 94),(R Z7529 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4328⟩⟩,⟨⟨⟨Z158,(R Z4757 u72 72),Z158,Z158⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6018,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2548 49),Z6881,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3542⟩,⟨⟨(R u90 Z491 90),(R Z4926 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1631,(R Z6182 u82 82),Z1631,Z1631⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z7068 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,Z3813⟩,⟨⟨(R u79 Z746 79),(R Z5167 u103 103),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2131,Z6416,Z2131,Z2131⟩,⟨(R u127 Z3061 127),(R Z7288 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4092 u76 76) u103 103)⟩,⟨⟨Z984,(R Z5594 u112 112),Z984,Z984⟩,⟨Z2342,Z6698,Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z7561 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4456 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4538 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u86 86),Z5737,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z2383 102),Z6745,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3297 127),(R Z7682 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4806 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1399,Z6068,Z1399,Z1399⟩,⟨(R u113 Z2632 113),(R Z6916 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3617⟩,⟨⟨Z577,(R Z4989 u76 76),Z577,Z577⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6230 u82 82),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2940 113),Z7142,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3879⟩,⟨⟨(R u15 Z768 15),Z5236,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2171,(R Z6484 u92 92),Z2171,Z2171⟩,⟨(R Z3120 u92 92),(R Z7409 u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4678 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1153,Z5856,Z1153,Z1153⟩,⟨(R Z2477 u44 44),Z6773,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3418,(R Z7788 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4851 u72 72) u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1471 u30 30),Z6118,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2688,(R Z6957 u88 88),Z2688,Z2688⟩,Z3684⟩,⟨⟨Z669,(R (R Z5038 u76 76) u112 112),Z669,Z669⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6310,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2990 u26 26),(R (R (R Z7203 u82 82) u88 88) u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z3990 u72 72)⟩,⟨⟨Z941,(R Z5291 u103 103),Z941,Z941⟩,⟨Z2189,(R Z6584 u44 44),Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z7495 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4734 u72 72) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,Z5980,Z1199,Z1199⟩,⟨(R u113 Z2535 113),(R Z6820 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3488⟩,⟨⟨(R u65 Z440 65),(R Z4903 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,Z6158,Z1553,Z1553⟩,⟨Z2750,Z7026,Z2750,Z2750⟩,Z3760⟩,⟨⟨(R u94 Z716 94),Z5071,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u102 Z1975 102),(R (R Z6382 u44 44) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u90 Z3011 90),(R (R Z7252 u44 44) u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨Z972,Z5459,Z972,Z972⟩,⟨(R (R Z2291 u76 76) u112 112),Z6672,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u94 Z3223 94),(R Z7536 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩,Z4352⟩⟩,⟨⟨⟨Z162,(R Z4766 u72 72),Z162,Z162⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6028,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u113 Z2568 113),Z6891,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3559⟩,⟨⟨(R u90 Z504 90),(R (R Z4933 u76 76) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6194 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2886 120),(R Z7085 u88 88),(R u120 Z2886 120),(R u120 Z2886 120)⟩,Z3843⟩,⟨⟨(R u79 Z750 79),Z5177,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2136,(R Z6432 u44 44),Z2136,Z2136⟩,⟨Z3071,(R Z7302 u44 44),Z3071,Z3071⟩,(R Z4100 u76 76)⟩,⟨⟨Z988,Z5603,Z988,Z988⟩,⟨Z2347,Z6708,Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z7566 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1079 22),(R (R Z5819 u103 103) u112 112),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2393,(R Z6751 u82 82),Z2393,Z2393⟩,⟨Z3323,Z7739,Z3323,Z3323⟩⟩,⟨⟨(R u22 Z264 22),(R Z4812 u72 72),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1403,(R Z6084 u44 44),Z1403,Z1403⟩,⟨(R u113 Z2636 113),Z6937,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩,⟨⟨(R Z590 u44 44),(R (R Z4998 u76 76) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u36 Z1821 36),(R Z6240 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2952 113),(R (R Z7174 u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5246,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2175,(R Z6492 u92 92),Z2175,Z2175⟩,⟨Z3124,Z7444,Z3124,Z3124⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4694 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1176 u88 88),(R Z5887 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2515 49),Z6784,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R Z7834 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4855 u72 72) u112 112),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1491,Z6130,Z1491,Z1491⟩,⟨(R u49 Z2706 49),(R Z6979 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3703⟩,⟨⟨(R Z692 u30 30),(R (R Z5047 u76 76) u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u102 Z1957 102),Z6334,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2997,(R (R (R Z7210 u44 44) u82 82) u88 88),Z2997,Z2997⟩,(R Z4002 u72 72)⟩,⟨⟨Z951,Z5312,Z951,Z951⟩,⟨Z2218,Z6598,Z2218,Z2218⟩,⟨Z3183,(R (R (R Z7507 u44 44) u88 88) u92 92),Z3183,Z3183⟩,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4740 u72 72) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1260 u26 26),Z5992,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2540 113),Z6846,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495⟩,⟨⟨(R u65 Z452 65),(R Z4910 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6166,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u120 (R u102 Z2782 102) 120),Z7032,(R u120 (R u102 Z2782 102) 120),(R u120 (R u102 Z2782 102) 120)⟩,Z3764⟩,⟨⟨(R u15 Z731 15),(R Z5098 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2084,(R Z6390 u88 88),Z2084,Z2084⟩,⟨(R u63 Z3025 63),(R (R Z7260 u44 44) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4048 u72 72)⟩,⟨⟨Z976,(R (R Z5484 u103 103) u112 112),Z976,Z976⟩,⟨Z2300,(R Z6682 u44 44),Z2300,Z2300⟩,⟨(R u63 Z3236 63),(R (R Z7552 u44 44) u88 88),(R u63 Z3236 63),(R u63 Z3236 63)⟩,Z4364⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4772 u72 72),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1357,(R Z6036 u82 82),Z1357,Z1357⟩,⟨(R u113 Z2575 113),(R Z6901 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3575⟩,⟨⟨(R u15 Z517 15),(R Z4954 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6202 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R Z7090 u44 44) u88 88),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,Z3854⟩,⟨⟨(R u79 Z755 79),Z5186,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2144,Z6446,Z2144,Z2144⟩,⟨(R Z3092 u44 44),(R Z7317 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4120 u76 76)⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z5630 u103 103),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2352,Z6716,Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z7652 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4500 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21648 ok21648)
