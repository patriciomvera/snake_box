import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s36802 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244301) (lf 738671706507608084) (lf 90117)) (node (lf 10805813393) (lf 1335380) (lf 134148203872312) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 9150404808059149271080) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 108807751488355205487820840) (lf 105014366699556) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 3211577) (lf 1098959680724140052) (lf 2885787659)) (node (lf 102816082649227) (lf 981902379597906006) (lf 1098987168515031110) (lf 102816082649227)) (node (lf 981902380672499858) (lf 123159664394326) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175186156) (lf 103360468844592) (lf 16175186156) (lf 16175186156))) (node (node (lf 10134659219) (lf 3408225) (lf 891803990382542886) (lf 10134659219)) (node (lf 103366039732372) (lf 819740897712504856) (lf 103366039732372) (lf 103366039732372)) (node (lf 15034163414) (lf 1008919572671742016) (lf 15034163414) (lf 15034163414)) (node (lf 70926621122617) (lf 107764957970500) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 33537050976269) (lf 1008895936393117712) (lf 108857020432432) (lf 33537050976269)) (node (lf 12685107357) (lf 1080987063388209176) (lf 12685107357) (lf 12685107357)) (node (lf 1013431976714764448) (lf 105015306608690) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664395965) (lf 990907379560972370) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335431) (lf 3473689) (lf 972858889278455828) (lf 1335431)) (node (lf 10773348921001831055364) (lf 16912769148) (lf 891816085681651772) (lf 10773348921001831055364)) (node (lf 14832672909) (lf 100067235512366) (lf 14832672909) (lf 14832672909)) (node (lf 15772246187) (lf 972882533879054372) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3178821) (lf 765702101975515172) (lf 15944059559941)) (node (lf 91277957943850287122137102) (lf 1117015863829921888) (lf 1098999263142838352) (lf 91277957943850287122137102)) (node (lf 51133264076821) (lf 819750795330633774) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662547) (lf 105015306289202) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182728842672787832836) (lf 3342701) (lf 990885382684278826) (lf 10182728842672787832836)) (node (lf 1107989974220161174) (lf 12482723864) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191345281055680184474) (lf 1117024657037197376) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905708437720) (lf 909835982755938374) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 103914386137229) (lf 123156241842200) (lf 1098993765584617520) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 123155772080156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 891817738975625228) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 1098997069152944216) (lf 974943) (lf 974943)))) (node (node (node (lf 1351813) (lf 3260709) (lf 1062930883168108564) (lf 1351813)) (node (lf 96218610196615) (lf 1008913531129298998) (lf 7969885260326791331908) (lf 96218610196615)) (node (lf 131405532717255) (lf 123157516910646) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517101) (lf 882796792805621798) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154255887) (lf 3440975) (lf 846766895268331556) (lf 3154255887)) (node (lf 35737416572945) (lf 8855193839290336739344) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311441748119) (lf 1080963973643763766) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936101522781798484) (lf 12818448440) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 3211639) (lf 1062942977796407338) (lf 12282159239)) (node (lf 1531963) (lf 981884780365135896) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 8855446074954330406990) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250203) (lf 122609103142986) (lf 16846250203) (lf 16846250203))) (node (node (lf 778267) (lf 927831143905607708) (lf 972875381953134642) (lf 778267)) (node (lf 1630279) (lf 7896134290838605381660) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 1098983321835044876) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 1099008064269221996) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1630343) (lf 3457327) (lf 8117450179329202356244) (lf 1630343)) (node (lf 57728185999399) (lf 138549404860480) (lf 9002983993249698086980) (lf 57728185999399)) (node (lf 6510223377) (lf 16107044928) (lf 6510223377) (lf 6510223377)) (node (lf 8855513644349823500462) (lf 882810541734133802) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035244966473436872716) (lf 3424599) (lf 90166933454884) (lf 10035244966473436872716)) (node (lf 16308920467) (lf 927820693713305616) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348761) (lf 9298276005921082507318) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986896951) (lf 882808887433527356) (lf 7986896951) (lf 7986896951))) (node (node (lf 3959660571) (lf 3383707) (lf 6979780656) (lf 3959660571)) (node (lf 138001394393259) (lf 1117005965339246616) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 1135030259721961556) (lf 778327) (lf 778327)) (node (lf 114852675792889672658288700) (lf 122610042732624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564823) (lf 1116999921246863400) (lf 972885277557686328) (lf 1564823)) (node (lf 7047012421) (lf 95668786282536) (lf 7047012421) (lf 7047012421)) (node (lf 7986798631) (lf 909808494965243924) (lf 7986798631) (lf 7986798631)) (node (lf 17249018097) (lf 76971183112204) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 90119) (lf 3375377) (lf 7748371182666264117268) (lf 90119)) (node (lf 303139) (lf 14631067738) (lf 990910671452045368) (lf 303139)) (node (lf 13893197963) (lf 927833887450071080) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 860290893927120932) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3473723) (lf 9002956945263654748180) (lf 5033517067)) (node (lf 1053937981793255562) (lf 1080981571400237142) (lf 8117513259410799607882) (lf 1053937981793255562)) (node (lf 51133264076883) (lf 123159932829786) (lf 51133264076883) (lf 51133264076883)) (node (lf 1990771) (lf 111063492804656) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 3514795) (lf 1062940778772758566) (lf 12013723795)) (node (lf 134153036398740) (lf 1080949679992307736) (lf 134153036398740) (lf 134153036398740)) (node (lf 16644833497) (lf 119852807913536) (lf 16644833497) (lf 16644833497)) (node (lf 66527500640313) (lf 1004418178778546244) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663781805736280084) (lf 107213658325016) (lf 111056043720752) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 6862945485923151052828) (lf 138551150198940) (lf 138551150198940)) (node (lf 843877) (lf 118760074371160) (lf 843877) (lf 843877)) (node (lf 9445872513900345000124) (lf 122609640210514) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335443) (lf 3391773) (lf 1098959680723877908) (lf 1335443)) (node (lf 1026913085091496068) (lf 107214061338670) (lf 972880879511273532) (lf 1026913085091496068)) (node (lf 120959836651660) (lf 11677630510) (lf 120959836651660) (lf 120959836651660)) (node (lf 68727060930661) (lf 105014367158308) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1206980094371930116) (lf 3342661) (lf 891802890870849572) (lf 1206980094371930116)) (node (lf 131403384971407) (lf 1135039060579942512) (lf 972892975212986450) (lf 131403384971407)) (node (lf 64327672045637) (lf 9297996778346138517550) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 891817741525762098) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046451145187332) (lf 3441009) (lf 93463857528874) (lf 10182981046451145187332)) (node (lf 35737953558553) (lf 14362001432) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1080977167783460942) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 972886383981690950) (lf 8389615731) (lf 8389615731))) (node (node (lf 6936696433977169445004) (lf 136352529055768) (lf 1098997064119550000) (lf 6936696433977169445004)) (node (lf 581699) (lf 6862972507520915324956) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 105012756348940) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 122610311299164) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3211559) (lf 7453331363877431509012) (lf 13221601413)) (node (lf 100617059360903) (lf 102265520652346) (lf 7748542345840383574084) (lf 100617059360903)) (node (lf 1071978770998051014) (lf 12482773050) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 91265841102886) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3260753) (lf 7305793448880598712356) (lf 9731956875)) (node (lf 11216124835161333678120) (lf 9664200720) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798002144061571270) (lf 8265069186607118663734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549875) (lf 118753161895992) (lf 16980549875) (lf 16980549875))) (node (node (lf 31337759301653) (lf 3449251) (lf 972875381952888880) (lf 31337759301653)) (node (lf 67624059232283) (lf 981886979388424216) (lf 67624059232283) (lf 67624059232283)) (node (lf 123709890977949) (lf 9298239990318203011150) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 990902981514461258) (lf 2072701) (lf 2072701))) (node (node (lf 778255) (lf 981891931620196380) (lf 9002983983354093436978) (lf 778255)) (node (lf 5839052807) (lf 9150512887853136592924) (lf 5839052807) (lf 5839052807)) (node (lf 6778560549) (lf 860278798225293332) (lf 6778560549) (lf 6778560549)) (node (lf 8658067569) (lf 7231790286609372577804) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 7748524305053594992660) (lf 13355901063)) (node (lf 57728186064937) (lf 963883583041880142) (lf 7748542346939895201862) (lf 57728186064937)) (node (lf 1728595) (lf 119860592590926) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 93464864358442) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956877) (lf 3359067) (lf 972867686445547556) (lf 9731956877)) (node (lf 133603213598867) (lf 8855364976076177129488) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288981) (lf 8265069188806141919290) (lf 6510288981) (lf 6510288981)) (node (lf 16712130803) (lf 1004418178241675324) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361547) (lf 3539327) (lf 103359462211632) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 123151745450008) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 9298140915524447191126) (lf 1827031) (lf 1827031)) (node (lf 139105067245757) (lf 12818645072) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191210140627507527822) (lf 11677491246) (lf 1098986069003108408) (lf 8191210140627507527822)) (node (lf 5973352517) (lf 113260972589096) (lf 5973352517) (lf 5973352517)) (node (lf 16577781959) (lf 945837291984273428) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 7969840193544191967244) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 765693304271880212) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 15033172035) (lf 120953259130936) (lf 1351843)) (node (lf 8634058124478159274122) (lf 8265069178910537269288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 891817740586237988) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3350935) (lf 1062930883168501780) (lf 13624254603)) (node (lf 26941189349415) (lf 1008926174237950042) (lf 1062964968028782672) (lf 26941189349415)) (node (lf 51132995625029) (lf 131956428636256) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 115461539381296) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 3309923) (lf 91266445082662) (lf 14161436819)) (node (lf 30239992635415) (lf 92363272028184) (lf 30239992635415) (lf 30239992635415)) (node (lf 50033349713947) (lf 981902372551442496) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643491687329514818043960) (lf 107764958167108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 86322065875085) (lf 107214597963800) (lf 118753162035248) (lf 86322065875085)) (node (lf 516151) (lf 95667980976156) (lf 516151) (lf 516151)) (node (lf 942183) (lf 860278797688422412) (lf 942183) (lf 942183)) (node (lf 1056891) (lf 1098993765584724050) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 882786895388934164) (lf 1409392645)) (node (lf 30239724199943) (lf 1080971124630487086) (lf 1098981670956695612) (lf 30239724199943)) (node (lf 129757137633420) (lf 131953073193006) (lf 129757137633420) (lf 129757137633420)) (node (lf 1639378441600868458) (lf 1098983323445657636) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 86321394720901) (lf 3162443) (lf 90166933192740) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 927820693310210064) (lf 1062968266563846232) (lf 1071961176664227982)) (node (lf 102762089264516544363790356) (lf 9298167915131978907694) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 972882534818578482) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 3539313) (lf 882798990822244394) (lf 1237015)) (node (lf 66524279136281) (lf 16643981336) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 8265105228598277226574) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255332443) (lf 108858631249990) (lf 8255332443) (lf 8255332443))) (node (node (lf 8117414155484147122316) (lf 10940022812) (lf 129749620686896) (lf 8117414155484147122316)) (node (lf 1630403) (lf 819740899725983772) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 972882532268441612) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 1098999263142862940) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3424553) (lf 846758100785922068) (lf 1105927)) (node (lf 8486322021408760414342) (lf 981891933633462330) (lf 990899676335702084) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 131953878499386) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 105014501376038) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3227987) (lf 8707745998485074772004) (lf 11745222795)) (node (lf 11289920815357227327522) (lf 123154966773776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798001593970114710) (lf 1008906378532257846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 120959097602104) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330573015638421454868) (lf 3219847) (lf 103358120001584) (lf 10330573015638421454868)) (node (lf 94902964506261946789871642) (lf 131948912050200) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980386013) (lf 1080981565829988436) (lf 16980386013) (lf 16980386013)) (node (lf 68727732019261) (lf 122609103339594) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319055) (lf 1135014318951071772) (lf 9003074055346641010738) (lf 1319055)) (node (lf 118211393151111) (lf 1134992876326518812) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 860285395295158292) (lf 16443547845) (lf 16443547845)) (node (lf 8658034785) (lf 738667310071709708) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 92368641507460) (lf 3227955) (lf 909808493958610964) (lf 92368641507460)) (node (lf 1400875) (lf 1135020368882270286) (lf 108858631127110) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 138552290541646) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184976) (lf 990896932791222314) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1543675923) (lf 3539291) (lf 91263223595046) (lf 1543675923)) (node (lf 16443220147) (lf 1134986279256752144) (lf 16443220147) (lf 16443220147)) (node (lf 5973385241) (lf 1135009369000935482) (lf 5973385241) (lf 5973385241)) (node (lf 16577880279) (lf 105015977771068) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 13087408144) (lf 1062952873400696880) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 981902372551442456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537232) (lf 9150593986731289870426) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304224719085) (lf 129749620613200) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346525) (lf 12483584058) (lf 111056043720760) (lf 4362346525)) (node (lf 1477229061658427460) (lf 123156577386536) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 8121032807) (lf 105013293416468) (lf 8121032807) (lf 8121032807)) (node (lf 3252619) (lf 945832893065330700) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 846758097833033748) (lf 1335429)) (node (lf 1351717) (lf 16107044931) (lf 7305793462074738245692) (lf 1351717)) (node (lf 15906611403) (lf 9150566937645734903848) (lf 15906611403) (lf 15906611403)) (node (lf 15906726059) (lf 105014366961700) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3473729) (lf 747687701855387684) (lf 13624369291)) (node (lf 25841409253391) (lf 1080983770423492698) (lf 1062968266563715152) (lf 25841409253391)) (node (lf 46734814781461) (lf 138554572243056) (lf 46734814781461) (lf 46734814781461)) (node (lf 7718199347) (lf 129755190755376) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074131) (lf 3309929) (lf 846770192460939306) (lf 46730922074131)) (node (lf 93696104730989123407757334) (lf 1116985074618007576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 1135026961187029056) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283609) (lf 1062957271447494724) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88521223348365) (lf 113262784528408) (lf 134148203872304) (lf 88521223348365)) (node (lf 1564847) (lf 113260167282716) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 105012756152332) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 118754235899992) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 945837291111645204) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 107214598045750) (lf 1062952873401057340) (lf 88859811120685952419553314)) (node (lf 61028197556295) (lf 12214337590) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177963) (lf 860285396503117862) (lf 16175177963) (lf 16175177963))) (node (node (lf 702640716170477700) (lf 3293515) (lf 972867685371543588) (lf 702640716170477700)) (node (lf 62125695688745) (lf 7600761199080276983824) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 9297996782744185028662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329300565) (lf 1098983324385181746) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5838675991) (lf 3228021) (lf 972870983906623530) (lf 5838675991)) (node (lf 66524279021593) (lf 1135002771930857496) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767837) (lf 8265123242996786741326) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 1098987168514752575) (lf 16980599003) (lf 16980599003))) (node (node (lf 270351) (lf 819744752848519196) (lf 9002857882564526833714) (lf 270351)) (node (lf 5704818693) (lf 8264979100320919928860) (lf 5704818693) (lf 5704818693)) (node (lf 7852597349) (lf 105012756545548) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 134148204068927) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9666409167489918418951) (lf 3260715) (lf 7453367392674450538516) (lf 9666409167489918418951)) (node (lf 31338833174565) (lf 1080971125435793466) (lf 7969939303522319876164) (lf 31338833174565)) (node (lf 62128917192783) (lf 688192) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943791) (lf 860285396771553322) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 3391829) (lf 909817290051633188) (lf 13892968591)) (node (lf 12282388627) (lf 9297942718657935556624) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 8855419040162426601526) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 129755190755384) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573028833030774804) (lf 3441021) (lf 5369167920) (lf 10330573028833030774804)) (node (lf 94905178124557991190806554) (lf 963883575726948376) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232520860) (lf 1117012562409111636) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329235005) (lf 115455096930384) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 783718705078321192) (lf 1062952873400696888) (lf 1269903)) (node (lf 1035945575395639430) (lf 9150566931048665137180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 882786897200971796) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 76971183046668) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11275468934) (lf 3359031) (lf 972858889278717972) (lf 11275468934)) (node (lf 10994736881380318601250) (lf 123158389325908) (lf 9002956972751445442630) (lf 10994736881380318601250)) (node (lf 133605361377491) (lf 16107044948) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991730552880) (lf 1098983323848310826) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3422740499) (lf 3293533) (lf 972868784883105830) (lf 3422740499)) (node (lf 12684927125) (lf 9298140877041540218896) (lf 12684927125) (lf 12684927125)) (node (lf 66526963769369) (lf 9298167921729048674362) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577650871) (lf 891820491177246788) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 927848735286345744) (lf 972885277557686320) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 1008926169741606936) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471083827036192) (lf 9298276025712291807322) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 141304224653501) (lf 134155384815696) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509830169) (lf 548928) (lf 118753162035256) (lf 6509830169)) (node (lf 1663051) (lf 6715398561528040243240) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 1098959680724262932) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 1062926485121794060) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 6936714443421567451156) (lf 155653)) (node (lf 15100813469) (lf 1597524) (lf 972892974139195448) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 9297978760649094119464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 860285396368900132) (lf 1925227) (lf 1925227))) (node (node (lf 5033271307) (lf 3277113) (lf 7969939277134040809492) (lf 5033271307)) (node (lf 129205167055019) (lf 1008923975214694486) (lf 111057654382666) (lf 129205167055019)) (node (lf 1089988771729391762) (lf 131955757547606) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140753663541484) (lf 107764957872176) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403094675) (lf 3440993) (lf 91264834273318) (lf 10403094675)) (node (lf 134153036513444) (lf 85766202163224) (lf 134153036513444) (lf 134153036513444)) (node (lf 136354476007638) (lf 1080977167783411776) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528306077785) (lf 107758515519556) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 51129237020685) (lf 1080971122617221136) (lf 972886377069330480) (lf 51129237020685)) (node (lf 16980091067) (lf 1117015860944044056) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191840) (lf 12818571320) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 139104127525053) (lf 990907373118521426) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597575) (lf 3490073) (lf 990873288056373268) (lf 1597575)) (node (lf 1315106069256880132) (lf 16913031292) (lf 7969885255928744820796) (lf 1315106069256880132)) (node (lf 15906414733) (lf 102266258800686) (lf 15906414733) (lf 15906414733)) (node (lf 9224444023324234301610) (lf 972867685841567780) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1206973497100812292) (lf 3227973) (lf 90163711967268) (lf 1206973497100812292)) (node (lf 91277957943849737030778894) (lf 1135030262339436640) (lf 129749620686928) (lf 91277957943849737030778894)) (node (lf 64327403610181) (lf 8264961095818015064110) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 860290894866645042) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046451145187346) (lf 3285391) (lf 6936777505910978658346) (lf 10182981046451145187346)) (node (lf 1107989974220062870) (lf 524312) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029675162) (lf 963883575726997582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754200477912) (lf 108864469598278) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 121506572181645) (lf 123158389325848) (lf 990910671452045360) (lf 121506572181645)) (node (lf 96718788228421268288176160) (lf 131951865233436) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990887) (lf 891789698409218060) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 1098997064119607384) (lf 909407) (lf 909407)))) (node (node (node (lf 1613957) (lf 3309861) (lf 1098959680723943444) (lf 1613957)) (node (lf 127005338443943) (lf 1080963977066709046) (lf 8117459212916736180292) (lf 127005338443943)) (node (lf 113813078204559) (lf 131953610063926) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 891817740720455718) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301739535) (lf 3457359) (lf 846766896878944292) (lf 5301739535)) (node (lf 62126769446953) (lf 95667175669776) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 1116992771199598646) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936103172250566740) (lf 6375997496) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429642887) (lf 3252619) (lf 97860293378096) (lf 14429642887)) (node (lf 33539064487979) (lf 1080963973643681816) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861148) (lf 9150593980134220103758) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 945866978798223434) (lf 16846250171) (lf 16846250171))) (node (node (lf 188431) (lf 927848736091652124) (lf 1098976173398556722) (lf 188431)) (node (lf 5839118407) (lf 8043708243428550230044) (lf 5839118407) (lf 5839118407)) (node (lf 7315693605) (lf 1098955282677751820) (lf 7315693605) (lf 7315693605)) (node (lf 9445859000902036996286) (lf 1099008059235991647) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 882786897804951572) (lf 11208351879)) (node (lf 31339370061861) (lf 113260637093966) (lf 9003002007648207601732) (lf 31339370061861)) (node (lf 7583965201) (lf 16643981376) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 882798991828877354) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512728588) (lf 3473751) (lf 1062939679261327396) (lf 10035389081661512728588)) (node (lf 102816619585683) (lf 7896134284241535614992) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120901719) (lf 102260219052090) (lf 8120901719) (lf 8120901719)) (node (lf 7986798679) (lf 1004410481660166204) (lf 7986798679) (lf 7986798679))) (node (node (lf 6107144219) (lf 3408255) (lf 129749620293680) (lf 6107144219)) (node (lf 102816351084699) (lf 1135020364117164056) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 8265123247394833252438) (lf 778319) (lf 778319)) (node (lf 114852675792889672121417788) (lf 120959097602128) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 1134999476013858856) (lf 990899676335603768) (lf 1826967)) (node (lf 5973352519) (lf 100066832859176) (lf 5973352519) (lf 5973352519)) (node (lf 6912794663) (lf 105013293219860) (lf 6912794663) (lf 6912794663)) (node (lf 17249018081) (lf 972854491232010252) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 548871) (lf 3440913) (lf 9002749779680795328532) (lf 548871)) (node (lf 319523) (lf 14631329882) (lf 118754235842616) (lf 319523)) (node (lf 15772377291) (lf 1080956277062369320) (lf 15772377291) (lf 15772377291)) (node (lf 7315742763) (lf 846766896274964516) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3506491) (lf 8117540251321749930004) (lf 9597722763)) (node (lf 1053944578863022218) (lf 1117010366271782998) (lf 9003002010946742485066) (lf 1053944578863022218)) (node (lf 48933972369477) (lf 131956025983066) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913395) (lf 5369225264) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 3539297) (lf 1098969576328593446) (lf 14161207443)) (node (lf 1499191) (lf 1116978477548142616) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 123151745450048) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943320) (lf 972885278027612228) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127663781805736280076) (lf 1335320) (lf 972888576092618800) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 756690503600504860) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 12818645087) (lf 876645) (lf 876645)) (node (lf 9445872513899808129212) (lf 1062964973599031378) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597587) (lf 3490077) (lf 7748434233061047418900) (lf 1597587)) (node (lf 1368103) (lf 963877534318641198) (lf 990895278289190972) (lf 1368103)) (node (lf 129755929673868) (lf 117659421818926) (lf 129755929673868) (lf 129755929673868)) (node (lf 13429788193594314408036) (lf 90166933577764) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720907) (lf 3162439) (lf 90165322580004) (lf 86321394720907)) (node (lf 855780147877691534) (lf 702640708586242064) (lf 9002984000946279481426) (lf 855780147877691534)) (node (lf 51132995510293) (lf 1116988373153087534) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315699) (lf 105015306485810) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 3457393) (lf 972870983906426922) (lf 10537312403)) (node (lf 66524816023607) (lf 14630469656) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 1117005965339295822) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615723) (lf 990900776048754758) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117288054694580748428) (lf 138551552344088) (lf 120953259130928) (lf 8117288054694580748428)) (node (lf 614467) (lf 9297942725255005323292) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 76972189941772) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 1062970471157170268) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074183301) (lf 3227943) (lf 846758099175309332) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 927848738104918074) (lf 8117477227315245695044) (lf 6715398561535624495238)) (node (lf 999912930287337614) (lf 113262180548666) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 945860936248999974) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3293521) (lf 882795692287361060) (lf 9731956871)) (node (lf 11216124826914795094032) (lf 113259361976336) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8191327264458147414166) (lf 8855364996966898057270) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028069) (lf 118760074313784) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 48929945346069) (lf 3506553) (lf 97863514603568) (lf 48929945346069)) (node (lf 32439015923739) (lf 113254932676632) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 9298276019115222040654) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084845) (lf 990902975072010314) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614215221262) (lf 1008895937198424092) (lf 9003001997752602951730) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 981870486714220572) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 860280997248581652) (lf 16443613413) (lf 16443613413)) (node (lf 8658067553) (lf 666609716033650700) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3309873) (lf 8117459186528457113620) (lf 13356032135)) (node (lf 10920940896786848227364) (lf 981897981551394894) (lf 9002920943954426413126) (lf 10920940896786848227364)) (node (lf 50033618231379) (lf 123159127523406) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695729) (lf 945860936517435434) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10805715085) (lf 3391835) (lf 1062939679261524004) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 981863889644453904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769429) (lf 981886979388637242) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 972882535489667132) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550643867) (lf 123158389325859) (lf 972880879511109680) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 131948912214040) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 9150593984532266614870) (lf 1827023) (lf 1827023)) (node (lf 139105067180253) (lf 6980100176) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1318945) (lf 13087653934) (lf 108857020432440) (lf 1318945)) (node (lf 7047094341) (lf 11274977320) (lf 7047094341) (lf 7047094341)) (node (lf 16577781927) (lf 1004418175557320724) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 882782498147827724) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 765693305882492948) (lf 1106053)) (node (lf 1368227) (lf 15033983072) (lf 1098999263142838328) (lf 1368227)) (node (lf 14832722117) (lf 8855364989270316662824) (lf 14832722117) (lf 14832722117)) (node (lf 16040960235) (lf 891802892548751396) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3375425) (lf 1098959680724336660) (lf 11476787339)) (node (lf 61026184060971) (lf 1008926176385433690) (lf 1098993765584617552) (lf 61026184060971)) (node (lf 64327672045651) (lf 136354475212896) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896947) (lf 118760074313776) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 1098969576328790054) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 927833887449874456) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961290) (lf 1008926169741606976) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643749955258445145505848) (lf 107759119622212) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386186389) (lf 102265520603160) (lf 120952453726256) (lf 103914386186389)) (node (lf 516143) (lf 100066027552796) (lf 516143) (lf 516143)) (node (lf 942187) (lf 860280996711710732) (lf 942187) (lf 942187)) (node (lf 1056887) (lf 990910678095855704) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 891794094777892884) (lf 2483134469)) (node (lf 56628540203047) (lf 1135014320159031342) (lf 9002956967253887303740) (lf 56628540203047)) (node (lf 1695823) (lf 136351119769646) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517284) (lf 1098968476817285156) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731940485) (lf 3195211) (lf 9002812838871671652388) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 1008885487810838544) (lf 1098997064119681112) (lf 8781505959233624260750)) (node (lf 102762974726248130400632852) (lf 837769590544482358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 972875382422962226) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677910035) (lf 3539315) (lf 8707746001783609655338) (lf 1677910035)) (node (lf 35737953443865) (lf 16912449560) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398294557) (lf 8855401038958056620110) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 122608834904134) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615890572) (lf 10469531676) (lf 134148204068912) (lf 8117414157133615890572)) (node (lf 1663171) (lf 9150404801462079504412) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 972854491702034444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056431) (lf 129755190755432) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617368583) (lf 3162411) (lf 8707709960891962720276) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 1008908582051905594) (lf 107759119499332) (lf 8486322024707295297670)) (node (lf 6510223439) (lf 136351925076026) (lf 6510223439) (lf 6510223439)) (node (lf 16175194319) (lf 1062954526560845862) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3277139) (lf 9002893903664964468772) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 131951059927056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777753) (lf 1080963973643927606) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863588) (lf 120952655151160) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84628054252200188107210772) (lf 3375485) (lf 107756703383600) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665770) (lf 136347495432216) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101304989) (lf 1117010363385823316) (lf 15101304989) (lf 15101304989)) (node (lf 70926889558125) (lf 1062960569982378058) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564833) (lf 11275624488) (lf 972880879511109688) (lf 1564833)) (node (lf 1035945575865442498) (lf 8043744272225569259548) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547813) (lf 105013293023252) (lf 16443547813) (lf 16443547813)) (node (lf 8658034753) (lf 76969572433932) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9664774276) (lf 3277107) (lf 7748542319452104507412) (lf 9664774276)) (node (lf 32438747488267) (lf 117660831105108) (lf 1062958370958999622) (lf 32438747488267)) (node (lf 102158438002440724053245970) (lf 14362001492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111225898279995991999184944) (lf 105014769811498) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1812111379) (lf 3178845) (lf 846767993437683750) (lf 1812111379)) (node (lf 12013838485) (lf 8043744265628499492880) (lf 12013838485) (lf 12013838485)) (node (lf 66526426865689) (lf 8043744288718243676218) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577880247) (lf 103361073111100) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 878297594512916496) (lf 891820483057057840) (lf 12550627467)) (node (lf 1548349) (lf 1008923970718318616) (lf 1548349) (lf 1548349)) (node (lf 106389051217826615441096736) (lf 9298167939321234718810) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 141304224719069) (lf 134148203872319) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830173) (lf 13087752250) (lf 972888576092618808) (lf 6509830173)) (node (lf 1477237858288320580) (lf 131952670539816) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 7047274537) (lf 81370840555540) (lf 7047274537) (lf 7047274537)) (node (lf 3260675) (lf 972854491232206860) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 882786895388868628) (lf 1597573)) (node (lf 1315073083908046852) (lf 16107724912) (lf 882808886426894396) (lf 1315073083908046852)) (node (lf 14832722061) (lf 8855446054063609479208) (lf 14832722061) (lf 14832722061)) (node (lf 16040943787) (lf 90166329475108) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3506497) (lf 6936723459416915230756) (lf 13624500363)) (node (lf 61026049810471) (lf 1135026965952036954) (lf 1098997064119550032) (lf 61026049810471)) (node (lf 64327135158293) (lf 138555109113976) (lf 64327135158293) (lf 64327135158293)) (node (lf 111830139851395719213236274) (lf 129749620613168) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15944596496389) (lf 3178861) (lf 882798990016774186) (lf 15944596496389)) (node (lf 93696104730988573316399126) (lf 1134999473395925016) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003542139091) (lf 1080987063388209216) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284696) (lf 1098986074036666436) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 103914654638229) (lf 13086916632) (lf 972892974139195440) (lf 103914654638229)) (node (lf 35738222010417) (lf 10469670940) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990885) (lf 860290892316508172) (lf 1990885) (lf 1990885)) (node (lf 1007727) (lf 122610042863704) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 972858889278521364) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 927848737836482614) (lf 9003074060844199149628) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465414) (lf 113261912113206) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484331) (lf 105014500982822) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 3342667) (lf 90166933258276) (lf 1171471)) (node (lf 35737416622097) (lf 8264843985735028801552) (lf 35737416622097) (lf 35737416622097)) (node (lf 103367511432038939215052822) (lf 927841584031465526) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250681444) (lf 105015977410616) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838921751) (lf 3277173) (lf 93465468338218) (lf 5838921751)) (node (lf 11511308769138242404392) (lf 100059853537304) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725987057693) (lf 8855419053356566134862) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 1098987168514957382) (lf 16980598971) (lf 16980598971))) (node (node (lf 778273) (lf 878301993364799516) (lf 9002893911361545863218) (lf 778273)) (node (lf 11953940565910645915652) (lf 85767544635420) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 76972794044428) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 134153237332072) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1171591) (lf 3309867) (lf 882786896194338836) (lf 1171591)) (node (lf 57727112241189) (lf 1135014320964337722) (lf 8117513256112264724548) (lf 57727112241189)) (node (lf 53331750412305) (lf 14362001472) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 105014769418282) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3424597) (lf 945846087204864036) (lf 1187857)) (node (lf 16308953267) (lf 927820693310537744) (lf 16308953267) (lf 16308953267)) (node (lf 48934106603545) (lf 9150566945342316298294) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147479) (lf 129749620613176) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 3506557) (lf 115454224302128) (lf 1269787)) (node (lf 103916399648939) (lf 981897974504865816) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 1135026961187029076) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 122609640030288) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 92369916002344) (lf 891820483057057848) (lf 1564827)) (node (lf 8486466157489704943750) (lf 9298140883638609985564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 1004410478975811604) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 972854491231944716) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11275468932) (lf 3424567) (lf 990873288056635412) (lf 11275468932)) (node (lf 10994736874783047434250) (lf 131954482479188) (lf 972886378143219782) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 16643981396) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279994892218925104) (lf 105015306240048) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 3422773267) (lf 3342685) (lf 91266444820518) (lf 3422773267)) (node (lf 16443220133) (lf 8855446040869469945872) (lf 16443220133) (lf 16443220133)) (node (lf 8120901657) (lf 113255335444544) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 891820484734795844) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 107212048072720) (lf 990899676335603760) (lf 1286173)) (node (lf 68723839311901) (lf 1080983764853276696) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345474265) (lf 9150666047623862812768) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304224522429) (lf 972892981051457618) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 4362346513) (lf 1597504) (lf 120952453726264) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 819747495453573160) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66528037642281) (lf 1099000914557960212) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326211) (lf 1098955282677628940) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 7231862348601457147924) (lf 286725)) (node (lf 15100813457) (lf 14362632278) (lf 990907372917112888) (lf 15100813457)) (node (lf 14698537163) (lf 837761893963087912) (lf 14698537163) (lf 14698537163)) (node (lf 7449976939) (lf 105014366765092) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 3359035) (lf 8117513229723985657876) (lf 2885804043)) (node (lf 837765199679471754) (lf 1008923977362178134) (lf 1062960569982255178) (lf 837765199679471754)) (node (lf 1089990970752647314) (lf 136353804124246) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17181843694) (lf 107758515421232) (lf 17181843694) (lf 17181843694))) (node (node (lf 12013707411) (lf 3473761) (lf 972868784883171366) (lf 12013707411)) (node (lf 134153036513428) (lf 85767544340504) (lf 134153036513428) (lf 134153036513428)) (node (lf 16644776150) (lf 1117005965339246656) (lf 16644776150) (lf 16644776150)) (node (lf 66528306077753) (lf 122608700489796) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51131384569877) (lf 1135014318145765392) (lf 108858631045168) (lf 51131384569877)) (node (lf 139100906021021) (lf 1117024657037197336) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564941984) (lf 107764958093380) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131228) (lf 115461539561554) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1204363) (lf 3522841) (lf 81370840170516) (lf 1204363)) (node (lf 11342749829) (lf 878301994572759086) (lf 891816087292264508) (lf 11342749829)) (node (lf 15906611341) (lf 11677466670) (lf 15906611341) (lf 15906611341)) (node (lf 1941613) (lf 990896932388569124) (lf 1941613) (lf 1941613))) (node (node (lf 1206980094371930122) (lf 3260741) (lf 846766893926055972) (lf 1206980094371930122)) (node (lf 96218744414351) (lf 1135030264486920288) (lf 134148204068944) (lf 96218744414351)) (node (lf 48933972254741) (lf 9150404811357684154414) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 882810542271004722) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981044251920580612) (lf 3375473) (lf 9002812842170206535722) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 13825064984) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 981897974504915022) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754200461528) (lf 108858027147334) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 121508719730837) (lf 131952334995480) (lf 118754235842608) (lf 121508719730837)) (node (lf 96718788228421268019740704) (lf 136349911810076) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892547) (lf 909832137485139980) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 120959097700444) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000375941) (lf 3326245) (lf 7231970434992514236436) (lf 10000375941)) (node (lf 100616656707719) (lf 1135007172595253302) (lf 891820485338775620) (lf 100616656707719)) (node (lf 131405532717199) (lf 136351656640566) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416036) (lf 909832139229970470) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154239499) (lf 3490127) (lf 8707709969688055742500) (lf 3154239499)) (node (lf 62125695639569) (lf 100065222246416) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441649815) (lf 1135007169977516086) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028083) (lf 115461539381304) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 3375481) (lf 846774590507466800) (lf 14429905047)) (node (lf 67624059232307) (lf 1116992771199516696) (lf 67624059232307) (lf 67624059232307)) (node (lf 15101305051) (lf 9298167932724164952142) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 972888583004946506) (lf 16846119099) (lf 16846119099))) (node (node (lf 516119) (lf 107212853379100) (lf 8707809056576439468082) (lf 516119)) (node (lf 6912860231) (lf 8265069172313467502620) (lf 6912860231) (lf 6912860231)) (node (lf 7852564549) (lf 860277698713649172) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 666609714423037964) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3178801) (lf 9002893894868871446548) (lf 13355835527)) (node (lf 57727649128485) (lf 113262784577614) (lf 1062957271447568452) (lf 57727649128485)) (node (lf 62128917192721) (lf 16912449600) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 891817740988891178) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035389090458612408334) (lf 3490135) (lf 1098968476817162276) (lf 10035389090458612408334)) (node (lf 133603213631667) (lf 8043708236831480463376) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973401625) (lf 1008908577555349562) (lf 5973401625) (lf 5973401625)) (node (lf 7986667575) (lf 103360469008444) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 3441023) (lf 134148203675696) (lf 6107389979)) (node (lf 138001260109995) (lf 117653516222488) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 8855419057754612645974) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 120952655151184) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564815) (lf 11677319203) (lf 107759119401016) (lf 1564815)) (node (lf 7047094343) (lf 102265856147496) (lf 7047094343) (lf 7047094343)) (node (lf 16040911047) (lf 81370236452884) (lf 16040911047) (lf 16040911047)) (node (lf 17248952545) (lf 76972793724940) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155659) (lf 3457297) (lf 747678905762365460) (lf 155659)) (node (lf 352291) (lf 15033172003) (lf 1062968266563715128) (lf 352291)) (node (lf 14698504331) (lf 1116985074618204200) (lf 14698504331) (lf 14698504331)) (node (lf 8255266891) (lf 882810541331480612) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403029131) (lf 3522875) (lf 9002983966861419020308) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 1117010368419266646) (lf 990907372917112912) (lf 8633913991695749628042)) (node (lf 64327403610195) (lf 136354072559706) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255348851) (lf 12818448432) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013756563) (lf 3162467) (lf 882796791798988838) (lf 12013756563)) (node (lf 31339772796967) (lf 11274616856) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 136347495596096) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 1004421477313478724) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663780156267462668) (lf 548888) (lf 111057654333488) (lf 85837127663780156267462668)) (node (lf 532543) (lf 8043537106642709839900) (lf 532543) (lf 532543)) (node (lf 942181) (lf 860268902083624972) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 1062964968028889170) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 8707664924895688933396) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 981891932828155950) (lf 103361072988220) (lf 30239724216359)) (node (lf 129757137682572) (lf 119858445107246) (lf 129757137682572) (lf 129757137682572)) (node (lf 13429788193594314408036) (lf 1062954526426628132) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940491) (lf 3424585) (lf 972867685371478052) (lf 9731940491)) (node (lf 1071961176664260774) (lf 9663873040) (lf 9003002015344788996178) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 8855364992568851546158) (lf 64327672045589) (lf 64327672045589)) (node (lf 16309182643) (lf 97862910869554) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 3482023) (lf 93465468141610) (lf 10537312389)) (node (lf 31339772715033) (lf 15033171992) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057755) (lf 1135020364117213262) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615707) (lf 1004423676470984774) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615939732) (lf 756694358065217564) (lf 1062970465587003440) (lf 8117414157133615939732)) (node (lf 680003) (lf 6863008536317934354460) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 945860934504169484) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 1062970465587028060) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3260711) (lf 7969840197942238478356) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 963877535123947578) (lf 9002920942854914785348) (lf 8486322024707362447522)) (node (lf 1071978770998050958) (lf 12482936890) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449731119) (lf 972882534013272102) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 3162451) (lf 7748515306650433257508) (lf 11745239183)) (node (lf 1466419) (lf 9664364560) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 9150512902146787754038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980582645) (lf 118753631862840) (lf 16980582645) (lf 16980582645))) (node (node (lf 31338296188949) (lf 3539321) (lf 1062947375842476080) (lf 31338296188949)) (node (lf 67623924949035) (lf 119852807749656) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 981902372551442516) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084797) (lf 111063493050442) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319067) (lf 1008913529384468508) (lf 1062947375842918450) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 1008892084881096732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 105013292957716) (lf 15906676933) (lf 15906676933)) (node (lf 8658067521) (lf 7969660049559096819724) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11342585991) (lf 3162419) (lf 891794097059708948) (lf 11342585991)) (node (lf 11342766245) (lf 1008919579315667022) (lf 945864778902536262) (lf 11342766245)) (node (lf 50033618214931) (lf 131955220676686) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722499121) (lf 972882534281707562) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87970662170764) (lf 3473755) (lf 9003074047650059616292) (lf 87970662170764)) (node (lf 12685041829) (lf 1008885487811330064) (lf 12685041829) (lf 12685041829)) (node (lf 53332287332377) (lf 1008908577555513402) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130775) (lf 990896933999181884) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 878287698908119056) (lf 990895278289027120) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 136347495596056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 9298167937122211463254) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 14966128720) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2214830105) (lf 12215148598) (lf 972886377069330488) (lf 2214830105)) (node (lf 7047159877) (lf 117659019165736) (lf 7047159877) (lf 7047159877)) (node (lf 15503777959) (lf 972882532805312532) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 891789697402585100) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 9002776801278559600660) (lf 1138821)) (node (lf 1400995) (lf 16107044899) (lf 129749620686904) (lf 1400995)) (node (lf 15906463941) (lf 981877083783987240) (lf 15906463941) (lf 15906463941)) (node (lf 16846266603) (lf 909832139095752740) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3408193) (lf 9003074038853966594068) (lf 13624270987)) (node (lf 26941189316623) (lf 1080983764853276707) (lf 990910671452045392) (lf 26941189316623)) (node (lf 51132995624981) (lf 138553498501216) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255332435) (lf 120959097602096) (lf 8255332435) (lf 8255332435))) (node (node (lf 1220629) (lf 3178857) (lf 972868785957175334) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 1008898681950502936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961242) (lf 1080983764853276736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955257345633878072) (lf 122608700686404) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506572230805) (lf 13086752792) (lf 6979977264) (lf 121506572230805)) (node (lf 1564859) (lf 102265050841116) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 105012756086796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056879) (lf 990910671653404760) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 909808493555810324) (lf 4630618117)) (node (lf 56628003266567) (lf 837769597188259894) (lf 8117540273311982485564) (lf 56628003266567)) (node (lf 44535523139655) (lf 138550143057966) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441600868452) (lf 860280998456541222) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537279629) (lf 3244363) (lf 846766893926121508) (lf 10537279629)) (node (lf 35737416622121) (lf 85771570872336) (lf 1062970465587101788) (lf 35737416622121)) (node (lf 1761367) (lf 8855274924974350483510) (lf 1761367) (lf 1761367)) (node (lf 68727597867109) (lf 990896933328093234) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677910023) (lf 3178869) (lf 891806190077001770) (lf 1677910023)) (node (lf 66524816023593) (lf 819750793317302296) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 9150548944137946316878) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 1062958376529264710) (lf 16980599027) (lf 16980599027))) (node (node (lf 270363) (lf 13087506460) (lf 972875381952938034) (lf 270363)) (node (lf 1728707) (lf 9297978754052024352796) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 990896930777956364) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 129749620686943) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617434119) (lf 3195179) (lf 9002857866071852417044) (lf 2617434119)) (node (lf 1384489) (lf 1008913531397734458) (lf 1062957271447371844) (lf 1384489)) (node (lf 7583965263) (lf 138550948364346) (lf 7583965263) (lf 7583965263)) (node (lf 16175194287) (lf 1098983323579875366) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3293523) (lf 891802891542118436) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 136349106503696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287348821) (lf 1116992771199762486) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 12818645048) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 3391869) (lf 108856349229104) (lf 10330573028832560988180)) (node (lf 94905178124558541550665754) (lf 138546787123224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 1008926169741606996) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366109) (lf 1098989367538212938) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 11274838056) (lf 990895278289027128) (lf 1826977)) (node (lf 963883583311200390) (lf 8265123215508996046876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369543845) (lf 860290892853379092) (lf 15369543845) (lf 15369543845)) (node (lf 8657969249) (lf 846753699786522636) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 92368641507460) (lf 3309875) (lf 9002920916466635718676) (lf 92368641507460)) (node (lf 58827831894059) (lf 119859854393428) (lf 1098987168514834502) (lf 58827831894059)) (node (lf 102158438020455122562727954) (lf 14630469716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111225344864161882050265136) (lf 93465468461098) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 3422724115) (lf 3244381) (lf 882796790993518630) (lf 3422724115)) (node (lf 16443138213) (lf 8265123208911926280208) (lf 16443138213) (lf 16443138213)) (node (lf 8120967257) (lf 8855419042361449857082) (lf 8120967257) (lf 8120967257)) (node (lf 16577781975) (lf 1062954528037240892) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 878301992559493136) (lf 107757508788272) (lf 14698111115)) (node (lf 35738222026781) (lf 1080981565829988376) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 9150666044325327929434) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304224719037) (lf 134153237332048) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214797329) (lf 524323) (lf 111057654333496) (lf 2214797329)) (node (lf 1477237858288402502) (lf 136350717116456) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 7584161893) (lf 122605479460884) (lf 7584161893) (lf 7584161893)) (node (lf 3285391) (lf 990868890010124300) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 81369229557780) (lf 1138823)) (node (lf 1315106069458231330) (lf 16644333688) (lf 882808888037507132) (lf 1315106069458231330)) (node (lf 15906463885) (lf 9150593959243499175976) (lf 15906463885) (lf 15906463885)) (node (lf 16846250187) (lf 945860936114782244) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7969741127546529169444) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 1080987066810892384) (lf 120953259130960) (lf 91277957943850287122169894)) (node (lf 51133264076869) (lf 6863008546213539004462) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577896691) (lf 134153237332016) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190542357) (lf 3244397) (lf 93463857463338) (lf 46731190542357)) (node (lf 855784546461073558) (lf 11677319192) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138003542139083) (lf 1117015860944044096) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754200477940) (lf 1098986069003329604) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121506840682645) (lf 117658683621400) (lf 990907372917112880) (lf 121506840682645)) (node (lf 96716463925156082222497824) (lf 117658213859356) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876163) (lf 882810539720867852) (lf 1876163) (lf 1876163)) (node (lf 1007711) (lf 1062968272133914712) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1155205) (lf 3195173) (lf 990873288056438804) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 107214598209590) (lf 891820483728162884) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 12214501430) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091621) (lf 860290894061338662) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973579) (lf 3359055) (lf 1062939679261130788) (lf 1140973579)) (node (lf 62126769446959) (lf 92368640737296) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748167) (lf 100061195796534) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250681428) (lf 107764957872184) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12282159251) (lf 3309941) (lf 1062942977796210730) (lf 12282159251)) (node (lf 11511308765289750265880) (lf 927841584031383576) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556701) (lf 9150566958536455831630) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315739) (lf 111063492853834) (lf 16846315739) (lf 16846315739))) (node (node (lf 221207) (lf 878304192388087836) (lf 9002902918560800620594) (lf 221207)) (node (lf 15369543813) (lf 1008892084880932892) (lf 15369543813) (lf 15369543813)) (node (lf 7047258149) (lf 1062954524816015372) (lf 7047258149) (lf 7047258149)) (node (lf 2023615) (lf 134148204068959) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1237127) (lf 3326251) (lf 7748515297854340235284) (lf 1237127)) (node (lf 31339370061863) (lf 131952334995520) (lf 9002956971651933814852) (lf 31339370061863)) (node (lf 62127843434513) (lf 14630469696) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 860290894329774122) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175854093) (lf 3359063) (lf 972867685371740196) (lf 26939175854093)) (node (lf 12550824083) (lf 981863889644290064) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 8855446061760190873654) (lf 6510288983) (lf 6510288983)) (node (lf 8121147447) (lf 134153237332024) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378259) (lf 3539325) (lf 118753161838640) (lf 1946378259)) (node (lf 138001394393267) (lf 1008919572671741976) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 1080987063388209236) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419804) (lf 118760074313808) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 107213658521640) (lf 107757508788280) (lf 1826971)) (node (lf 5436399685) (lf 8855446047466539712540) (lf 5436399685) (lf 5436399685)) (node (lf 7047274535) (lf 891794096455729172) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 990868890009862156) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1138699) (lf 3506487) (lf 81370840432660) (lf 1138699)) (node (lf 10994736881380117200906) (lf 136352529055828) (lf 9002983994349209714758) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 16912449620) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541484) (lf 12818251824) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570256915) (lf 3318163) (lf 6936777503711955402790) (lf 5570256915)) (node (lf 16443220117) (lf 9298167898639304491024) (lf 16443220117) (lf 16443220117)) (node (lf 136904298930391) (lf 963883575726948416) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393833) (lf 909834889686761540) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944730714125) (lf 963877532305375248) (lf 107759119401008) (lf 15944730714125)) (node (lf 1423205656064114716) (lf 1117012562409111576) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 123709890961569) (lf 9298240000213807661152) (lf 123709890961569) (lf 123709890961569)) (node (lf 139104664527069) (lf 972892974609006674) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509830161) (lf 13825761358) (lf 6979977272) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 7600878305864728363048) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584161833) (lf 860278799299035172) (lf 7584161833) (lf 7584161833)) (node (lf 3424519) (lf 8117540246923703418892) (lf 3424519) (lf 3424519)))))) (node (node (node (node (node (lf 548869) (lf 3326221) (lf 738671708118220820) (lf 548869)) (node (lf 123156108116112) (lf 14362894422) (lf 1098993765584617528) (lf 123156108116112)) (node (lf 15772278987) (lf 9297996775047603634216) (lf 15772278987) (lf 15772278987)) (node (lf 8255283307) (lf 90166329278500) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033385995) (lf 3391803) (lf 8707809040083765051412) (lf 5033385995)) (node (lf 1053944579064422562) (lf 1080981569252753494) (lf 1098989367538090058) (lf 1053944579064422562)) (node (lf 8929206034056095482002) (lf 138552827412566) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17181843692) (lf 108864469516336) (lf 17181843692) (lf 17181843692))) (node (node (lf 14161191059) (lf 3490145) (lf 91266444886054) (lf 14161191059)) (node (lf 134152365310100) (lf 1008892084880637976) (lf 134152365310100) (lf 134152365310100)) (node (lf 136354476007638) (lf 1135020364117164096) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528305946681) (lf 945863680263340100) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51131384569869) (lf 107212852920344) (lf 1062958370958917680) (lf 51131384569869)) (node (lf 16980091037) (lf 92369446043676) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564909216) (lf 115461539487826) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 9445872513900345131196) (lf 115455701016658) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597579) (lf 3375389) (lf 1062930883168043028) (lf 1597579)) (node (lf 15369314469) (lf 927848737299611694) (lf 909830484191166524) (lf 15369314469)) (node (lf 129757137682628) (lf 113261375242286) (lf 129757137682628) (lf 129757137682628)) (node (lf 68727060930667) (lf 990882084351082532) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206980094170578948) (lf 3293509) (lf 882795691481890852) (lf 1206980094170578948)) (node (lf 131403384971431) (lf 1117024659922944112) (lf 1099008059235991632) (lf 131403384971431)) (node (lf 64327403610133) (lf 9297978763947629002798) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880243) (lf 882803389875388466) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 3408241) (lf 891806189405798442) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 688152) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 1008919572671791182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 122608834707526) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730829) (lf 136350381572120) (lf 1062968266563715120) (lf 121508719730829)) (node (lf 565315) (lf 138548935098396) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 909804096918732812) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 120953259155548) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074117765) (lf 3162407) (lf 7305757411287486660628) (lf 11074117765)) (node (lf 127005875314855) (lf 1135014320695902262) (lf 9002902928456405270596) (lf 127005875314855)) (node (lf 131405532684431) (lf 138550679928886) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 105014501179430) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3211601) (lf 9002857874867945439268) (lf 5301985295)) (node (lf 62126769446929) (lf 102264245534736) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211661586583) (lf 7896134305132256542774) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114419) (lf 115455096930360) (lf 16712114419) (lf 16712114419))) (node (node (lf 963870385950048390) (lf 3424633) (lf 97861903990832) (lf 963870385950048390)) (node (lf 33539064422427) (lf 1135007169977434136) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103322218715) (lf 9150666037728258162766) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298289549712696230074) (lf 972888576562495562) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778263) (lf 963877533110681628) (lf 9002956961756329164850) (lf 778263)) (node (lf 5302181895) (lf 8855364982673246896156) (lf 5302181895) (lf 5302181895)) (node (lf 7852564517) (lf 738671709124853780) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 6936642381429482881036) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208417415) (lf 3211569) (lf 891794095449096212) (lf 11208417415)) (node (lf 57728185999397) (lf 963883580894396494) (lf 1098986069003403332) (lf 57728185999397)) (node (lf 12396716473473078771728) (lf 13825114190) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 70926084186217) (lf 105014769614890) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035389090458612408332) (lf 3539287) (lf 9002956954059747770404) (lf 10035389090458612408332)) (node (lf 133602945163411) (lf 8265069165716397735952) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426882073) (lf 1116994970222854202) (lf 66526426882073) (lf 66526426882073)) (node (lf 113038991888536552793096246) (lf 945860937725395004) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10537361555) (lf 3506559) (lf 882808885621522480) (lf 10537361555)) (node (lf 138001260109979) (lf 119852807913496) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 9150566962934502342742) (lf 1827035) (lf 1827035)) (node (lf 139105067245789) (lf 122610311200848) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826959) (lf 11678277678) (lf 1062957271447273528) (lf 1826959)) (node (lf 7047159879) (lf 11274813480) (lf 7047159879) (lf 7047159879)) (node (lf 16040911015) (lf 122605479264276) (lf 16040911015) (lf 16040911015)) (node (lf 1157563659344281824) (lf 846753701128798220) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 286739) (lf 3490065) (lf 9002758786880050085908) (lf 286739)) (node (lf 417827) (lf 15033720928) (lf 1098997064119550008) (lf 417827)) (node (lf 129206509461643) (lf 1134999473396121640) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255266859) (lf 882795693293994020) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476770955) (lf 3277117) (lf 9003001981259928535060) (lf 11476770955)) (node (lf 1433647) (lf 1135024766928781398) (lf 115455700910160) (lf 1433647)) (node (lf 48933972369429) (lf 138553095848026) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 6375997488) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 3195235) (lf 891803991053746214) (lf 14161240211)) (node (lf 65424767508519) (lf 819747494782369816) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072694859) (lf 138546787287104) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 990899676537126980) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 1597464) (lf 115454224498736) (lf 85837127663781805736230924)) (node (lf 516155) (lf 9297915703657241051164) (lf 516155) (lf 516155)) (node (lf 876647) (lf 860277698176778252) (lf 876647) (lf 876647)) (node (lf 9445872510601273245884) (lf 1098993770618060882) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1089541) (lf 3359007) (lf 9002812830075578630164) (lf 1089541)) (node (lf 25841275035655) (lf 1008913530592428078) (lf 1062952873400860732) (lf 25841275035655)) (node (lf 1062970471896088716) (lf 123156980039726) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1639371844329750628) (lf 1062939679261450276) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10537246859) (lf 3457353) (lf 990882084149395492) (lf 10537246859)) (node (lf 1071961176664260750) (lf 79169132363792) (lf 9003002018643323879512) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 9150566940944269787182) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 945860937054306354) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771907383428) (lf 3506545) (lf 7969840210036866383914) (lf 85771907383428)) (node (lf 66524279136297) (lf 16107044888) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 8043744299713359953998) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 108864469794886) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939724) (lf 10469269532) (lf 1098999263142838320) (lf 8117414157133615939724)) (node (lf 1614019) (lf 819740898383806492) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 945832893937762316) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 1098999268176199772) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221798021) (lf 3309863) (lf 8117414150532183326740) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 981886984287633466) (lf 972885277557784644) (lf 8486285992611741450374)) (node (lf 1071978770998018190) (lf 123157785346106) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194347) (lf 990896932522786854) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3195219) (lf 882795693897973796) (lf 13892722831)) (node (lf 11289668611578869858322) (lf 119856431841296) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798002144061472918) (lf 981884780365381686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114405) (lf 122610042732600) (lf 16712114405) (lf 16712114405))) (node (node (lf 48932092846101) (lf 3187075) (lf 1098976173398310960) (lf 48932092846101)) (node (lf 67623924949019) (lf 123151745286168) (lf 67623924949019) (lf 67623924949019)) (node (lf 139103053766813) (lf 1008923970718318676) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732019293) (lf 111057654505546) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319063) (lf 1080971123422527516) (lf 1098976173398753330) (lf 1319063)) (node (lf 127008023109831) (lf 1116978477548601372) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 81370236190740) (lf 15906676901) (lf 15906676901)) (node (lf 8658034801) (lf 9002677717688710758412) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11342585989) (lf 3195187) (lf 9002902902068126203924) (lf 11342585989)) (node (lf 11342758052) (lf 1080977173353726030) (lf 972886377069412422) (lf 11342758052)) (node (lf 102158438020456222141603906) (lf 136353267253326) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129454063665) (lf 972870984376451114) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 3490139) (lf 6936741474914936373286) (lf 1204243)) (node (lf 12685041813) (lf 1080943082922999824) (lf 12685041813) (lf 12685041813)) (node (lf 8120901717) (lf 1116994970223018042) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 990895278490615868) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 10939924496) (lf 103361072824368) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 138546787287064) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800657) (lf 8855446081551400173658) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105067049149) (lf 129755190755408) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2214830097) (lf 13087719478) (lf 108858631045176) (lf 2214830097)) (node (lf 7047159889) (lf 119858042454056) (lf 7047159889) (lf 7047159889)) (node (lf 1108016365720617126) (lf 972858889748545556) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227907) (lf 909804095912099852) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 81367618945044) (lf 1204357)) (node (lf 1466531) (lf 16107462768) (lf 134148204068920) (lf 1466531)) (node (lf 13624713357) (lf 1134999473396285480) (lf 13624713357) (lf 13624713357)) (node (lf 15906726091) (lf 909817291058266148) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3440961) (lf 747687701318516772) (lf 11476885643)) (node (lf 61026184060967) (lf 1080983764853276739) (lf 118754235842640) (lf 61026184060967)) (node (lf 64327135158341) (lf 136355548954736) (lf 64327135158341) (lf 64327135158341)) (node (lf 8255332403) (lf 12818645040) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944596496403) (lf 3211625) (lf 93462246850602) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 1080956277062172696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 1117012562409111616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554777) (lf 1062957277017636932) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 103914386186381) (lf 113260637044760) (lf 129749620490288) (lf 103914386186381)) (node (lf 1564855) (lf 10469507100) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 860285394758287372) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 118760074444888) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 81369229623316) (lf 2483200005)) (node (lf 56628540137479) (lf 100066497396790) (lf 990895279094595644) (lf 56628540137479)) (node (lf 61028331806795) (lf 102266795671606) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091627) (lf 105014500917286) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537246853) (lf 3260747) (lf 90165322645540) (lf 10537246853)) (node (lf 26941189333009) (lf 702640711002193936) (lf 1099008059235991656) (lf 26941189333009)) (node (lf 103366625961301253300994070) (lf 9150422830154240180278) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867093) (lf 97863514972210) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691192343) (lf 3195253) (lf 8707755008982864412714) (lf 3691192343)) (node (lf 66524816023577) (lf 95661806960664) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057749) (lf 9298122896727891165262) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 1062958370959122502) (lf 16980599019) (lf 16980599019))) (node (node (lf 270359) (lf 878297595318222876) (lf 1098976173398360114) (lf 270359)) (node (lf 1613893) (lf 837755298235498524) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 990868890211549196) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 129757338239080) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3244331) (lf 7305793440084505690132) (lf 4765048839)) (node (lf 26940786663461) (lf 1080966176089964602) (lf 1098986069003206724) (lf 26940786663461)) (node (lf 5436465169) (lf 13825065024) (lf 5436465169) (lf 5436465169)) (node (lf 16040943823) (lf 105014769352746) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3342675) (lf 891802893152731172) (lf 13892706439)) (node (lf 12550856883) (lf 138548129792016) (lf 12550856883) (lf 12550856883)) (node (lf 5973401685) (lf 1135007169977679926) (lf 5973401685) (lf 5973401685)) (node (lf 8121147507) (lf 6980100152) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330573028833030774806) (lf 3416479) (lf 111055640920112) (lf 10330573028833030774806)) (node (lf 94905178124558541550600218) (lf 113255335444504) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353181) (lf 1080983764853276756) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 115461539381328) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 13087604776) (lf 103361072824376) (lf 1269911)) (node (lf 1035941177349128326) (lf 8855419025868775440412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099008066820014244) (lf 882810540257738772) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 8657969217) (lf 882782497342357516) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11275387012) (lf 3326259) (lf 945837291111841812) (lf 11275387012)) (node (lf 10994520702000933650442) (lf 123156241842260) (lf 7969939304621831503942) (lf 10994520702000933650442)) (node (lf 102158438020456222074355730) (lf 15033172052) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991998988336) (lf 1062954526829281322) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5570207763) (lf 3277149) (lf 91264834207782) (lf 5570207763)) (node (lf 16443138197) (lf 9150566924451595370512) (lf 16443138197) (lf 16443138197)) (node (lf 6510288921) (lf 9150566947541339553850) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 1098983325056270396) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 878304191582781456) (lf 945863679390810160) (lf 14698373275)) (node (lf 68723839311931) (lf 1117010363385823256) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 9298239996915272777818) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304224653533) (lf 134148203995216) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362346521) (lf 1335360) (lf 115454224498744) (lf 4362346521)) (node (lf 1477237858288402500) (lf 138549740404776) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 8121032805) (lf 1062954525352886292) (lf 8121032805) (lf 8121032805)) (node (lf 3293443) (lf 76972793921548) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 945837291111579668) (lf 1204359)) (node (lf 10773348921001831055364) (lf 16644595832) (lf 9002893916859104002108) (lf 10773348921001831055364)) (node (lf 15906611397) (lf 9150666016837537234984) (lf 15906611397) (lf 15906611397)) (node (lf 16846250155) (lf 945846088077295652) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 3547567) (lf 747687705076613156) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 1080987068958376032) (lf 1062970465587003472) (lf 91277957943850287122169870)) (node (lf 64327672078421) (lf 819750793988456494) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846332147) (lf 134148203995184) (lf 16846332147) (lf 16846332147))) (node (node (lf 46730922074117) (lf 3260781) (lf 972870983906361386) (lf 46730922074117)) (node (lf 1107989974220161190) (lf 12214255640) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675210) (lf 1135030259721961536) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315284696) (lf 909835989198389318) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 103914654638221) (lf 117660831105048) (lf 115455700910128) (lf 103914654638221)) (node (lf 96718788228421268288241712) (lf 119857237147676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876131) (lf 882782499154460684) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 1062968266563772504) (lf 974959) (lf 974959)))) (node (node (node (lf 1220741) (lf 3227941) (lf 81370840236052) (lf 1220741)) (node (lf 100617059377319) (lf 981891933365026870) (lf 7748524331441874059332) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 117659958689846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 882810541465698342) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973575) (lf 3408207) (lf 1098968476816965668) (lf 1140973575)) (node (lf 62125695688721) (lf 8264898028930557345808) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415315) (lf 981884780365217846) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724918087124272316500) (lf 107758515421240) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642899) (lf 3342709) (lf 1098971775352045610) (lf 14429642899)) (node (lf 11511308769138242289688) (lf 100061195714584) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12839492374438441861204) (lf 9298140911126400680014) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846315707) (lf 111057050402890) (lf 16846315707) (lf 16846315707))) (node (node (lf 221199) (lf 89620667170844) (lf 9002920932959310135346) (lf 221199)) (node (lf 125357547602052) (lf 1116978477548437532) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852630117) (lf 1062926485121916940) (lf 7852630117) (lf 7852630117)) (node (lf 1958111) (lf 134155384815720) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1368199) (lf 3359023) (lf 7969876226739257507860) (lf 1368199)) (node (lf 57727649128487) (lf 136352529055808) (lf 972885278631592004) (lf 57727649128487)) (node (lf 7584096337) (lf 15033172032) (lf 7584096337) (lf 7584096337)) (node (lf 16040714415) (lf 1004406082405629994) (lf 16040714415) (lf 16040714415))) (node (node (lf 44533509398541) (lf 3408215) (lf 990882084149657636) (lf 44533509398541)) (node (lf 16308986035) (lf 1008885487811166224) (lf 16308986035) (lf 16308986035)) (node (lf 66526963769431) (lf 9150666024534118629430) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896983) (lf 882810542942093372) (lf 7986896983) (lf 7986896983))) (node (node (lf 1946378251) (lf 3359103) (lf 120952453529648) (lf 1946378251)) (node (lf 103916399583387) (lf 1080977167783411736) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 1117015860944044116) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419772) (lf 118753631862864) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237135) (lf 1080956280485314600) (lf 945863679390810168) (lf 1237135)) (node (lf 5973270597) (lf 9298167905236374257692) (lf 5973270597) (lf 5973270597)) (node (lf 7449927719) (lf 1004411578487455764) (lf 7449927719) (lf 7449927719)) (node (lf 17249050849) (lf 9002812825677532119052) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1812045835) (lf 3178809) (lf 1062930883168305172) (lf 1812045835)) (node (lf 90068884532267569981440010) (lf 138551552344148) (lf 9003002008747719229510) (lf 90068884532267569981440010)) (node (lf 1089990970954113218) (lf 119861129461846) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753663541484) (lf 105015977410608) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570453523) (lf 3375457) (lf 9002812839971183280166) (lf 5570453523)) (node (lf 16443023509) (lf 10469212184) (lf 16443023509) (lf 16443023509)) (node (lf 136354476007638) (lf 981897974504865856) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440393785) (lf 909834883244310596) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 33537051025429) (lf 981891930814890000) (lf 1098986069003108400) (lf 33537051025429)) (node (lf 1423205656265465884) (lf 1135026961187029016) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1153045214564942040) (lf 105013293342740) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 139104664527037) (lf 1004421478253002834) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6510092321) (lf 13826023502) (lf 129749620490296) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 8855256902879259574312) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121032745) (lf 860280998322323492) (lf 8121032745) (lf 8121032745)) (node (lf 3178765) (lf 1062926485121990668) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p36802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d166008b44a43f30345d251a1a0aa48cc24c921e94bf45fc81484992341120e088848293c3278452f833313514aee2ae87d90aea4cfc1d14d6b876618842d94c0d98c60dd4629436d872a0db2038c04100be01c242ec89110b93006606833306523002606cc0d065a330a5a2cb4516320c9c5a944d589aa4aec2358d6aa73b041c242539ba7224e529ccc2eb005a0a040b9836ea72f1eac309878aa72b017c12853938ace15a423f53918bd6179c3e142d3841e0b4a677cbcf19de0dd4686538f876a041c241538d8e760db29c5c3b509054e262d986130f0d4e1e01f8076a70b0c8c0a08076924b491c926843524ad217e492885ea7070304150436f872a0dba9c0c3950e760dba9bfc62101360a2a158c399056109de106808104ed4df6156937b8cba19642d95379841a020413e53778f621e9c39153758f921d829b9c03511a54dc6106808904f9234e2e083ba914f23f4453481791fa205a110c5c70412234c4668923129e210449a822126df0ce435f4819912220629b6c04f04514dae2d085a30e8d4b362f692cca6d313ac2ba444d8aca033c226480d920a24b440680e4a6cf192c1c982bf01820a7a493c95512ae249a9b2c0cd01d94d8e3e683a0a5d716fc9755361a5de20ea9afc691094e03d409282d310da204a9aec7350fb61f0a9adc08904f521b64a7886c862f0e4418b533d871a4cf2173c02d25a20b9c1905359808e08a29abc56925a600b40b381e8a6ab258442f5353920220a64ab8828a69b13e431a47358e6e1cd42d94229842208a2127c213049d4b3610992cca68b058c28b52fb8ad6036497d533f9136241e4848906a67b07fc1d25337808a040401653358e6605941aa41b38ace0e543a287c2836306c40e681b2923b165448e8632a65b12bc07a8126a65316f411053278caa1a0a3f5c7eb24151c9639d87c28e431c943d48720a41f4d2441f520391ba258440d47f58eaa18ca3f5c7eb0fea48323fcc78307111fd62e693368fd71fac85c85d5266d1fae31287eb267e08642eb87f90fe947ce2ca891d9236253c48647f98c124ca23fac7eb23e602447f1809b2256182c312933f0432175c10485b5265a4c9c41f47f18cd618ba3f5d33f241e4d142cf859d267a42e43fc91e1008600b43f893350fd51fc63478691240604448da47eba67a42e43f5903b006e4cfc90782090b6a088442087f5127620fc3f8891d0ff247842e6920d26a644163aa84ad0d81214e06d80728fd74cf485c933f241e4d143fc91e10b9a48342cf859d008600b408291b501de082434885b526aa087441d87eb10da0b541a082d306162434429810724060eb42cc85971d963b3c145912b0c160d0c2ca91d30bba4d348828fe304a60204147827a843b082410e5355a67a4cd485c532b84124caa9a9d209082647e48f993518cd24cee304862e8ff34cf485c803b074e082499f920f0b6a4cec01f903b0ff24c8299dd33d217200ec1049345267e483c2da859f0b3a00b49a887f9914e1fe4421933aa6a30e9c99083bb2076125c0839202a69f182c317533d8baa4cf29a6d3470342040407480b8a6970f848f05349928624729a3c19f01d602e29a2c06123da0f948fc53438eae1b029a0c17b025d4cfe2e8933da3c20fac8fc533ba66a088299cc91b0c5d4cde99891e0a66b09948ae53338df2051419042238412088a998d1f9265f0fac90548b19162253c45053278fe22474993532d8baa42e4995c03304454ca62e6920d241616d42cb807d075647e433493290c5e4b841ff5329804e0074219843507ae47b2993c62f0cd64572992c01d002a01ca991c8b1129e20ea990c5c5007212bc1dd531f893603dc093531d8b8e088a98dc6f9028a133298cc1f3039615d4417896111fd4c5e0939315908220564918814a627072c475895710614c46458894f0ffd4c3e0c180a8a61b04e436d930b82ae4c263899307904624244a553058ca61a0a981c1d1039e0ac43dc83228d0f19541584635872204dc36e83190e2621e44b089448c631ce4291407b811e02e203cc07b002601e22c3c5650b0d162e31a858b0c611a0634087ab0d0d4c063048632a5f30bec176902e800b001400192f88203040c08081e8a5ff173487552fd90da253c49a52fb8cbe1132157c399055d1e3e2b5865f08a11e363c687a70f1d4ba6003800125d14be634882d2a5ef15ac22652dfa5be214a97ac7a50cf2257c492c96112494bce4a788b091571fac45552f18846438a977c94f10a54b9630592e4a5db0014000860b04f54bae3ab8632922f1fd446947ed8fda245a439c7f510e54ba630483fea5cf22d44a188d0909321244a8886ea5cb246c31952e38c664b8645892df929e246a96ec5d50b9e4992155c399055522e63fc88b8a5b721244a88854908f253c42352d9875e0efa42bc8711286215a96bc90525ab24b440652d3827e050c01652d1828204f401652cf81820aec07252cd80d60942965c567080a11321d1c38d07454b26036806f0059135627684eb09aa2dda963c66f0cda4852962c1cf03ae06ba961c2130046169412952c183a207640d752bf89521244903421f8412087a8b8c7af0f4e05ac1b6514da29a19b4334916ea29b45c43379238a297452c8a6866f2399452e336866922954af6031806703d14aee95d84eb09b2358a95dcd7109aa359a95cc1ff0741) (ReplayFast.packedGroup 6 0x3b29f4c80f11354f9e06682aea7cb1f641d153e3a6a6062a9f0c64126094f7e0b1818aa73f03349cf53dd8fb20e8c99f8576a7b7030c21e53d9819e4f0a9ebc92b0cf14f5632483c3087d24c644e8930a7a714a49e8c2050b094f3e414881ca79b24bc2bc53cb9046226a9e4c3c307e94f1e0b1872d274b11ac28a492f920e24ba9cfc655055d4e6e32f82aea7331934150481181ca204433c5385922e22929c1c72d0a294df63b19369926624029b1c0b503554d7e2a98584a6b7217441b534d921a23fa9a3c0c101c94d1602d805d03d14cb60e589109023204449853298ca6113a98ec72d129d4c6606180e4a61f125c80d530d911a242a981c7610b7e1d8a97cc21727310b9e1cb82e6a59f157498c52b9872e4e1226ad39f09a944161cc937c968b084c9cd4b3b841e4d7a4f0c4e7261927762758b3a891f128c24749898fa24da24b4c031261d18d6198863492cf16fc88247f58b7e1fd24b2c3312699258e2b393a492c326244f0495f87264e0a4abc9dd168925561c6936291a70e9c46949518c224d6a4a7c55f268925260e99302928700dc98e49418b8e088a49dc209265124b601e9346921300e499648fd85f24be2167c20f059d086e104821a874b0e341d2429f87260a7a13cc20d04f109f6106827c84ff083413f427b841a09ea201c3ab080523be0fd92ce8aef15742bb431987220c6211ec20b047908e610582388477082c11d42a187260a821ffc3ab07fd0c6e1c8831a862b0e4418a4353871e0d4a151c39305450a761c9829c85ab083c16a42d1841e0b4244fc38d25710e861c683a0873f0e341cf439d871a0e721ddc3a7077511ce1d68472879b0ea41e6446f875a11ba23bc3ad08ed11c61d684708a2f157c28b443d8ac610f2289c55f0a2520be44f882e913b227c44e488d913e2232412c89f1049204644f8810839724240e5482b921220aa462c9091189224648488ee901f242440748239212208a008c891002121164488844900f22444034877912221da3fbc8fd0fed23e647e88f8919723f4465480591fa201246ac8fd11a924ae496892a918724b446148af925a22ba430c92d10c101664a4805891b7252446d48e192922382456c949115924ce4ab895491d7255c47548d992ae2362443c957110d24364b0890c8ff725843fd48e992c223a246ec96111b922f64b088bc910b2584442487992c221e2491c923127523de49188f6911f248c44748839246220a47ac94311e922d64a188b490d3250c434480192862002373c9510dcd231e4a888c691032544440486792a2219a41cc94f10711fa64a787e8919b253c46647a592d21e92489c9630f4924464b387a4921f25943d2490d92be1e92373c9410dcd1a6e499869a8b2b243c2ca4839921a165241bc9130b2920d64888594839720dc0e54833906a072a417c83903951ff641981ca8ff720bc0e540598ffa0162008c7fb00211fde3fb80108fe71fcc00847ef8fde00423f4c7e900210d661c7835886a30e3c1a84355871e0d521abc38f06ad14562af85148973158425c44b78ac212da25dc561097510ee2b1843a887f158c21f43fd87560ff2200c3ab08010fee1d583fa88eb0eb423a45758aba15d22b8c55d0ae115ce2ae8572a4b307fc92c53ad84da4eb29d0c39527410efe1d783be8c63159c318407184da01c29cbc7b3272d4e5610993949ad708546b5538d872a4e329cec3b527394cf63ec933ca6e318449b85321874e4c829e2c5c326554cd61c793348d0f0e6434352ff8baa4bfa156c39905590ace1cc82b288a315ac2284285842a0a12144c21505110a1e10a82868a3f159c28f441187661042225c56b089511262b58448889f15ac227431f872e0c7a191c39706450c961cb832488ff0ed423f4371872a0dc21b5c39506d50da61ca836884a3084c128424d84260932129c21304a50a2e10a828a890f0ed42434481876a1202125c21304950f661d883d889a315a426844cf8ad2133a266c56909990c761cb831c86430e5c19042eb842e0baa146c21505190f6e1d883da87af0ec41eb43d387620f4a1eac3b107a912161da8484899315a426444cb8ad2132a2c1c5650b054f0e32992ca8a4f159c29345238ace148a290c5670a4114962b385248b0315942c0457f8aca15fa2c2c5650b094d662e79358a7270ed49c9537f842a4dfa98dc56926354cce1cb9332a783195434253bf82a64ef6481881f9292207a418c831039521464a4885091cb2424472487b929221ea9ddc8a712794ee640b893ca76f17ac38e53b58c6e18f42d953b381aa034401652598aba1f642ba50838fb213b429c811d161e4d4c9d544a3a106123425384a320b9420e841849b092e417a841d083095e49629d8c7390a9e1e22241c3b509054ebe1cc80cd0d0d4eb61088041272a165c11453ab83e20dd49d4c16103114e9e24d925aa74b05d406481e8a74707cc4858189105b227c41652bb83fe4aea9d0c73b06d515e62ae8578877f010c1df539f89e613ac26c8b7297f7194432785b2967707cc29c855d0fa24da43858b119206251e4a48946961f15740f985390ae927764ee8b3b16220cac5874b3b866e0cc45fd49dd86720cbc19a8b3a93134e7c4c4833713b94e7e19c833513294db62ea936c891f4194930848f24b948ce847926309324ab2600c7a90f621e12241c6ad0905)) (q (ReplayFast.packedGroup 6 0x38f43c38757193555b6591957b2b0238d471d83950f5e0e5c3de8c4918720cc4631871d05ea0becab68e38ab030e541cc955caaf73644abd82f91b9200c417d8e5505da38e471d95812b0a39442dc9571095e38fc027c04f2b0f175496c55859c760e5cac1cc6318720cc45915581aaf60becabfc7af0f7a1c72abdcd911c760e540e981db072e38f4abd82ff1b9206a40c08b93172a2e5c1958377243e1b345d3557d873638daabdce551c761ebc3de8e510e3a1c1459883972af3318cabbc329188955d61ca8399289155ce1a18c54aae31a4407a936f05a621d44368817126a049419b86bea6df0cac194956e865f1a4407a832f05a621d44368817126a4dbc092432f865a0cbcab7c12527721afaab6c3431c7955ae2db87f0aad312bc96c8e3eaacf02040535565872a0e643018609051a026c722556386864de63059378aac3200441f555f809a511aaaec08f0509556e41e87ed107e4d242de866b0c5e55662c78600a62b00dc0929315043d555e25e938eaaab1a6407f8472aaa7248c4205551809a4b62aa7c5d1077d553634886beaa971a849ce5549872e0e64125c05f0495543e273950eaa8f0e3c397890caa8b21e44495543913a1e92aa0c5a307ae1aaaa9fc21504260ab2355c47d09a11a9e35586a6aa7b1cbc3b1553b85c2044ca9cc6a1060d54de01b821aaa6b1f949e855338db6138c3855531840a1f942c3552f96221c52a96c1d70a4d51a60639468aa571ea43dc867eaa530254045842aa98b07f406194c50af1549e05a8201035d54960bb87450a4552f63e594bcaa471f8c38f552183f21184a3a551f8192032c016540d8fbe50329f4d3e9074954760b0951b8e5e0d52a8cc2030b05545e3ec951482fb07bc47f89050ff64b540be80e2aa2b07f42308578aa271b9409d8318aa2314ec0c5550f8272543636d84b8aa174b4401682d906414cde0478215266d537e22f94dea7c707cc0b1852f27c615d2a77c33129dd54266219507866204dc36e8318aa0b324c27d8b2c9f9b06140c38fccaa075404647852f174d5406296853b173d4d2e905934b23d953fe0a284d0a86307e4a1854fd83f2055aa7dc6db0e1d30fe09b8139187d53be09b94eea9f3043c08581e8a9ef17f41fa54f5808601daa79c03f025d53c600a801d00ed53be3e881f909f250c2a76c16b070206a29bac72d0a624dd2a75c39502d607a2a74c5490b09539e0b5836ea9cb05b42058524a9c714dc27692baa9c308fc159548f8512195ca474d4388aa350aa6fc4531a8d537632f80d9089d4fe60b480d327f152ce09d94b2910f221c44a54db811e536630c8288a9af0a24049808f01d94e061c29380a7cb07fc9f254d58aae1e2a0a5c1fd0aba039440492d50ff624140a58578a9a700f405c54b58cbe52d2a68c61f0515533e0ab94cd904621f2a55d4ab0311532e01f8072a9930aac14092d0a98f0b8c9d954c5887a530e4618904a97f14dc0fc94bea983051426754bf89da52f62ba93690ec152ee120942ca6fb1f2c9be54b9a7660ac2a5bc3b507661482a5ac0d9056152ce3728316a9634bec9bf939a881b10340ba8524a95f1014a575437a86e2302a0dd41b118152be3d387ab0a4a52b60ec92f6a95720ac44554a9903e1ff2a53c82d0ec1529602280b8a9470e3c44287fb06aa04c41668320a943058c28a549f83b214922cac7ed0b29526e11f82ad05561ee4a4d549d847e0ac4a4dc1df064552662f6806b07b14e6e06c939aa92f201c454544b8406512aa4ac09b0511524e01f93450059524640f88970749523e31092f6a8071ce4a01547383e613b408e9473161d52360bb836ca91710942c2548988d6144aa43c3a303165216415889aa81f1f7ca07548391ba23fc2bc548180be00b2a3fc16702d24b22a3ec13502660b4c43987f2a89b0584a26547b82ce05a4016547982de07a2a26c379289951de09b8156917f23ac45f48118bfa20429c0c16b270151d62bc9473a77a0562a38c7a90f621e2aa37c63328db201c490546b8de21f0aa34c64d08791a9e35387c2a8cf193414f54659136518e4838578a8c322e441a545f806a029aa2ec06100e5516e39c85470f15516641d8222a8af05841ba818aa8ab0dec3e683a2a8a722b41fa54518a761f2c2bb544f920a4b541629346a89b1cbc1ab544b8fca1612a24c619050d511e2e892d8a88b1f949af54438f9a51061d18763287f24cc44a543d915e2412a1dc23f0646077c3435439918a2442a1bc8e1097550d60b69402a79b4f3433b543383fa13dca18c579277a055a9f7c7d727dd50be3ef855127a150b615582b10cb20a2a073c4f701ce50ae96b8578a8530e84a13d3cb02ad50969688322a847031c21f54218e8a149aa0fc11d02a5137626e83c30dca04ec25d53dd88ca0b1c9ee53db8c924f6aa0ec73f02de0ba41b853efa7de24c433b541b903e054a4aec411085520b6416895ca833017c127541785120dc2a0ac653019e4c140769413883a4bda9bed37d0aed504609c8156a81f080c2aa8584a81b15442c2535f84064d7aa05d3cf02a150260b68524a80f058c29a94058e5a145aa01c4050a4950062e193ffa78a4ff69078632a7f702d410093eaa7f3102404e53f7880a4bea9fac0cf27e702d407653f182ee1d14292467b823a062233ac67b0f2a19d29f7c1f127db1f5c1d153eb819e) (q (ReplayFast.packedGroup 6 0x36e42de80051b921fd46fe821f195a20fc74393492ad6182c3048e651ca63c7a6fec0051bef0954aa44cad9b721fd40038e110b7a087c41f934907ca3a34ab5860b0c12399c7298f3c8feb37dc7978db9000a37243e081e50f5e074c1cc8415089e03b434287f51b4236a46d28dfd1b2a19bc21a8d03057632b23fac1e51e5e105420f80071c2236e42de80051b920e5c1cc92c30426076caa4805f0086095410f883b10864bcc40287f5013a00b47b480812aca559c7a68f231e7a38fc3088107080239141ff4f4d810200146e480df1d0e3d347444f699b7200146e48e6507ca399a797cdb9000a37247978db9000a37241f583e11e453d36308843507fd001e0038efd800a36e4708803b1b923bf4797cef907ca3c0277ec0051b7238440198dc9084636841f28da8800f00146dc8e110b7a3724aa48255043a001c74383e51d19001e7088033007636e441f93491dfa001cae08dbc9dfb38446dc85bd1e2e1fc430586091df9001e3db81db082e10842928df71b7200146e483970732017c12985a3000e182478f83e51e7937de0028db91b923cd42ecc3e51edd001e41f9349107600146dc8e110bb200dc00385bd041220e434c87f11bee4e747c54db99c220014aa482551d2e36e47d985c31e9a087441f93492ba618ba6dccf2f1c2200ec0198f11084636e2797c0052a9209546e48f2f1c22086cae88db908463c441ee8f68aba31fd473980811c2200cc74b8843100a028c06f8f689e9b182c3048e731ca63d32ae0d56b0c161824ae84e11800a570470855d38cda3da2ae8cd931ca63692708ce29000a372470883e51c31573e02f94ca8feb1fd400255cd8d424e2aae5c329158957261948c20ab8f03dc1ca83972b1e0bac3518f8eab8b03d407b8e032b1e387277ece611ca63bf29adc61126b64dc2ae1c331066e30e23fac395072e0e6414387f5050957061369548ab7f56fc2de85bb1c1956fe78885c91c5156f65f082bb17cd56ee46188e2ab73069409755b78fda1802adac395072e56ce08282eaab6304e4a7d95afa60e054aad6c1a3025d56ae24c84af095638747188e250d4256a62e5877d0da5567628c847eab0b19ac741557b811e0a32ab2c081014517661cb83990bb2518e02f82529ca70e541cc8e518c42026c14648e591ca2442727d55312cd392e30883fe9c8f518c43e4e45886a3d8c2868f569c7f3d8c0c18de29c7b094c2d182ea9c6f158c06381ca9c6b23544214dfd8f821ebc34281e5089e36e46d08da51b2a10d43378ae89b930e5c1cc8d918bda01ac12947f58b42007412940059ca238fc0028dfd0fea00cc6c884231ca6170cab28e3d25c6394471f80051bfa1fd40198d910846394cab281db2b0a1edc20b85251c8a00047278e351b9210042868e4b273a166c1df47f59c8e394471f87f51ca6108c20a8d911c8a020cabd8843100a028c06f8e36aaf755ec71b47f59ca238fc0028dfd0fea364420b8e451c7a170c111920f260138f6ac28e4f1c6a37243aa8e3c8feb55940028dfd0b8656147278e351b924f1441f93490c661fd471ec75b1c79562e01d85c91cab0eec4548845044538f671e82fd1ca9561672380051bfa394471f841f082610847298e451b22170cab28033278a020ca42c83b108620fc979880526920ffc051845d0c5d394672383eb1ca1390ea4281889c73020cacf4e359c8e38e471a8e55095e38fc72185cd1ca655942568e4f2b52394441f9349000a37f42e38e4d8cd218ba721ce391c6a3954257958a9c6b38e471a8e4f0956561271ace351c9a38e42cb85d11ca238fc24c8e4b07c2390cacdc4bd2b3301841ec4e359c9a56a441d92f31c720e541cc83bf1c7e126472586a11ca20f8472184bd08fe4e2c2858519004a007c72283d90b420a3471a9591811218442004e4d9c7239342529585aa9e38fa71dc083014d38e6ac880051bfa00dcace83972b36393cad488431082205c49181252b3238e472a8e3b06520cdc66a86cf2b0938e6ace8e390d7e0cdc71d5585ab3200146fe80372b36393cad48843114e0efcac25599800a37f4acd95991c9d56a60028dfd006e566411155a7834e0e22acdc0051bfa0824ad38e551286569c72a8e39000a37f42e39591006e210c42088171246566aad3c0051bfa00dcaa78e3f0b92569c4218222ab4f00146fe85c9006e569645383baab37049c36087492b35568e0d383952b431e041c4559f9086201405346bb9082248c35d4b37872e0e6464f8331166d567671d80051bfa39441338be7000a09baacdc17b072a06141c48e3cab33172471f85c3083e394aacbc387172d56561bc8c48ab271a84369558b877e38fa71cc6912b1638e2ac8c0f701ea392c71c958f872a0e5cac6c1110d5a0baaac5c395072e1a2434782eb0222392aac2c3bb1c7d559630595651c6955f69a4862caaf700146fe821b04c638eaab6c21b2ad3558405148578002000c13e885705a9339e690833119810016abd95811c6a38ec1ca87af072e1ef472880051b920bfc17982f91caa1c7471c8e3d0e0a0d0c65b958919cd001671d956d000a0becabe8e3c800b55b47288e3b0f5e1ef472a871d0b721c14ac282272af6011c71d95691c6e0e6c71e82ed1c721a44ab886bf126a21b4002958986522cc2ac2ce552af638ec3db87af26da4d6471f8e53007212bcab88e3905da) (ReplayFast.packedGroup 6 0x2fe270ac3071bab01146dec107025d21c624b84911c621e0471247f98df62fe402287f91c06001418688711c62125c2548e1d1c4a041cad648719c5a32d470e869901fe12441698e2510e2068c9a48dbd05fa38245d683431bfe38fc2cc8cb38b521b4a5d6c395072e32cc65c837b175936f62e087492b0237fc669c60b0c6532d671687b70f5e076c08386a1090a32d471285251ca637fc66982fd0f15334e1ca839705fa38243ad8343197132d63508107090a38b41ca87c10f5e0e5c17e8e090a96386436985991c7e38a433e8dff0cd20d0c65a4bf99b8a126425784ab1c3a38c47128bf90f020c025fcc6a11c060014186822b072e0e6436985991c5238fc1308dff1c0209bc1488bf88ff31bec3fc95ab1b891fe6701839519a638c42548e2503461fe41814cd38bb237fc002830d072a0e5c17e8e09194338041a1839b19652cde59b8d8e981b08e42c882d2966f380470c8e03000a0c343e087af072e2cdc71686830cda334a59bce03000a0c341cb83990bb237fc1488ca0800f001c6068d8f166e38c41788e051c1256046ff8e451c012cde0038c0d1c1a3aa46c78b372b6a371401c8395072e0bac077958f1c3a125c3478e770d7e4c844548819024a3c447024b37ab1e387424b868f0b5238fc6ff8dbd1c5a2cdc212841d1c4a385404486110a1a11d49738400966f16a471f8dff2b1e387424b868f000657146e282ef1c0a38246ea88a512462cda6eace3d1c392cde35f8b371c0136f62d48e3f1bfe182cac78e1d092e1a3c6de8dc505de38243ab86c112724d249754dbdab1e387424b868f1dfa24f43608749072a1d5c3aa8e091b37569c7124c0d981a0bcc754958f05da36f46cd8ebd1ba63b147488eba9b3736f41768c0d05ea0bcc754958f1b36367476f95811cca39826cdcd9b1b1a3754ac08dcb1c8a37326cdc7af0c4a1edc3c38e6b1db23a446cd4ed9ab023b6472e8e570eae0e6c6324ed981ee1a3c2578039000a0e647488e7f05223aac9b78c249d570e5c1cc8c209d23399c73bcefd127939ae6d68ee72b023a447228e6a9b7b0bb417a8dc11dee3b74ac08dbd1cf1303617a8007181a3c6a6dece451d3930367558c0d1b7a3b641768ef52b0239dc7228e98981b3aa46064ca5908e08ea606d5750d62563c1ca87af0f7a0bcc1768ca51b9639ac72d8e5d00723c5c98f871d1ce61c146064f17902a32ae4529320994b00141cc8ca51ba612bc73e82911851329678b8e7f000a0a4435887af072e1ef41cc871d1de21c14655958919493c5e35883950f5e1ef47228dcd1d2200e4257868f01ee1c7474b8705181a1afc9dc81269d573c5caba8e6105da3b7c7328ebc9c8b00141cc8e449d53001c00283991d5217142df8e0d1e2e0bb4aba8e831dbe3af47228e609d53001c75485c11d563c6e00283991c623f0417695751dee3b7474e8e451cf13aae2dd82f51c513aa670682f51e35001e10c95bf000d384601d8e11043d378e01d8de29c2338440024e3d892e0eea6d4c017003e01ca003cda9000e37c47558ea9000e563c71e84991f0938f6002803b1c793c7e07795c69e230e5c780c331066e32f277cc1e503a603b2755cea91b523aac77c4efd914e4c8277ccdd30076563c76284991bc53aae00282571cf93aa60038f109d0f095c7414e6789361a3c9a14da9800e56d42d482ef1b52367475e8e3f1cc23b7c732c00507323a0c722c29107363092708c25704b239f26d4c03b05ee563c0028da91b5a37046cc84971c7936a608282f72b1e38446d48fba966b0cac19b8b349b5300ec6d48940966f00141cd8291166d38fe1ca83992af538f612c8de29c2301147088045092e12a4ad68f809c233e3c24895ad1f5d378e6d4821e9b93125c76240078432001c6e482f71bc537f624b86be9bc70fac3d787bd0e3a0014115826f1bc537de38286be9bc70e5c4ab8ec09b93001c6e483eb1bc53726003803b000a096c49d958f1b920fac7ab4dc99086229c6dcc499077536a6ad28842800f001412d821d1b3a20ec41f883d108e21a43f68da91e2e561400285dd04b6086411587c10f5e18040038f1b05e23b7c75e867f1d0609bc1cd8c0a9b5300f42ec8e611b523a0c00285dd04b60a4411d82cb00a2214a6d4ce830cde3c023f8c2911d0517661ca83990c3255ea003c7051d7900166fe85d9000e38446dc85bd000a37241cb83990fe237dc7918f6f1d56087442188051dfa017c12985a32b6a36a41f08f009b53108c20f8da91c7e559a6fbcdb907ca36e40028dc9072e0e6402f82530b2e0fac1df8ef88fe3001c0028395072e0e6471e8e451bee3aac3f88e669c8b38f400380051b920e541cb83991d521fc47324e3d800a0e5c1cc85a128c537de1f28db8995b009417547f1851a017c0128e3c8bb336e40028dc91bfa1fc472985d9195a182c1f28e64995b36e43348e110b7a32b22eccdfd0fe2394c733860b0bb11fc67088db90b7a00146e487f11e463c7c3348609195b08743fad20f0c5d1fc66dc83e51e7a18242eccdb91c2216f410e883f26921fc474640079c2236e42de80071e5e1fd40248417084232b46fe821f107e4d242ec83e51e7a3d8c9808755288e3dd22eccdb9195a3cbc3fa84230bb132b679787f5082e108c0038e111b7216f40028dc91e6a3c8c78f86690c1218bc49088451bee087a3fac0071c22)))) (q (q (ReplayFast.packedGroup 6 0x55446af4aef9a52357422d8aee9eff128424a8f7ea6df17fc35f534380be09b40208076a5c7126c35f52c3aaa6087a7e0c267043d3efe04782889f77349429b8d3e9f6f017ca7a45958b2a18027d9c187014d3ea634786be9f4b00cc2de8265043d3e6e07f82d49f171c146314f89a92e029a168c86d05a13c9e79384d49f0b11ac6454f6fa5e636827b6c17b0e9215627b4c699061a0b4a7a8c61905153c9e1f083eb16e72dcc7934de783fe1f641d2933f24b1377ea1c843e979f2f3c6ac4d5f9bbe13525e7cd5f0a5e2f3a6efcde707ca2dcc6ef4f358ad2159c7b747a5904a1e92236c46d07961fa2799c45b018607f4a1580e48fe70eac48780ff0fe53cb603093869e2b2dcc7964f11809a3bd62e692d8891312442448b751e1937d630c86449b3716f4995490f8a1a366a3ddc75b26011c2e3858947121d13563dd8f152a9e13523ddc5650ad23da477a456f8d1e3cd498f44d589aa2dd47cd84e51f7e3c4478a8df516ea3e6c3dd87ad0e363ccc7a887b50aca15a420984151f523db47db87850ade1d546b64f3396e63ccc26a85690ad63db421a8d2b09ce348a3f9c9170fe537d67df85650ad23e146fa84a71de93e167df85650ad23a1c7c4848d1de93c467b48f9b0f5a15942b487bb1e213e06304850d07f53dbe2409393002e166c96c4f6996e60f7c7994f638aca159c5e88d5b0a5e35827a6c09b0c42104279ec01d0171135626a8f9b16eb15942b4850089ab3cf45ba87bb09a61eb439184d49e7b134c3d687bb1e9a1c6c6fa84d51d0e3e225b9c5690ad639da26acb730aca15a42b385031f36135479e4f4d9f7e2dcc3d685650f763e6c38d84a71e7b2db426f8b688ebf50fc3af4f1b8aca159c78d4f35a7721b02797c32106460b6c791c2470b653c6e5b38b690a5e2c1278bc3870f113c4638e85069dfb031ca334ef58a023e6a76fc6410cfd2dd67488f88925f2dd41d24801925e19e23f7c8010fdd2dd69eb889896e71efc3d686850ad615a45ac856516e62dd422c8f6c9db350fc3b04ec589c613d427d8b729d53017c03b4e878ad2159c7434e918d424e4a743c107090139de03083d49cd7191430b84288aab1f7c2aa95189ccf04e43e98337284e0e92732c52d179539563a2817706dd38fe3e6872d288138f634b872f05a938c6109821104dd2c462ae85370d6e2624588870e9c5b0e0c9c64e298fc21c8a392c7dd0e4938963f193d09c3b015c11d46958d2a1a641aa4e15a78a384604186092909204e466881290eb235443a4e0d8eaa38262c589211be321149e24dd78eb22f426e9c181262e088a6e8d5590c59372e04180a281fb0eb407e807f0fd137062848dad0fc21f0a6dac16d0a4d36b628486ed0a013686041860907fd36767338181127a205c98f4d998d1e03dc104894310762104466892308e61afc25a86fb0a09365e36887869b271be4a7f4cc38106182497183fe909303fc16a88490445215e42b858d043a20ec977886d1985215e168885710e6210410d4d8d84ae087a661c2d1059e164c006827c996b00ec2e483ba967f172470847f185223a4a333c7d30b130e845fc870e8473176400380050cce3a946ce8dd72b0200dc07a8e61167e16243f88238981b171c348821f05a62126436883a8b133a1c0024239981a20ec10f858d0b120b4c4248238981b211c4368c0c967f001c7528005061a3af2333ccc30bb2001c0028397007617243338d971b1a03d465a8d931b320c3412c821f1076211c43682d30b221a2434c823d1b5a014402b8da11b6a36c4252814f167d36d61ca8399097a0f649c585a1004a0a3265accb51c1236626d2c7fb112532d607a85c90076126425584a5095e36b46da8db11b821a846cc8005061a096410f883b108e21b497982d3059e164c2c88239047a09cc02880571b4212f41ea847f0866142c28c84031b49199e1ca958b0cce374425584af1d6a383475c4667ab16372c3338cb5095637c26e2d3fd043d32d6ac58dcb0cce3e94ad183068ccf199c00285dd04b6172401d8dd3061a087c41d8847196a08e2333c00504b6172401d84ab095e087c41d88470cce069c00285dd1da20c346e282388ccf001412d85c90076087c41f934906e60e541cb83890e9238543c0877f1da23eac186860b0c5a30dc61c8b930cd6199c1a58e1983e2521a70ac39507121d247d787831f82182c316866b1d39372eac083951b9612ac2578e711cf238360d395a09c130014701c397061a30f26cdc0ff1b3537fe2e4803b0445373601d8e549b8b0a4474a4d9b8d3211d26c7ce371221330e0038300996f003416a4cb585223732650c7d30e1e0e945fcc89d12992cde16a8877106d0a5e002838b052a0a5c99648718fa60e92437c37b18a917660038e0d0bb238123fcc127102a22941dd40858416021402980108bb3363c59b87f90bb2387424c84971b8a0bf471845d98ff217641ca886f1b8a12ac6cd486f808a06846de47f98ff2380c002830d072a0e5c7048301060621bc70e81070d4212144388ca11bfd21c602287b703b6394cad6852490df0014186869901fe0b4c43788811c0209741cd833a8bb31fe47018005061a0e541cb88711c120c0418185d90d9a387465b8cc309220dd471281a3176517667048e03072a0e5c18083030d9a32dc65a83430bb237fa438c8711c3a0e1c70a82fd0d9a) (q (ReplayFast.packedGroup 6 0x8fc6224f8bacaa09bc8768b311f1608fc59192ff86562c7a876d5771f17175cb2a964d25fe43b47c587052cb70af461955778bae5954137823f2c9a4bfc8768f8b0e0a55dab2cd1cd2ca6591cb1596452ca9595eb2482c318ae0f0c62d5649ac922fa2b2ad0bd0cda42dab29c7b90f561b3c38e5651895e3162a1ed43d0af1593e194832d17cd5936336866b21c157fe3e795feac5b08142c340a5ac5a0294875564b86be0a2ab24c3c317d958b63359480a39b4734b16964921694b760fb92dcac93174c2ea87ab0f72089c17c8bf30e3a325c95b921723ca40fc2578c78a39b4734b1685d30f721eac38e82272c565924b229646ac9319b48fe5647961a0b0c5915645866e0ce45f3564398720b0c5f15641811e0aaab1fd3bf0af158f61e184baac772c8c1638aacac7358e415e82c317c158e65f382b918495426115823f2a1155c619093330262320c2738156a5bb13e4b1751cda16a58b48e652b786722cba8e6c5d3256e4b742da8227242a0be41769091239a00e4257832f2ae22f9ab1bcacd058e3162b16d62d044e1eac2e987b90e3a325cb1ac5ff17e558ce0678660ac63496499f889eac5f1f64a32889eac5b174c3d587b90e3a089c2fc962b98c60b0c5fa562998c6589e1638ad4ac4b47fc38292a6ac430afc6195617804a02e28ebd1d7057e0af456451d7984a0b1c56150c398ca0b1c56b50b5a16a585c8eb80a518c2430c1cd90baac330514b0ac23f0645475e3d587b30f72174c3c3871d2c2a318464c8c9723ae0e6c3ab9216a3af475c19a822717e55856b1087ab0ba61ee438e96190eae485c1cd8c63044e5852b10c2272c41588e1628ab481531b7438940a58cda4382000c0a900020292b10cbf705863192b0fc45b18d95876b0e8ac905862af2b0ec2c5058e2f9ab0dc16b06d95866336922cac2f42d491c961121d6089c90a839b0f721eac38e8c632c2b2f9cb09c339164558462e990eaabff1b743388713128e24a2885c0cd0555431e56b8377158d4316482892b0ce142d685a90c4962f302c60f8337162d42d63358c61218e174c88590b52c2209bc02f85970f661b44aff8c992bea094c1bd82a729ce2e8ab08c5d30f56318488590b50f661efc5f9825f21322d14affc5990da257d416b95f0a2171b3c64b9109866e2cba863c66b0f5631843d987b90f0e1c7464c8c97218e0e6cafa875706f642fc5d1822729ce2fccaf9825f2215431e33585ff17e6089c86387052169431688490c5217a0e6c63094818cde438a7c5d0bd0f561ee4876871d1f1544261139108a3b30a9c33051098f721eac2e9871d0f661e1c8ec961129024424aff8bf2a213097c1349108a9031ecc2ce95f306de05cc0b7804129015846afa923b0bf60b0c631523b97ce2fdc1bb8be4a3b348ec8ec870504d22fd2b07cb91057a2e5ab06c2010351582e09c9430ac132fdcb048be502d657e2b04c37717cd581e03083d6ac0b1a4407a82d4ac07197cad256018eaa3262af9c5990b2e57caaffc5f917e957f6093800d014d57ee07a9426abf32fdc5c3837b17cd57de1608c60abeb3264628837718c157ce153824f003a0a22af8c7b306d60db415380970511365e3d987ab1b2d1fce10787f28adf126c2b748498d3221229adc3ab26b556c627395b0a8eb07e4a3a40e783ea039a173c5af05cd37de2dc8df6ab6b13dcada47bb8b821eea9a8c5c326a157be0408fb29b7300e46dc4e6789c6399a6e9c0331ba52c463e38b109b3b16fc6ce4e4d8b6e3932aadc2652ab5548627b9520a98b116ca62551183e65442a5fc7cb297d55260fa9476a8671184a194b45aa922d12a2bc52f28ad4ff626f93fcabdb00cc10f55eb806e087a392c3950e4957a601a83baabcf170498055a18b6e4d4271bc3931c6d4f5622a93d4a7bb07f49ee53c78a664f1a4c4c55d131125963e889648de30504ad046ab8de21aaaa8ec3792a3953a610194e8a9cb1534a72545583e25152a28c1f328a1500e2a59402a86b1534a1a5373874e4dca4a8c20d12a1250e1048942913f1f6444f5329819e4ca2af2d13b05224442af1c1cd03b203b2864c3e507d64322af0c9f7056a274aaefc01900362fea6e6c5c909563732aeec66b17e5576e040860b04f55766a1682849f8316ec01d8fc0a9831be4a6055d784121fa441d821a962313ac58855d58dba0c5aae9c08f01160abaae8c577298610faae3c7db0e4557160b68522ab83080c2c055bf808601caadac32d29f956b63dc87b30d5e2fea57dc73d15f556ae03483d4aa83075c0e781aa95f705b423c854d0a452ba600f813f2a812b9e5748ae708ae118c6a04ae795d22b9c22a8afa95d3118422f845315d1569e2a68484ab4b17941eb55a380ca07a2ad0c2450645562622b8d00a1ab0f841f590d4a5034a041f083dd25494a0694083eb24e956162ee823aaaf715ac06781e8933f07dc0a9499d933a267c2d94aab83e207ec0fb8aaaa873137ca1c4aa191ea2342545ca8b09c22a825c1c1ff03ee2e0aaacc6570b6553fe2a28405292f52bc2c281cd03a214943d992f6a90f030c22e8649087d5216047828aa9071eac3d98784a8cf0814076545782c6515aa31c1f30311515e0f9818aa88307c4a2b54398fa253eaa15c90b113a4cf2a13c69105a54ff63e881f92906543a9ebc05f00e54e4e16280e4a62f00dc98b821e9abf) (ReplayFast.packedGroup 6 0x1adc38a53d398ae0b1c5655375858e315c62d83c3290d4d4e92a866f24c94c8e8eb823f036e58ec19896532c514b1eabe883e97df05643168219258e318456982bb17de30c2963c1590c5a08645f791d69c3b178c70e4bef807a01cc120826e97cb118c22a8aca8dcf13ec31a41b798720b1c56241598c5a06dc132826302b257dc3738c61056a30c432f80cd28ce32446368b2f08a61f640ff85990f724b6cb318131026e0dcc6218bef2bea0b5caf883248dcf099413182c32c72197c62b80cd28ce317c22c87d50b36591c3e087bf0c8e1ee40fc84f725b615e40e181310272240c47f8c5b115a22f437383f507ee10f45cb83c1076e0fe410084d1085e53e4ad346e789ee51ccac583f6836f0564afb862d0796197c06681b717e62fa433592c706e6519c5f886e7170e4c8cb23845917ce07fc3ea84f72c9e15e4b218903115a4f241fb8bed2b164ccc84182d717c94c8e22c8be72caa13a45f546e7a8ce2fc41b985b50c8e4c8cb23837308b22f9c0ff87d50aba13dcb22964f0af2087448188ff07020e1c41e88ad17ca2fdc9e483f507ee551c39783c52b161b9c35994bea6472f9cb319646a58f57dc0ac83cb019a2fcc32f8be928ce2fc422c87d517ce4c8c1cd9353258e2f9c1cd946717e21f54b2387c10f7e13dc96d9475026204540f481b10aae58229a9c201161a2e1ca398beaa64757dc0ac83cb019a18b45f9865f17d2519c5f882190f724d4c5f38b0d2646598cb2780132572590a9a9cbf30796197c5f4821900be4c8e5f38b0d00ee598c01f96452c561b3c18452398d6620e21e5d63917e506de99195f702b22fcc0db8373019a03b432f8be908aa2f9c1028b0d17e244f4b3195f32c9e2524b2141b797e60f2c96381b724714c8eafb815901b618b42da8bf313aa197c5f484551ff14b1e6cb95f893ab00cc0c795648797033410080ec832f00cc000818faac2087a0c6c41b08950566316818f04c657dc0ac819718c202d45d1818d036b50bc64c418d83e2027c0c64197abee18b40c78263058658e432f8c5708aa095c96341598c5a063c13282632bee1ee40cb8c6119220ad40ff87d9186206d45f7837302b2227c5d1889b1f16241c92c84d32b8e325c2758c78836b318415a8c310cbe31b412b826319320f2c1b9889f1136241c05a89d4832f0b0c9918c5e82b303342ce85970f821efc10080ab0162065c1c281e902b206d2991c2c32c72197c62b845904ae098c963c59d015a02cc9639102831b0dec4aa889b10561eac9e88529031a31e408e8b2e9f1714e463c4bef8f661eac3c3878b0d621b2c2948c79192e13aca97898893ab2e8c229945087970ad461887d903fe326404f859d0f6602d45d1837b0a760e8444b889b10f620aca20951118a206f40ad836d06de02cc16695f3062a310c0758f8a84a34c8c200418fabee18b45f9818f285e57dc3168bf3031e58e410c8bf7016a2e1cafc825107121eac5f381f1040a03345f9809f0b3a1f043df80ad01664f449ef854510562fac963964d17de256c9ba910b266e1ac4605425197e658e432f8be908aa1eac5f381f127a6027c9e893df0842486c2a2882710562fac5f788e912b64dd43968163092e14520c7d6390cbe2fa45f387d7013e2fc40ff818f04a22e1cb35966d120220a4a208be50706365a128d639019a16742cb87c10f7e080405580b102b2365c0cb838503d206d6128942c831f58e432f8be917e211645f381ff0fae275404f82090b3a16d43d9864717ee02d45c395f90a7651449a988ff120200dc45e8829043e515ca88883b17de06fc0ad815d02be574421e87e907f201441e5852717da11ec056965e831b06340da818eacdb11642bb966b8a722faa9efd3d10a8a14a49ef8bee836f19ac337922e82b31f043df92d129d607a4a168167049200b20aac159036e0552b2cc66f1ff159060de8188a6a714eca289353031d588e257958aac3b588c5c355f7ac3a2fccafb8ad281ab0f5c06a82aaac074c240359602ac67149c2ac54c98b32165c9b294c8aae305bc9644c0b86b60c1a5ffcc0b06562ffa84fc26904ba427a963c7b30f7e1eac3dc8b4500be542a8ffc7d328512d9696391ff0cd647f2128c06704a1138e27184ef16c95326b1980eca85307dca1454c7811a5962a40c17706e14c26035824ea39b340c2298d1aa17f1b749849548a17b0344b2050b58fa607dca4050918dba2c4283fc069098a0f627c5cf8b03be53227c5c7c10f7e1ee40f494c706491a3637e868c9c0f4a5c33592988dfb19bc33690908d1b41fc335907c8c5b42d48e68f8b18c259acb298c9704de017c597822b0fa60e3450a8a1906e616d42cb86470f7207dc19b84fb074242f470390bb112e224c2f8881f10f64d540ab9509038630c412982a32ae2182c17890bf0dfa24343a5868d23e618b2b35cbf32ca6325c95b8c9717e617fc85d56698f8e1b7409b932caccf43a412f909caccb1eacb16566383ee13dc229962eacc31f440fc84f90af13cf60098f3cacbf02cc016565d9662324c2708c84acb3065c05c52db89ee50c211dd2db047559363e087bf003a4d14b26910aacab07fcb17564d86be50b27c5d1cd1f165962a29d4531181584659182bd16395516b2d8c62a903541caa283a09f17594c7c5964d290155de63d833718b15206a409610a1db318c15e83291866))) (q (ReplayFast.packedGroup 6 0x52fab48cc25066e4b741b9837706f6308c5c8816b06da0b3416b969118410566ade8158ad87315cb60c2bb184d5afe61a96bd85763192b5dcb1d05762c8ab5ccc5f057630ba3f7c7ef014d5adead7870ead6b13e43e88578ab7b18fc34042b7856e56f456482b5158556f655e82b7ab7a0b0415b8c24ad670b5c99956b1828a0c92b57c4fb08a61f44a3a56ada54a099487256aba17a50b29d1cc432c3e53bc64b4577a74615dab0fd61f15a5582e6498c850faa582aaffc5f92bfd5aa61ee90ceacff117cb3f56a5826e1f3ca7794fd0cde208c4a580a88ce304dcb36415982b219c459753f384024fca1a7c7cb0a6e15d20acc34f0796197cafb867102b2172c2cb96072d4a197c06687ab17e631b4b5196a786661eac3dc8c9108a621f409b81391886320ca60871d0a115a963388c60a86f073429153dfa86e10fa991c46b097143163dc87ab0e39337e19b832919bd2e0e09b887c91c74354870471b87ca4902316c2012af50d3e3388c6102b2173c2e585b50c5a2b4c15d8c31165e1eac3dc834f09a613ec38d8c96869f1eac3dc871d0cbe31b43239699069d1a5e09c968b0c1b480c0ab434f98c2325c19b87d308ae030c2b181fb071a286450a8c430dba04dcaa4881b10f222f448687fb062e10fc21e860d069e03ec34b83c5166d18b62e587ab0f7218b438e8c968c5b2cbc2cc85970f5618b44718c908c5b13ec19b86430c5a32645d189298a760decb18467182b2172c3d587b90e3a19c45c183cb0cbe0b0c5f484552bee03340ac86250f56191cb15952f2d462fc2338cb832bee0f2c066865f02b2315c5f385cb0c4a1eac32387b90bfa1154338871b09a6591c86296a318bd19c662b8be70c8e58acb2385fd08aa1f3c3388929128e22b440f833909f61c540aa965107ed43160fc90c4970705642e587ab0f721c745c191d702b2190c32f86250c8e2f94b1490c30f9e17e43388929128e4c8c9ef9636a647173c991826e97072e0c0ac85990b2e1eac471d48b0cc20334b5148c3827e12120dcc13707861b9425d88e311ce230c41293d50372055ab51d467084a4f42a45c2050f56033ca4580ecad3308fc1375135a26a0f848984b8382b218942e59699057a2e0cb50c45f185e197cb4fc45518d52e0e0ac85cb0f561ee438e8b82ad374a0492b50d5a1aa432a9a9c13728612e0e0ac86250b965a643eb85cd0b9e191cb4d865f26a62cc45c18c9318de13dc862968311fe22f487692db038610fcb4ec3e123b943b6876826ea6a7191c0ac86250b965a642e685cf0c8654bc64a85f921c2494c9a992a4ad375824a979544ad331eac32387b918be2c8c22f81f909ee43142fc871d18c55a2e27d81392d155a5e16b8e2cad2b0b5c716969383ae0c92b48c1372ba954be2fc81ff2a5d5a3e3e89684ad1b4f2c4cf568b87865a2636d84baad0f224c44f568583f2391ab41c7d50af15a0609b8152acff17e4a97567d86e23122b3dc5470a4959e66208c3b08b25952723d50709f2391aa39c5f909f651cab1cd1d72af90f2e1e5963918c20ad4618567796462c7415e8b2eaa67114cb2a552f89ea4312680c4551a01542605992d09977115465d54c98dba0cc438950c58faa43142bc4bef89da13e463d487d8fb24b6a316c201016a53220acc59f02b22fbca998b2f0c5a086463081f72ca6325c19b9679040a53241378b2f09f61facb3b823f2a12310c43e81372a5d59de074806f00da167c2ce85990b2e1f043df87b92cee1982b3ccb2f192e0cdc27d9624acef094cb3592c925a20c84b3ac10d03d159ae067966aace7115422f8c6aace31b7409b930aacdf4c1c0ab566d8faa117c96d5533aca62d942cf81590c5a086413787ab17de01bc036859d0b32165c3e087b921da2c8c63195330662081461c823f2a16198406494c90b0e59ae04680912af641fc22550eda1da5844598823f25fd54ce5918c5f18c613ec0fc83310faa117c2fc8c390af2240c456894707ee0fd41db83c10bae1ac4a9985092982316ab2cc4f70fb250a2b26c28f0596219c41e821cac4b14243f5560998be57e615e8c2eabe7309419b8b1ca1db0cdc87655f18bc60f32ae8c17702de121289bc15722234c1c3874bef8c5a05645f791372221569ea778c42a26f44dc32f957d95a6558661882bb18c154be4118156a883051419153538d6e562a939c4fd0e454446316815917de49cc89b8ad318da115c10c826f0b2e581c2cc8661051e09542da82a7047e310ca2095ed107620fc41e92ef108e21a43f695db22220b248949353226951063d587b91fda3fdc7f083e11fd6174438e8ffb0e0a325a939d13715a631b422b825524e54d4e19585db0c0149ce2da859725463fe47d29607107a49cc3f685db07c2180492a85d12c49450622f8ad0a26f09542da9137228200ccaf6883b10864bbc42388050cd619b499285992222197c144913b0102576c15f80a2a22316642cb86612c0e0a3c93895db22760a9c70e9110a28319ac3368ff6a26f4c9412a85990b6a44dc7ff8033043e210c40292a317ca037c32f95650512450289bc2192cb23e9442188a7226e19bc2da859726a651041f6806107b24a6403984bd007e4a446dc868caa2301cc02f826ea8e71f3c31a53d78076087a89bc26f00864f5a652cca5107544ce8a0913307c244daa20d35325460f8493953df89de) (q (ReplayFast.packedGroup 6 0x197c3dc937b15d24b220dbc1b7166213c463d41b789f606da054d63b2c5213ec05441b789de2c9a054c0a92c7504ee09d963c815358a43e785f90cbe4f4c2b181590cba1964b7f8be50492191c3dc94872af206dc1c881370dba57fc0548625129625144a6882310f2243444e95492baa2b2416681f7074258dc1a28751285a2b1c8618ab52a0b05ac71654b3912e1e241b983a0a85b1b7409b833703ee1f5c3d987ab023a267c40f8823112e252c1d0870f06e60dec358878721854b764a394b30d6253ea4f0c23f028a4c6c356832482fb09240ac817d18be278432e86592d5e590a876c11506092786a828b2d192617e432e87d70cbe19643dc81f7066e43b49ba89e1190143b619b81f70fae310409b966f244505f60be84f709d22c9a0bec6590cba0564876817d25b75abc4ff44dd8f661eac1b9837b0f0e2cca0bed0ed02fa1f5414796a10492056496e813725b61ee40ac865f0cba196414796a10faa05f4b3390ed03f25a0c48188e104924b74a1685af18ae137462d8ae92a2a2e5c10092c92a5f02ac9b2551583f25a0c4818137103e316408e8150a85b04dc2d989fb25b70ca496d52ddacce03343dc92dd2d5e4dea9e4c7b9290d4b7601389ef047e50b416b831ea1db1f5414796a10492196432e865f02b21ee4a8a81ff2d06240c456894721da4b749118b30a5bb2c7c9ba8b2516622ca42fc93c8a1db0a3cb5095150faa197c87695792cf204dc96d52238bf258aa876c1590cbe197432c9515051e5a8412487b9047e4dd4b03850725ba31bc642960b07860e6c876922305da0c7a96ec1ff2d06240c4a387d50f661eac32385f92a5e0cdc96e89e10e2218941b986b10eae1e1c643567983fe5a0c48189470f661eac3239579188a59e42fc952f06e61c4431286b12d4b1d5cb8356639b2627baa8acb2302b2318c32f8c570cba0a3cb5082490cb21ee40fc96b512062384b458c5b26ea55e4b525375847e0514b0383252d4e364a0bec17d09ee58ea0bed63b0cbe05f414796a103fe1ee432e824902b21964b7f9375290e06dc9e987d5065204dcb31963f06e60454363830524025a9c8fb849b2c6d521e11f9702a6eb0a3cb50817d03fe5a0c48189470faa09243dc96290bf24a5cb1581b7047e5104283417d8cbe4f4c3ea855d051e5a8412486470f7227d44fc8ac903fa030ca8a94c5120623fc482881f117a4b549ba9487078e58ec07180832c3206dc1c881370ff60544079817d00621fbab87c7ff014d5c36022812eae171ac43575709964e14dc59957078f0e311ab81c2db063d5c062938c5cadff5bb416396fb93ee27ec2d94143899a13240a183d6add70ed41d884c8aaf3570cabc56a5ad4a30e2b53c217076a1ab42d956578a12133a4a4c23f1291591eb778bef164d27fe4c5898f0b6527f64fe89ff0b65590e5078a130b6528065008a030b6558d616d8320ac570cac05442498caa0564afb96670cbe58ac50d8b2f18da2fcc630937b03ee0cccb21820504925bfc64184e502720f0c0ab881b11ba12dc63c87ab08d6322c34bc5450b09092632a8b2f18c22fcc19981f70cbe31b464b84fb2c6a1f4c34b8c83049259c462142498caa2cbcb338a1b26f6590c3dc814505b60c9412480cd2ca1591601e8076ac8719545f983330cbe31b43dc8c9109ee114c3ec9431026204dc09c8c4319065c2426886a12d4d58ae32a81590cba57dcb33865f2c865bac16185fd13f6315c9bd84552c565bfc1e9965724e158ae32f96eb0586315c22a96470bfa58acb2291fcadd70564b7596af2df55bfe3d587b909fa5bfab7dd6472c56591432a96350cbe2fa422a91fcaca35bec03b5643ac8e19540ac95f72cce0a3cb509643058617f44fd8c5f26f607e427b9683120622b44a383f72ca2318cb57c7ab0f721b1c38e565189ee197c62b96450e225944b5756438caa591c14796a117e25c1c5fa81592dd657dc5f597012c865c2c2809702ae170514b848d930d5a4ccab84c6590cba197c3dc960307ae442c192801d05ca0a2ab83cbe703ee13dcb418903128e1ecc3d586472c6a5914b3f92dd0e2218943ab9706a9671b9409d87b30f72238443d94b2ae0f0dcc358878717ed5c1627681f9023a4efc58757038f561ee4b7f57018caa2fcc32f8be908b213b45f387d72c9e4d4ab7fc6c70e3d5bf6276813927fa53ec24d963eacbb1ccc0b285149d8b3b14b2e56fb807a519ab7cc5c3043d5bde27896f589ee31dab79c45701864f7ab1ac5f92c69599e10a821322151c5638a9666ade34b4c267471584ca1c52a59c4b9296611a416686aeaddf13cc2758b2c8e2b095c88a47118e2a1e4c38856ed92e225bc2d956eb93a6275c9bd56e9856a30a2b66d6cd17e15b9e56a82bb18655ae6b5c8ad0adcb0ddc39796e38d6e1d82b6ac56d2daa114c15a8c56adc30f1c3f456dfa6b60a8ab6ec4531595230e26788c309915b3e049828889635b3c25856db986a2fdc15a8c64adb34a5c92783e124dd5b5e29381d709a15b566138453185d56d609b95b4ada7031c9efc13b27bd20b63b0882d03115b463978352a5bb0cdc96e53df87861b949ef56cf88d2364ab66cc2f056a317ab4ec4f70f4b1f2ca18474d8e9a1e92940d1fd2d3a47aa933c37b1741491e940926707ca491ab65cb0d056a2c72b64c0b508615b1e2298be8ad8b07e458886b70f32) (ReplayFast.packedGroup 6 0x2366279950f0966236446f49dd8db6277250ac0a10ea2583c08e81ed2a8a153c42686db0f9e09240ac8a152c122cacad88337184a0e4c71e8e1d13f627dc3e087b30f7e1eac32387b90e92244c1c48c5d05ae05dc18f83712722186c2d94e3d9c3a15843d986470a7a244c62e8e3d18920b5ca464e3daa8e1cbc1bc89530ec1244e2b093c70e5a23ac4894b2b8142583c12486b716560cdc70ed42f18c92cae08e81ed02721b6c27987cf02a6208c4a585f90e25285605087512c1e04740f695450a9e213409c84f30f9e430c58749dd8bf22772426cc2b057a316a2a7c0a10a9e582442687ab285a0922427cc65057a30d2426c0a126660b5c16687b928821d442a7960904920564426942f0da5213605089e12c1e07b408e886b109e2132435c53d10d5278662482bd184521aea8e837902c252aa427c249285e0e223fbc89b10564eaa2a7c0a102b21f043d987bf0f56191c3dc87d517de07e4aa287510fee583c22f857911fe22f4a20933304264e4416b82d90a9e0cdc61289fb0b66195c62b94230782364ca7284848a9f0284b07845f059a1eac3e087bf0f664e4410981f90faa15e4480893311fe2214481894702b2153c1b9884f109a1ac4417484f8faa1adc29b82c90e221e64335875c909b1eac3e087bf0f664e4410980a102b2213415e89fb27123192426c7ab0f821efc3d99391042627ac9c48c348a9f5954b6289fb189231942d993352b2e4e5c2a78c5c90970af45c8482f8bf21c423fbc0a10f561d440fc8bef0faa05643e087b30f7e191c3dc8539023a2c3c48188ff1202236c44288bd10525104999821327220b3416b87f7057a27ec62485b32a3a195c3098c6518ae058422c942303120f041b98d930f0e11a435884b28fef308c8418c248ea330a415e8c58887b196caac42498142475a07dc11d161e240c480881f1052518c0de81508153058441740a1849202a405081590caa285c50d937b0cbe31b43dc80fb087a320c5978c7909ae318409c81f7290e310c19485558dca183409d443d8caa318463c865f0f7258645978c43026e0ca421e84fd2cc910f66308b2f18da32441a2c4ed0fb2114ca1840fb8caa02a41248255051e028406d82cb10ca21b40ac80fb165e195464b8c7919061eac1a28c91040a14142c343458272136432f865518da158c50b8a1b26f61ecc3d5864703f21f448888c4306620d1496e97051932240c5d186c90aea0e1c294878881f719540548b2f0caa02a464b82490142056432c865d0cbe1eac3dc80fb19224dd46218555087a07b4a168ba28aab325c3e98c60887b195405482490142038c63c8255051e036c165886510da197c63685630c8e06d41a2c4f3026e1b741c882c9129625144118879121a054caea81191c7903ee64b8c6d26ea114cad340a18caa02a45698c79068a02a432a80fb0f7202840ac8a1714361d449bd40fb8caa02a407d8b2e82870b7c1b640fb8caa02a464b80a10cbe31b4061856302b2285c50d937b04921eac3dc84f303ea038c0a18c83027203eca438c99188615541c88ba318c21f4c96e87fd02c615fc2a28c8a8287195405480e30142197c0ac8a1714364dec124865d0f72050a1a4cba306f632620a1c9e1188604dc1c881f509e631b4061856310d655240a18c99103611e42aa87fb1916058c5d142c98f8e1adc38740a18cbe19540548c6d0186056450b8a1b26f6092432387b909a62cbc05084fd1906115c9ef8b2a8143195405480a1192d03ee09c81f50f8e1adcb3794fa81c70cdc63040a183ea134c32f8655015231b4061856302b2285c50d937b143228541248255051e191c3dc845710d64444621839106621b7409b95491036208443c88bd0ff64b5418c8317087e10f404380e31c3a015c07d884f109a212c3fb888f10d2028416487d323fe24341a4837ca223195450b8a1b27924dea435c7c70d6e521c62183310dba4444aa443458caa02a459793bd0152195432f8c912c3e31e4636865d09da0d1464183c307a649ba1a2c0a90caa324463c84ed02b209241a28ad30cbe587c43553bd81521954597850109a6056412480a9068a19545698c910cbe587c63c886b8f72586462180a90caa07f409b93a31746056450b8a1b26f6197c636824904aa0a3c3d987ab0c8e21ac64c86c51e2f155c78b53a38a7204742b990c3a77a0542435c137072207f406185630f965a74a6285790652240c47f89050592207c3fd92d510d6054404380e3100a047408f80a6868b19546488c79142e286c9bd8509165e197c32a961f15a6325c27581fd0fa215e448189470f720d1464196fd06622caea438c42868b27849d1417d964e135c59440a9815205f412487ab068a081486185870cba197c27e8b25164e0f4c59484550cbe2c941e1898f040a599c06687c10f7e1eac9e894670a8a02b459592c908d653e493650c382fa0d1410287ab0b0e05640be80a9068a1eac861942d8aa64f42861c6590cba197c27e83d32cce5abc86153d38f821efc080812ea18727f450085b308aa006c01589b5140e04bc08e8ae98786419a3a8c6c72a450d16054865902b21974b5796fe81530564124817d01521d441029667019a1eaca338587015a263c1a285048ea30564124817d01520814b3380cd0f564f44b5194670aa6161c05680b30a0a0d1401589b5140604bc08e868c868b))))) (q (q (q (ReplayFast.packedGroup 6 0x4b746214acba612364a13ac275174d27e64f789ed17f527d60ef80ec92e3288451185b28a231894340417f810e02840ac96b913ba27842888ad31592194c0bf8ac52dba53ba0bfc6532dba05fa416c72f113e0b9636d954282ff2b0c3298acb018e0cdc4b7897117f60e4c27c87ab0f7259541b9817f156a0b94863963505b61b249d88145027a1204ad6417f866e05fc09896348a2302844ee89e12d72021cab086532d86116c2889579105a53bc15d8c388a2302844f096b903f2021cab086532d86116cb5a88ff0fa2191c27c94c507f2030c2ae81590f661ee488889f5066e30944fd839317f658d409881d7028a1fec62d93fd08d21444b8049f58f72444405089e12d7207e404395610ca65b0c22d96b5120621ec27c87d102b21ecc4fa82bb2caa27acb488c3506e62fecb1a82db0d9204c418281152c7d27d63dc911103f25ad448189470f6627ec5fd963505b6051462d93fd287211a4b8549e1ad762ab24eed6e718c505fe27c87d103f21574b5a96552c7e23fc0bf87fa90ff1b24427482d83f25ad4481881f09f25524610427398b209cc61c42e58c9e1ecc0b594e706da085414482e5105921ae5cb82bb1721213e3208786909b193c3d9836d06de085c16f8289105b009c5fd46e18c821e122a7c53d105912c616b8320878f0f145988bef19250f16b77964718ed0d1e63c8273188509d66238c7d04e704dcb8240878142021cb0842498db6551a043c249010e50bc3d58249010e50b4043854f068e13f405082490cc60f2c0c6839108aa09ca0c6c2050f56196c067858501da01b41ec818c84e7028404387510a9e13c44278273068e13f44268647072209d49e4832927be031c61243478f560924b16808684eb02841c887512c1e04740f68249010e198c1e587b90de20d1cad281df028a09d4574884c84e702843a8960f023a056433193bd04e640dc336904084e7092404382050142198c1e58273019e01bc9e9427381421d44b07811d03da09242a7808709e21ee413a80bb03be032cad2839104e6213427e84ce87234dd462b434786420b3416b886b13c109d610293d3008a519a139c13928364f52043c0a12c1213dc4ee854f0f661eac04386cd1e2d021e4ee824904024fd4050960903f2277422f87d50af21d4442794310962047c08c811504e614dc480893311fe22f49aa824904021574323887f27920e441948c2513ea27e462b80c7284651a43fd83c7078a021c0ad80111c7a278439795470dc20c3c151834704ea4c0c41b487f814258240fc86630796277422f87d50af21d4442794310962047c08c85370a9e240449988ff117a240c45682550df609243d987b90de24b744f0872f00de21fc1bb94bd2a7a12bc33583f690ff1ee4888830b0c8e30944fd89f513f20cec62b950b10fe508c03e96e0896309cc050960903f2117c3ea90c30af10ee63e087b30f7e1eac3dc91110646542c9c883598b561982139d431014258243a8884f0a6e198c1e5854f03f2277422f87d50af223fc442890311b6157412a86fb02b21f043d987bf0f561ee40e18131037a04dc09c8133026a05249e4884d0de2444496e83210646278416682db27221cbc1ac94a3041a0e6c61289fb13f20cec13985b310fe195c3f495a5077212c2a18c0a12c12117c3ea943126a64f2271ec7b30702539c71e81a8a863028442794752c121d440fc845f0faa15e4a1880a12c12157447f87b313ba4b744f0872f0f72198c1e591110de2047c08c853711d222f4442845f03f205643e087bf0f56070c09881bd027204d419083232946213416682db27220ddc1ac8c2513f627d44fc827504e616cc00886571176315c1eb94691b2611a428a8400a8eb0284b04845f0faa51d2a45c7b30f5653524eec9dd0a9e4d5e3d587b916571b3438e49dd81425824b07884f01421d4427687d5161e240c40f811d03f22cac27687d5161e23fc4428903103e04740fc80a10f722774098815096574f2409b815093bb2cac190472983ae0dc22a7c2490cc602843e087bf0f56153c2d185a90b5e16c433080cf07961ca4102858701da01b4037966b29164b24080868d13ba4d5c28249ddac1e04743a847298142198c2a785a30b521984124960927f6028439495452b86153c16d9333109a583c27c87cf0f661ee43a88b0f13ba240c35888e10d5e11a4a8747298142583caa287cf0a9e1ee439493c905b60c843a881312e0952360fc8b109c8f310461e96c5188d153e12480a10f56153caa2957927921ca4b04942d014255142a7957927921ca4b0482492c1e391ca17884e9c8f028436e813703da1f3c27d87510d6e0474b5b47298dba1f3c05087b30f5607e427c8729109e391cb07845f2d6a240c4a383870e1e1ac42ab87889c8f02843e781372e0a1d42394c4f903f2157436e813707221f3c05087b30c8e117cb5a963f1c8e240c47f820b10f6251caa3890d2baa5a4438787290e5603d415e82330d6a27e459b53c998420af461c53bd8c2619129cbc72f297d4e26063968b2b764f529bac2bd184d4b760b5838124df0b5c1b651118426085c18f4e3d8c363efa595c2cd05ae54744f04a15ac82054a2a7c54f142a028412487ab165650b4b044e1d8f661eac1c387869657028442687512a8a13cc3e787b303f2117c2bc93fd120611a423589472dfa0cdc62e854d2b89) (ReplayFast.packedGroup 6 0x1b24b1a82db0262051409e86af133e120440f854729651ad6328864f01420564b768bfb057627aa288c7b30f7227ec5fd86c92c6a0b6c09881450d5e054c62d84690d6908cea178ab482ff03ec07180a102b21ecc32387b902fe0cdcae18c2513ee27ec5cb8c5918ca0e4c5fd811d0a7a1adc3e3963503ae051462d86db1226236462e84690a8a148a0bfc7b302b2028407d80e30c9e194c32387b902fe21ac5cb8b91173226d44d88ba717362ad41c687d303ee031c2b18bfb09e60814a9894d70e522e4c09b86dd13e60b220bfc7b302b2028407d80e30c9e194432981ed0466144410284fb2a6a14a4a6b817f06e60e244168c6518fa311c3e983a1023a1fda416c1ed105a047462c8c2918ce280461e838d12aa031c2b182df026e226c1b8815b039520b60f6884d18b230f44aa87f7826e5a32288c5110e5613cc08e884c8467194432780fb014205643dc9111141a081427d95352a6214a4a6b823312e21ca6b1a81450a0908ce328864f0f7208cc08e8c5914020decb1a813123fd08ce0f686510c9e1ecc3dc823314021fdcb1a82db0e5108ce3e381ed0f7208ca3fbcc59105a31343fb8954941b1ee4050911103da0564288872b0f8e13cc08e82338d6e1374ad889fb18b608cc5fd49f3929625140e588792a8e056caea8b95059a0dc20bfc6510ca6193c0bf811d18b2280463e837b036a27ca0bfc6510c9e05fc6328971188e06d409b8c55133e4f3c9d5417f83da194c0bf81b5109a20b44f9484d8f8e07b442649f383da31646148c67187a31341c68955018e158c09b81611b4921fe9e48bea909b1adc26e815d18711cae62c8c2905762b32288d6bf15ad06d632787b305be3c5a071c08701423184ab08ba301c631e456984f3036a137608e81f706f614f44aa84b1912e226c40f882b142905fe328864f14021adc328864f12e227e43e3815d826e1b74b5b40fb810e02840ac80fb165e2cb45988b1d078e2c9c0ae817f09622cca0bfcb2303fe1f4429b8989120224ccb728511164105765938653164a031c59687d11316263c5fd8b230f722bfc5878539120623840ae8b330d9205fcb18832b163e0b6cb1a93332b5a04c459484692a1905fe3648aff0c8213720aec7d1161e240449988ff26aa14e459187b30c8e1ee449496e506562c8416f8b1f063e0c8411581d7054609c41b840fb82fe021c050815902ba325c07d8ba519260f1c63d84b10ca631bc63187d903f2287450f8bfb0f72326c29b8575120623842888c530e5e0ddca5f96310d6255e4b1a82db02620514ad68c8508d209261e184b681f7318c07d8c9b143a287c5fd864f192631ec8418c5307060b7c42693a11f7e578a07dcc930a76318c1bd87d903f20f1c07d8c7a82bb021c0ae82490962324235ad2032a1d09260bf815d049212c41c380870142285c50d83cb0aae51fca9344b18c821a02139c557109d09260ae8159096255e413986b50fa21ecc3d5887f0b621b24124872a90ff19443278a0113f204dcb8289b513622fea35ac7d1010e0d1c5d142738fa209cc5cb44b1810e02840ac87b922221ad425887b30f561cac1b990c710fe19443278a0117f626d484189f28e570cdc27c87d1113e58c444d8529120e1cac364884f8c82520a395c6510c9e28045fd8b0f136912c619b87b90fa2021c5d18c7921065c14628813109611ad627c87d10f661ee463089fb172e2fec36482db0d5e11a462c8b0f12064ccc470950f18b509261b9884e82bb021c05081590c8e1ee41248c9118be283c5098c950ca61f4c19b81f717f631ac2b1815d0a22313c1bb83a11126551c36e86db18823204119c1452c6905762b1868918be07dc19b87d3071a32546178a0d1422191c5d0837b0742225c44d889310f6251c9aa8ae9188204dc36e90b52baa38dcaa3890d046605743958b370d6a0f1c3874ae9818e1ecc32387b905b658d418f813103ae08ac71b82a302c209c41b88c4e84eb0c8418f8141049d092627c87d1010e02840ac864715d2193c32982492af209d4288828717de311c61a8c710a12114c89c82912d092fbe0fc8bef105a2c4436e8c3906ee30da5f7c7d10aba391cb6286dd18b23134aa396868a2305ac1c0884c84eb13e43e881f904ea4dd458886dd18720b964948b928493021c57487d103f215740ac87b30c8e1ee45f792dd05ca0cdc88889fb18ca31646248bfb0a6e0b6c4c4933311fe092462d42e58142021c574864f0f662fbc96e82870ca213e40ac864705ca14444b882db2666140c8959573236914463e881f90a2220b662c837718990b9627c87d10aba4ec416d93330a063b2489591b5105a319462a8c87113e0d34172482d8fa21574b628c59189a20b463953c9add231625f7c08715d2194c27c87d103f2157405081590f66191c3dc8bef066e444461289fb18b2315c5cb839317f6031c58782db2c6a23fc18f813103ae4d5411587fb05460584138967c97df021c57484f903f205fc050815917de0dcc86393c918ca2e9c62a908318f94f263e893750a231adc29b8b1113121e6448089330a221d725f7c6510c9e13e43d987b927620b6cb1a933303ae073c28191d317de0e229d8ca012d8a25c29bacc5912522e6a863c64f0f660b5c78bc84d06d638f60b9828897df535c1b84ae989f207e43d98c61193231e419b89292d8a2c445d195f50dba)) (q (ReplayFast.packedGroup 6 0x4e8471e938c97732c1c5dc8cf910b6487c9f293ed1af533e6abc8b3097730e943eb8c96960f27e40fb81f1160d2ece5d9837706f62ee25d9ccf906ea2f7a585cbb306522c2a881c6c926f54406a28930d2899350ea6f8d431af527ae26989eaa18f06f41aa505f8d6e13ac29b94bc9f372fe43884f1789f6552233dc53d0cf53b2601f8103025d27ae4f58ec4956f07dc0f68ab69c8f47f438192009c6f47e4703d29b0e0a4a5a6d2c1ff0af1354e137805f11cd347e5c1802c99cf0444242482d85ae20b41b64ce585be0c0266fd6a72a71330602b95f0990f00f40394c49839a1612615c2030b0d2b7eac48ade92cb19bc4b24c278d223e6a5f7c7b30f725b5a580cb0306562c024c8c0a9065626425f6c3b3075e10aa5dec45f08aa2d725c1c7c10f7e0424b3a4b7782e655c25a7c20527d52cde3eb83a0965309b41914ae98bce09ba1fad43d07e92b2e33692b4958f00ec01b905e9473085c08692c89437169c2d68660942b1f4c1d04a0d87622832509cbbd19ca0de468f4315826e0c52508d22f0cd648b2506c3b306b2281e067844a94032d0c1958b5093ff337c67349fd9c0e19bc33692b093f307fc0f981f9160527d6378950a89c7138c27284fb09e2354a271c4e316da135c5bb49f3a9823b124f5d6eb2de126565a781ed17790d662d2835891cf1f043d987bf0f56239a4b8c08d011607a2032c06507ad255630d82889227025c0f448e7a722094a46cc78505f61e2a43fc2ed06e1216e16b8e2d105b075c1904825804a04ba3fbc33106a11e960e789f48e270cdc27984dc8dc304c419246b58a5e058c9674555876a549454d45118c3652521dcd5af0e250d463e381ed09e6047435b815c868f07cc0b09683261a0d421a2c331066e330203dc04700f50b862d885af05c20b7ca5d802c84eb1ecc3d58787084a1e220c6c38102b30b7cb0d413b8d921aba054c995066228e2050d61d1745021e0ac80a9010e02843d587b9031a04ec71887232d5e1944329864f140227fcaef964313fa16cca9a84fd076a0ec40158a07078651142a289b5025e282c08e846b20d106d622b81f507e106360ac80a9010e0284328864f25b6193c32986510ada1ee43d587230a020634269871d1c625abc36682750b6627e44b889fb026e0ca43d2418d8f721bc499981452b4a5a9c268413b81525abc04386510c9e056435a96fa814302840da818d0276021c32886530c9e02a405087b910fe5b342789531040a13f4a0c94d70fee0f4c1a383b9068a593c1998c38868b0d1415a8c5718720f0c116910087732f9c5f08be32c920ca48808291224d0d1e19181df028259421a2c139184a309c61081f70aa909d622989fc831b02840c681b5ad962c8a0c6c56d010e194432780a9014205643d587b9031a09d40da964f0dc230e20dac0a1010e194412681590c9e0634329882d10fe13dc05486c7036a440c1a2822d056a30e213ac2752d4e1a8c38f8501159651021a2cc25170630820dac1f917ce2f8cb17813706e60d140da827324750d165f38b870fb25c120c6c5112df504ee05082b6810f021c59780a101521eac46c83cb18c20ee409d8345192208142c384fd03190d1662183290fb20d1c9fd8ba28277310c194813718f213c46368345192258b427e8c830dca04ec4738825285a267c08e8ba2868b31b46218329026e0d1463c43b9810e236463080a10796286c50b80a902b21f043d587b90de2216c64882050772196c32b80cf0b6603b42c3803d2cd60b9a1dcc08701420f2c10287b90de2286c50b806f12264b441dc43f1878604e427894231182207c45688e102a20fc424c84b69227032405680ec90b72cbc3d587b90ada216c2808722909f114c1e1884f0af1216e50d8a170f821ecc3df87ab0f720514a20939110b6195cb1a85b290b71eac3e087bf0f661ee4a20939104564ccc0a287d90de231e427881f71436285c618864718da569433080c708a6364c30185a90af2044447f848526aa22f4151946910b6258c964485b8112142c1008ba321064dc442d88b90801236604380a12af9213ea619422909b1184b6e482dadaa5b1a3fbcc5b17da0ad4615472ba48e5a6a394c4230d0103ee3d987ab01f51b8661082b517c5144628885b32bc2279a288c9eb056a275a07dc5290dc102a60548087165e03ec050815913c21444a228afe8a2306dc5988b232a622c9c4c7898b17f61ee43948b1f0dba0cac0bf942f166505fe0f8837b12aa2fe416440a9814202a46198087192e194c63780c702b2287c50e8bfb072603ec3dc89dd2a6a54c40db817f288a2e920bfcc6303ee31ec2b1811d0e5255e462284dd026e326c0a98547103632340b187fa815303ec0549445010e02843d59561285a2b4a071c5a30b521982054c0fb014205643d987b901c6194c0bf8511066e570c8888c2513f62e5c62b8bfb0726031c0f685630d920b6cb1a93330d5e04c40eb8c5b08d238b4a878c490152239a288c17f01f650bc07186530142056439584f30fee0474288882d0fa61ad4364884f0a5212c41b98375036a2b1c15d8c22896307b425883a08d6b194432780a102b25bb435a82bb13cd20b60f68c2518ae30e41c980c70ac604dc0a9881b10f21fecaea815b02c20b347168c488fef21ac55a451181421ee4888872b09e605643d987ab03da047428887d30d6a) (q (ReplayFast.packedGroup 6 0x45ac09d87b929e24f3423e804300ee017c03092b912ae50bc4f585e78fd60efa23ec13b29e2179c895916b010e11f43a480db0f7250bc1e391a722ba45e47ed8ac712ae00d4842885b213a447a2f3c7ab225658b423e8681007a45ac043813b0f724f3470e80770da21b24011805f00c208a421e83bf078e179c46c93f4a13b186c1454f9b9f365a0a70ec7b30f5611f43c383830f0a387409d8a8329e21f043df803d01d601dc2a5923c92c343ec12c90b088fb50bc23e48d9a13a2364b6c82e11a8611541958bfc88fb258409d89a726ae021c3dc93f512ae179c02f8077008611f22f3d2b9064600f43d2447d8bce580c23e53f58f661efc3d5915d21464584762851104b643c45a285e72c0653024b0d42f02764fd49ab86130f724f344ab89610a0e510499982db0bce190c2d953f5a7ea4ff62e683bea7eb021c9ea53df84b643c29ead159222b45841f59152a1d30f948aa509da1d2099c130909ca1d343a412c9114a79f17942d951b38fa215d2861c1f921852a2e8d487070e1246ca541c017003e01da4d3c0412475137e26f8a8b134d137e26f89a109ce2a0a26fc4f909be2672938d6f5164d48f60bc9344951330f41168c2894f72a2454c846b14f50f7e1ef923d07ce494a1efc3ed07be49c29e6c019004201da9e5c06129e94f2603095a4a6eb0f7c1f683e924e1122e24784a3094a122c84450f9a15a469412d90f89a17342c5dd852f1a114c3e9bf8428a5ff00fc9e9522587ba0fac912526582ae4f2c1ce500580be4012804c53f1b2f23d44514d019a02365c8054d01892e12bc8044a5f9a024c3c52f5207a40e45ba91dc5cf045145fe8bf90290952406a8bfc4ad095645fa903d0a504b643ca126c5e70499476e16b93a0a3b3179c8ec417d82fa13942788c728963047425851cd97ce2c3419b8bf4989f313c62f46778cee4fb2733c1f71ccd24c636685088cef24c433b4e4b8112392a8d1c3431729462e5a18c60a30b3164875cb9b06ea31325c6c52b1719439e8189043092e40e2869c309256a0c0a866c5c10b7643aa810c5bd0b86172493250058bce093a708ce11095e12649034e11a3d2126c8ef4d978932439a680ca5f093612bc8bb4c1f8d1e1b0260ed0cd200a126c8694bff88d6047483b45fb8bf6340258cd6f702f92c5636886c917f523665ff8c1e8a23144427a84f71631144658a84fb183904ee09d912b22d6021ca1783c711b2095406d91910a22089c1df91828a233f6c8d390ad0b8600cc9e291031c22447c8c5821526fe0ecc28883831b2d2b1e2db85c124bd236609d912b22d6021ca1782550f661eac05a80b301d203ac1e393d3234e40848c2878511b2468c36890ad077e2b1cb7c9179108612ac45388d2a30b021c1e391910842460e8bc83eb234945ce1538954a2d71eac3dc923a9a3f085c68f51498c124ffa895d42f26ae1422673c6ad19cd440e040956ca10b182c040946f014511f623e9085230a0f7c8be508587ce0fb48b94d978f661eac3c38d972205175e36885d6a0c341849ba917d07ba4612830d17523020f848ca4b07897a14024cacb07132923663d987ab11b13e6e3ea88009aa70844112802c9a3b0d145a84b29aaf24bfc5984b0ba5020fac1f291da93f32ca4585499593f22652680c7d31f360e925dcd4f909012d0e8958ba296530cdc5804a1b86560cdc5a146618bf219e21acd085092e4182170d1cd08be340209dd42f0276197c9ab808705c21ee4b33806f0cba581c01389eb075e142423e42e1a6ae021c09d865f0cba581cb3386430c8250bc3dc937b0d920b843d296571d8a141c8c891a91a850b8603780cd2cce1f043d987bf0f7202b407592c905c253e4357413b8276190410083870aae549c9fa816902ce0d6450d92c888fb46948c183e122f104ee320847d1aa64d5c04386130cc217943d587c10f7e1ecc9c8813b0c8650bc3dc87a516522d4c2678ec51fb645748c890f91a8646a43bf877d05ea0bfc8b591a3077e4524810818722f20c342558bb096a750bc284447d9aa6084409d86430c8250bc30987b9019e196c50687a52bc616cc68e8b290d920a1c9ab80870a122d4c76284cf099a110404e847c96a7190431286471fb645748d4921f16a645ac5dc8b0b05f2468c0c19020a33746948c883e52305354e09d87a50c26190450686430f7238f46a9447d8b6611f49644b839fb64694856911f0fe716f44ea413b8c861904a1787c10f7e1ee4a6d8423083a109405680b3141a4f24108806d01d609b407492c926ae2e0c08094f9010e04ec21e95a513d614248c19179231643e48d19021223e45248cd8057011200e425587f282771ecc3dc813aa79301b43208a0d016602b43dc8e312a16354a9d8d1a523220fac8bc53ab8fae0e924c8c4cf1d8902a64c88337015119de3eb8676a61f4c3c80f537587ca0fac8b9530d83ee054266eccdd06522e0296dd465267946a68ae91a50e0a46a295ac105025d34761c18cf91a3a085c21e4d1d87060b7c67c4b5396a6348468e81f908be13dc958c7d52799491e0ff87d90af24cfc9f24c4f989e2e8291dc6cd0e3d46d6202844aa2570dd46284c4f86ea313a893cdbd0d5d2ee63d587b90a521df438e8bb91136241c92c8c929e5f482c8958fe323c242e42dd89d49e4702b4a844e3da2223cba6bdd111028a5104b1a8f2299f3) (ReplayFast.packedGroup 6 0x38246d74f959f0612f47ca4db7882e19a41f285d50b3e16742da85970abe158434783bd1542104c6db8e271e5600cc030960700ea102448b934100593ef601b8fbca68303bc23b4fc3803e04ba726cfa51d0938d620d8efe805f00bc4644d038ac6157c6814e3383465292467c30d284d204e2af855d1c9911be2af85610d1e11ba017c59f0b3a16d42cb855f0ab6158440983eb07d20f746c58f991e62581c83f80612b3212f47c384970d1e11bc48b88a5119e033c1dd9321005e00d46f98dbb12e238ca467c073005e0eea409c5970abe158478983e507de3bec78580612b3212f4783868f102601e40398255005e00fc0208dd91c1e126c2378e351275204e78983e51df60fbc78585972b3212f4783868f2c0e018483f85630aba036c06788131d0a19bc7e188cf118e119a7e1c55f0ac211dc07780f729e637627ded36f1275204e3478d850b3e16742af855b0ac205ec10081e928f600bc01f8dd9093611bc409931e9f6303acabd4f9181be3a12550c55f0ac21a3c2498f91154211ba7d1c25504393e462af855d0eaa124c29f4f6f812200b27aac03f0d1e157c2b08033278a20ec42188cd100a11dc00680ef2682029a4b8c97101d6321a78ec59b0b2e3c7279dc20500e53c7625e83d9003e4e2a6fcc55f0ac2125c3478df911a539363aa853e9c6700b407581009bf34e142374dc38116024497b43fb8ac6157c30483fa9a8f099caf54d0381060ff2464c8c92a923c72464cd031bf2010c77a8fc31192370c6a38fa325b2165c2da85d51f7a38cc1f28669006e3cec0309599097a3e44726891700e93936238849508423ec2464cd031bf2010c77a8fc30ac6157c2b0803125b2561c7de85970b6a38cc1f283ef0cd23cec7d180612b3212f47c880f700ea245c2388477092a164c7d88e4d0826246c7b78f5480eb158c2ae88411192087c233825501b601d274fc1830a8111c62af856101ee11c26a4d2f311e5340e7de8d032a92554478e4d039a063d54aa48f1d0ac6157c2e68fc30c120fec979891b23b23a7a681d5491e3a104c6814d41820e00b2681d56128ca10146818d411f46351e1f78fbc9a83158c2ae8fc31f7a19a46a085090fc20f9433e93c91e75340e7e18fb12a923c740268fbd0cd250dc26981150f42158c0dd81c70f2e3524a25935f1a062d7c3f18d47066e5ada6a4cdbd025e040c29186310f4e1ecc33e8bc71a5214f46a454378afe57042c087a71b7a50daa32d56d2a923c7420b95611f8601342b1855f1f7a19a4ab88d3b288a2094a325571aac23f0caa48f1d1f7a19a4ab684170abe1584ab8956b1ac955c6aa48f1d1f7a0134ab883d1169e01caab8c3e51e7555b6ab08fc30abe15747de86690d0235baab5c7e526095586aa484151e39556634c8476aa930fac7de55458d320b4a9eec4912b1536362e48d8c90af14ec1bd93dc85a30964186821b10ae20ec2c982d0aa870e5c37787c286331b543dc831904560ac285fc4fb217d54ee32a8128aa7313eca64536180d64d82a8ac3870f19543e376871caa1b1f94329858503a2113a95ed2bd04a54d862f683d6a1f34d8411147158e2a43e2a68c6f5099d0d861b094d08d0f195434380d181a20ab2352c6a90d4a1f0a068c0d10515542634f869d0f8553ee39685310eb953d616081fb08ae03929ccc12b025a4eca767c0c727313b2e7678ecb03d1480e08e84db02a6480c25c52db8fae07fc22f92daa9cf1bac37485b2a9cb0e940e18897103e528aa6fc1fb06525244aa454d78fc24ed437486c50e3953561e084baa7d307ec9f453119b964c446d053e9a7d20392a62c2c72755530e32994bb8fca1a12a59c1390db61f4c1d28897103e23844a3899f2a1e126c38754ab8272139cb4454a383ea055aa43c7d5290d52563ed8784a90f07f42328578a67b0cdc99e547d9c8a3a4aa3ac4c700d20f629e7c6ed099d25862d085a912c1425e09680b703612586242801f07ad09869e7896104ce098484b546f8c2e1042a34c5e90f855196a2884110b32185c96c8430a8a310b477a8428a89b54fc01693b300be0ac2883c25704c6441a42fc1fb0745198632582a110be1f3c33054418a6211ac9564c17982e41f2a1ec5af0b6254ec0164cb38b9632cc322543987660ebc2d5859d0c8a109aa18c6a108fd508e8ba9193095640728bfcacd18b20b1c63c517b8b460192811d17f22f646bc2579022a2ef12ac8bb541b86120c0435182eaa7eb165c2d08644a7bf01d402d8061089d4f3e8b093df214546762fc85fd1831431e8bd919d0932408a373c5ff0dcd19e6161864908aa19e218bc897112621ec44290c7062d4c263d987a70cfd4a068a69168a47b1e9c3d88b2a918b3bf4a3488c510c547be3f1858682531f8434241238252000c09151d98c1255aa5c4c3771711305e82d83e120cd30561d893ce980b42c485583e521512ece5c58c0f06f230125c6cb8d182e14b460a4a139766284a8bcc5390a562f5a5c6c539171945ae8ee83ed23f92c2e9408b0b23ca0f748f74d9d80623672895c61b23b143362e490cc9bab068c6ea4ab783ea2ada88fc7392cf5056639f8158a1f71bccb1a509d8de6521a842c64d28453f6e2e195ec831b1cfc0c64e1d8df251026ccc5ed26111aae09f86aa91b31d04a72446d893636621d4c3a908d92046231881088fb04dca3e413ba256)))) (q (q (ReplayFast.packedGroup 6 0xbc00788c90ac615843008405123217cc691446d88da2d6248cc9190c02101403a802f001e2324465856309fa17cc69549198c02101403a84d3005e003c46485630be6231a465c5630aba17cc69348c799f611b45ab48b386660ca460c8d7b19b50ee63d081bb038e1e5c1dc48af89a6157c457460180ea1804269802f001e23242af85f3115f35645b3846d1a11214e79883dd1e25208e067844e8c0301d404a802f001e23242af855d09fa35542f9cfa7095212b4237cf132aa237ca04ac4d3005e23242b1855f0ab606ec0e385610aba34bc6b180951aca512ca8686530fca2f4c1e0858503a62dc46a6811d02a2208445783f3092e12a47c186a508fd02562b0855f1a22134c01780951ace2dc4236c33710a502562af855d0ac2358c712846315e501d62b1855f0ac2157403a841b083202546978d630af611b46b28463169e2bca236c55f0ac2158c9828d2e812b158c2b0855d0a8a1014698407588da00bc1ee8f311192180403a88b3012a154c01784bd088a208c2374445895e125c7648de880eb111430080751166025404c841103b2075c1d9800f1192130422784c3079e15742af8a9103b6156c6aa85f3095e125c0ca8de8916718041d9800f1192158c2af855b0aba073c0e881d30afa2a4469c84450982113c26183cf1aaa12bc24b8de9033a17ca429c7a10376071c3cb930a8be715649ae850889831ee422084d0888b00bc25e83dd1e61025630080751192158c2af855b0aba17cc2608445082234e46928015012a154c2578dbd1afe07a2222c5f3097a11140f287c1089d111630085f3098212f41d988c90abe156c2ae81e92af6025422280d710a62a446aa84af0ab60f746ee81072925214e2ad857b0d4a121400b80728be711bc300802f119217cc4114825898a110c0f44823822a14a4269855f038206ec0e387970aba355427e85530aa22d9c6ac8bcb1ab6054440e88231052252c0c4953906f2333cb598cea88df00bc4648f871be6125c23789171955180601788c908da14642b1855d0a8a101469385f3892e3e1a236c02f08263c4a233c019005204ba205c015104901d620588c90ac6157c2ae84071a7213f42a88d251a7a1adc69f402f92ce36fc03a802f07d611b46cf8e350cd2158c2ae83fb1166231c2338061007a214a236c96700ea368c464802f07d619a42dc85630aba17cc707846d1d7e1c1446586011b8e2462465c2691d0917ce1f588cb1bb23d542f948cb9bc2018433485630aba250c42188cb10a6119a6f0c3eb0cd2158c2ae803f1bb2250c4218dc791963e442334dbf92ce01d46d188c9005e0fac33485b91b0a3c3c55087551e0e18ac6df8efe80eb0fac00783e5077e3bea017c967005e0fac78c402f92ce23246d18075084a10741f58f0f07ca3bec01e80611b8e00bc78384bd2b3639dc2f292f7019e01ca017c3e51df600bc6f04dc7892617ce2f98f069b6f011c05c40759b46259c4648db707d6367c77f8d03117621141f28efb00ea371a704c3e51df5378603a8e0e9b6f0fac46489671b4636dc6cf83e51df610647878d850abe15746df8f0708de235c468884511ea15040c381831dc2376417c8dc79c9a383a6dfc0610abe156c2b0855d097a566c73b85a3080a110c6b1848729f2005c79d4db788320fac78784ad0926376478383e51df636beaab85a32b35369e01f945c9b47259c1f783eb1e15354647b85409a9f012496c4967801e0efa48ac7e30afd235630b85b2919f235449e44038ac6157c0448611080517ce0308d852b3612f42d18e7708fe4e2c0b88017021601cc28082052af501d62dc8e850cde3afc382826900ea11b4300891510da23342f98f072b3612f42d185ed09064e2c7208ea701de233a2f9c55f0ac21a3c24d84771bb203fc1798ea688db010403085dd1c8209b403b40759d7e01d478383cd8d1e11bc46689351bed01d62b0855d2b3612f42f28d4f29763542017c46f119a24d446b88450d1e16e47de8dd91f463cb2007c8c90b2e00bc2e6800f1f6a0f941f78f371f3e566c7c685d50b9a38bc7da80751f5a10842098dbf1ea6340c45d88451f4a3a6a03ac68f092611bc46689351bee3b6a007c5d50b6a165c2af855d001e38ac1e68f9907c63cc4b038075082610147d38755093e356c6aa87df0afd0f362ea800f1c56166c2da85630ac201d420b84131b763e9c0198aa10eaa3e1c9e2883b108620fc455880511f24d2440986330b1612b42c784631be6028caab8009079a3cc203acf4f07f622ec9798845123601d47d3875526010eb69ce93f1290901d621093c51b75003e2ea85b50abe15841f283ef0cd2259c6d1868f077a2a840078f4b1c2e3c847a380610842369c019846d00ea378448b8f2d08ee095403980ef01b604bc0bd8196801f1a3c1d6855f0ac218241fd862b117622dc45c8757108a245c23784770936003c00180ef106a17ccb7c8e271c1656e46e34da38baa165c6d18daf1b6e0fec979891b26a136de7a3959b1e4118ae30483fb25c218aa6d7cf4307f64bcc48d95a09a930fec6a4881292cf0fbc1f284171b6e165c2ea8da30b3616d41de841312cd368e7098e232b36387a4b3c6691b46581c20289670d2256647ca8daf1efa339c7594da39b46383479549678cd20184acc8f951b5e36cc7be8033273a01d46f7892312cd36be3aa8669097a) (q (ReplayFast.packedGroup 6 0x157c2ae8a911ade305423185d10ba6172c57a842b084e02d42eb85588ec717e4779435189821874264800f160e0d44355c4bd0be10d4600784c10c3a2c1c1a8461d8cb60f3c227435186a211042f8c85307d638221a8c4c90d56156c2278351072e17c454a8f128be3132422784c30ab60e5c3e1861d07a21aac260800f07d63c1c1b385850ece5acc3a34351889e0f4426486ab098217c454b83eb1e0e0d441b3c57d040a3c3c0398495007e37621a8c4c9089e130c2ad83eb1b0a1f0c30e84c50982003c2af8585104a56a43b3867d1e321d1c33494eb06ce2dec6ba8bd719b235dc3b18350952f3c4c264844f0d56156c6c58a959f0e12642488df31f4e00fc2be88250202065409746ab8992130428485f18766003c2af855d09fa2a442f8844f079e101c344c6cf0b6517de76b83eb1d7d17c654883b30d9e10f2260c4c9001e17c4363800f0ab617dc26086892a1113062af855d1ae2003c35085b10b5e194c22084c11aea1aac0e784630b0a2bdc20484132592467442945f78f2e071c0dd855f0f42003c35086a309a61ac42ad85f70a121a24a848653088213046c981cf0b0a1d8cb5b8b7b0bf2104c42947638ec60cdc461c331197d1a2635086a30d12157c2b080051b0e360407f847711ae360c43b8f688bef157c00786a309a617dc3b1800f0d423b1c24c84951d7e104c7694763a6662d041958b4c8bef157c2fb833706624ccc65f45f7801e1ac43d081bb038e1e5c89b45f189924bec97b8653001e1d8c344855f0aba2f2c6b78a95152e13f46ba83eb0bee17c4461954f1dfe1824a3083fa9187003c3b183eb11862d723b1c00f0d421a8c34487629187003c35086a30d120facaa78ea7010e230a5e5c00f0d421a8c34487630cd20fac3378b5d2a9e3a9c461c8c30abe158477f8f071b3e03fc23b92e71a05230e2af85611186108c77f8f071cc603fc23b92e708052d76aa78f189187536c74d47638abe15847a78eb71f0e03fc23b88d1116a0fec2018d031f6a39d4a6d8dba8993003c2af85610aba1d8c5ae87b90cae197c46186890d461a8426484cd0882073c2c38b7909e23d1c7be8eb301fe11dc46888b50806340c7378fbf1b65230e3dc8657001e230c54e85d125b2006460a4b5d801e156c97b844f12ce0f3c54e8b078766174496c801900e923561d985cb11a91d8e3b192ca92cf5424350869d03c213323b1caf3001e1d8c35087b92dd6195c32d89670b652bce00785d1153b260478583ef1e2526061f583e91f311d8e3dc87630991259e2ae94ff141d23260b8802c801f259c00747638f661104a9684cc8d5f076422185268993132c26481df0f72113a2f9c331217d0ee619b84fb077100be3ef85510afd003e007802f1f320fa4789446f807e36f2222c6ed2a4502562ae855f191101d620385b2801f158c2af85610aba01d404a84451ac634e400784bd0892281c3298af508c635ba007c5f3005e003c4648f87092e126c23746978892112c3dc847983be1342222c6af012a01d400785610aba11e422283b50ec626046b68aa30d2d260635780751302152c4654981812a2c1c22247638ac2157497b844903b212f4a018d6c888b11e4357809500ea003c2ae876315e60ec422292f71796076455187390a4d111603a87b30a4e36d42f9802f001e111446447638a3e15842ae854b1ad911e604a850100ea11e453b800f012a17cc3578b5d09a6157457983b113022f2c52989a10ec615344e54981801e17cc464802f00ea11e43d98db50a4e11161df84451e2511e60078075012a1abc2ae83b50a0212f423c8449140e194c21e898108c62a725aec51f160e232e224844b0f66527a28fc51f0a421ecca5646af812a00bc00788c90d5e232a3b1c53d0ec51abe2b1855d012a1584698802f0d5e12f44b388528ec704743b146af8a52158c2ae80950be61abc6a28b5d00ea134c2a68bc5023a29dc3b18ce894ef05dca104763838206ec0e3837928160622357c095005e003c464854b119517ce04a85630aba349c2f987630d5e025403a800f0aba29dc53c8d6117961ce421e84790a96147a3b1c0950abe15746aa46af812a157c2ae8d55012a158c2ae8d27001e01d404a85f30aba1abc22483b114ee2f2a357c6530f661ee40078075012a17cc3ce87970aba29dc53c8d5d087a118c23c8aed17de147c6da85270d5e033c1e88529179a07340ba8177059a347c676951d01660de44428953077e1d8c312842a8d2f11e421e45f38ac21574640809580ea158c2b085f318921a5c04a94ff1a451a5e23685630ac253fc69b4095812a1f8c62494e90be601d426985630ac21a5c0e681cf03a215f429285210f621ecc24192f706422d645e08cfd198e0ca426e4697989202543f18696989317cc457c55f0ac231fa236c7df189102562f988c9012a15142af85611ace15446a686b71ad102562f9809500ea525c2f984d3005e158c2b08d3508da33f22f9c02f001e232445785f31192003c01784d309fa22bc655855f0a8a154c66786b716fe2f6c08e83b9066e3462667c55f191932ae2a885f29893151c624911e9797112497b84bd079e076439e852695e72fbc22448c795d6118c6ab473d8e7a1d042d948af89fa00bc2b188af118e53fc69548c7805e134c27e88af0ac653fc46349198ca64bda300c5c709261d6460f407580ea) (ReplayFast.packedGroup 6 0x1d7a264c7df0a8e15fa23cc5230f4e15fa223c5470c6105d60ba88c887a300f47b743b9823a13ccb5b417f809a04ba0b8c0750ac6157463541599b2e150204ac2fb05ea0db203ac17f15e605c404a807502b21eac3d3800f0aba52bc20294350ee64bdc0e481d9019e0f441dc8d7d08c62bf21e8cd5d08c62bb21dcc55d012a05c422387a7001e1ac43ce81c103761e5c1dc811505ee0bf42a7836d14250ee62ae8095088e0f441dc444797ba118c55d43d182fe04746f783ef1be50ee65c08463156507263f087dd0da505fe28f8095a9fe01d60b8817f0fbe1f9404a80750df605643d587a9001e157c41286d30b3a17442e58af30af6149c3a083b926665acc16c8ce705e2111c1e881c91a2a118c213843115ba1024b2f41c98abe0cdc2eb8b7f16f60ddc3b1417f8aba157c03a809516f20cdc6894095812a05fc0b887df0fca01d437d8159001e1b4c00786b10f42157c0dd81c70f2e2bcc269913716f505fe0b887df00ea1bec0ac800f0d621e842af81bb038e1e5c0e484d30e1e1b4c4a685cb113a05fc0dd879705420e943378fb48543003c35887a103761e5c334866d099107260b887df00ea1bec0ac85f7001d01d60b88075039211e203ac1710d1205643d5800f0abe15745498a911ae21c643f08d6f15e6118c57a80cf0c3a01d497b41c98d121e8c3ce855f038207243f187e50fbe35e468b8d7516fa0ca41998cdb18324ccc70e96b3059a08ac11f8cf7195e0ddc1aa82bd11122184150447982e211e4344c55f0ac215746b187e31acd11e60b8855f0d121f8c5be84791a2d1a260b8800f0abe15746b887191dae0fbc766447982b205c400787e30fbe11e42fbcaf30da51626102858088f305c43f1855f0fca35d43ef8d7902b2003c269857b0e821b4c23184dd0ba2172c57b96c917b105660b887a9001e1ac42af85a90b3616bc35184790bee1f8c3f287df0d12134c2c4874102b235e46ba8b7d1a2e118c4598af709ba4fec5ec41598bee1a2400786b102e21a8c23c87e30fbe134c2c4855f02b24ccc1dcc3b9066e0cac5a043b991862d320acc1710bee1f7c3f1800f0d121ac4351847909a616243a087e50af61e842af81bb038e1e5c0ac817fa26e2d320acc6a10abe05646bb83b916fd05663d087970d621c3c4a6889d037628541b986a10abe05fc1bb85d702b22e7a2ebc55f169233d41dcc5f907723e1c24a8fa68b131e842af81bb0f2e15846b48d111ace1c342eb85888d1305c42fb87e50fc611e4344869e8e1b157c2b0837306f60ddc5e9917119e51abe3b0943f14291a7e2b0855f16e215842af8d651ace13ec2fc8f988d1305c42fb800f0d421eac3d484cd039e077c2c092f708262a722fbc479001e1a842d885af0b3605c43d787ab0f52157c2b0855d1ac6147c26681d7039e077c09f8b7925ee10242af855b0aba35542788f7d077e524c78584991bdd147e0b8800f0e32142223cc00f0d4205c43d587a7080a112435792f6888f11e42274171888e05c42ae8c76888f17dc0b8876729fe1a7c3448587039e036c0b8800f0abe156c46386530aa2259c28f84470da51a260b8855f0d1258b43864767a9fe1d062af84fd1ab22d9c269800f0d621e840dd81c70f2e17c4684470da9fe2baa34fc5f70afe1a2627e84d302e2003c35887a10abe06ec0e3879729fe34245b385f11ab117de0b8855f0ac253fc6a645f1866e44da2ebc55f0ac2344419b8b708afb0cac0bf4527801e17442cb95990be1110e34f86a12b8906ce0bb874506d905c60b881b30ac2157464041b3a9fe06ca1e7c7390a8e1f0c0e9858486cf0dec1b341b3915e05c6007855f0ab605c40e881e5019e06cc22183cf0b0e13f42c28af708c635d432995092b5219f21e7c00f0abe156c2ae8a9315222bd46b886ed08c635bc32995090f8619f42e586150b660f3c2f884150891111e376800f099a121400b94471539110e2af855d036605c4067844315ea003c2318d6f0ca6111c28fc5cb0cf9111e0f2855b001e157c2ae80cf15ea118c6b786532a121bec9f086d288871bec0b881d1001e161422184470ba2104c2a895930d2d111e2f8844382e207442c385850df6035c06781e5001e156c2238443098654243e195a90ece1b4c2e88c87085513261d28bf90e19130648d934e836713240b881d9280653fc0f2855b001e54240d983c70da614242e889811e1506ce264840508920f3c1d8817103b2500c0f2855b001e542406b80cf03be1e740e081bb0f2e157437681b30f861d042be84c1099a146c643842889830f3c1d894ff080a1ac425e851f0a9a130434444c982e2077c00787b90cb6195c22384d1076a1a842be85f086a317442f8417186a24b2c26485d70a120d443d984c90bae46d425e84410a4e05c40ba8a770a3e36d432f86530cae0f441d8861d001e1ac43ce81c103761e5c2ae854b098217dc363857c89832a8c4d089cb0982294a2fbc3b1005a003c2ae85f7007a10ac2e58c150d462f2c9998cdd1a3520962cf85b10da5175ea7f835086cf14f41b344c18a7a0de41b3d4a70cf50d4630e84c9001e157c260835125ee112c32b8653076212f41e885d709fa15f41b38c8c8afb174496c80190b650d9e2af857d07d617e47838b7b06ce4d7c97f8bd7023a37622becf131f0e12642488df31f4e00fc2be935f27a5175e3298657001e))) (q (ReplayFast.packedGroup 6 0x36c41d48ded00220dcc6c481e103ca0e2c0e981db02f606ac3c08ecb061a178418680f5010600d430485c1074e082c05387ff1006201c43692f310721fa440a888312420b3c2008da10e621a4c02a8053045e0484af381650c9a053419d932c80230e641ca8e51075237b407a95811b620dcc0928fa10c4a0edc00285e31e5210bc3c085df002208dc11a85e080230e641ca8e511e8a020c01a86090b820e9c002820b002222a445d8db9080236847bd850b0866258414345e18a520e541cb8399193a329c64f85530e5e328c0ff94bc8bbf0e541c443a9824a0bf47d041258b820e9c002820b1b120e541c58399024a125c7bd958f1d621a441d48e2100761b047368e512b023d146d88609010617ec9e293ff1076210c3a5875325e620e44028da10bc617842ef80a30186377a360c3a91c4200ec09284971ef6563c75885c1000a182c111883b25de21b43609427001a1fc413d46c1800a07840f281d303b60c3476543a9824a125c7bd958f1d6212bc6f684a91f261ac4312800503c21edc0f287af03a6076c17c87871dd60ea46d89581034639b41a18ecb061a2eb21d4c125095e37b424b8f7b05f23bac3ab958f1d6217041d48f451ca639b466992df2ac50ea609284af1bda125c7bd82f91dd61d5cac78eb10d2217041d3800504161824451891c824b17041d3839507321b047368e511e8a1824ac08db1006a4dcc04188a1115222949798819124610046d089091bda23343048005041636241c58a531d62563c7bd868f01ee11cc60f850f075220e435f81250db652ac3a985df11c9294e436820b0d2203d441c87e9046e509a484c845000a082c9e28e2105e63ac43488839114717747cb46c19146182c2e08d89000a0e2c6f6890926e6562c3608e2114a63ac2484cded0c1617041db8d89000a0e2c0038eb126421b0607a869100720e9c10588a111522294436883910320214491942705aa177c48481250d7e1b040b0834d03da59a2451d58b1c42170400288a307763a4c14892ed25de246c53148a391464d24531c60b25d60be47754a538c1617041db83a7000a082c179958f000e37b47bd803501024dcc07b868f11421fa49778839046a576a50ac56928d5284e06693f293971a9c17549c1819a519c3f29535084a1a0a4d0c45516c1265e163845d0ced260634780f72add259e88b9143068645424a6c205012211343d587c10cb659acb16491393fe2e12464c03f1a81231e0eb836c91871f340b185351c3122ce37982db0649050e39f8142853f191c043829e849b093434248af850a024c48948898d9a1c82429c6ef0e4520de27b857890030afc32587d5290e1194400451b8a3611fa2fdc5c30bf5209670890e68dcf08b437347f599ce364a3d1d3330a091e860aa879d83ee52423cbc0ff2a891e462de821c8ee71ee480283228a9f0ad42a74767a43a486c1f292188ec710a4a3784308e832d2c22a8b508e1b0cc465e86b719891aae673954b06051a7e59495828d132e141998d208bf700cc70a4443888649022fbc5532b81175e1cb813d2cea1646377832085a70b6418e40f9858617ea005c033043620ec97795db0532182c2e1883f269221b44238845041627549a781ef0f9203e411e800b00aa175c41b40f98b221784169891101f2072a19dc7cd0f8e0cea118c2310fd1175e349932c8afb170c3fa8fda8af7175c3e087af0afa1a0c7418ebd0af60e5c15e85f198860ca4597457b800a0e541cb8399184a30e42bd830d050e0a1475285a91959175e74195750af615f61cb8399184a308475e8329163915ee00282911cc1156e32696d28a9f0c9c11690f08a4f079c2b281d50ad603b4573451f841a02043f444c99e2a13541f28f66897f117c6364479892e57a49dd8c1e88db171c9618c1e888749f424b9276879f03dc24d83678d1e11d21a8c351205e125c8154351895e12648e3423b847609ea150cca5043d0706a43933f298905fe29994a082e31e4c3c8846b0972145447588de80eb2fec342400f8abe01d42b18c6900ea158c62b8171054211e427e8545001e05fca0794e902da110c3d385230da612f41a8417f82e20a8423c84fd00ea003c35887a10f3a158c0e081bb038e1e5c0bf83cf1a562f241b38b60879f05c42a280750ac62e640b882a109fa134c03a800f0d621e842b181bb038e1e5c1e785f116ad0f3e35887a10f3a158c0e081bb038e1e5c1b38b6306f615f429e8b3d1dde0ee6178933286cf0d9c1dc417f8ab605c43ef82a108f250340e68447097e0f3c23683b3285e01d400785630992147c0bf89c115722c542318bc68a3f01d4007856314c62b8458a84631a51132603a800f0ac6265c5588b1508c62d7a0bfc171054211e42ad87df281a073422384bf079e021c23d811d02fe0a840b8940d039a1aac223417f82fe373a23cc1710a8a0a8403a800f0d621e742b181c103761e5c2b08a6914ce348c67e85050fc638949af8b5915c62f0423183671a6634dc58a8ede877334b46a58d07066e0ee2150c171001e2a741508545099217442c0857f039a1f8cac984788543003c0b880750f3a158c2af81c103761e5c1508d2519fe1ac42a885531a7e2f0c1b38b5a8543158c03a855f02e233fc00786b10f3a06ec3cb85812b8215fc1028b5b17861f8c3f287df15ca34f469d8d3f058e0cdc1bd83a50542) (q (ReplayFast.packedGroup 6 0x589c64b4475a29a2842207c5e90dda0f6a1d4c2910c165614004827a85a31864168422984da08a21c5c34b2132097c85d434b84ca441a19dc7a90f721a1216ac343196e09f2168cf51050e024c15842cf881e4bda14bc4e702721834a55428d819a0ac213cc073008209ba11ac0cf123108c630c94848443117cb418903115a0882117c7e309fa58b2110c45f29ed07863ae89270ce505fe37c96b0824f1464673412590aa219c16540a38d4214642424053847e0ac2008c32928ed002e00281e103ca074c0ed80111d62563c7bd800b1f26014c77580a31bda0bcc17b8e211d963e8412c86010b8e03d649f88450439028e0298eeb00163e4c0088eb12b1e3dec3db87af03a6076c08a8185092a06b40518e2105ea3e843c48dd681470044758958f1ef6002c7c9849500a63bac0c280f7000a07840f281d303b600dc093881510823b2c12c953680a7076c0088eb12b1e1edc00585231f26074c3d785831ef600140f081e5072e1ef417682f105de38847d08ded1d961c7c2e38037092603dc12c846d262a4c5c3a485350a7604946b8400b80223ac4ac78f7b1b1200140f081e503a6076c1cb839901463e84347800b1dd60bb41778e211bda3b2c2e38037093603dc12c821f08da4c5498b884102920534110892308ea1afc39681630e021bfc1988337193e0a5c749400b801615ec210800b0af636c402980a31f420044758958f1ef6002c2bd87570b7e36746f682f31c42104c8a48f4481470044758800b0af6108417a8db11c42107c2098f9d01463d12029c41f1f390046005857b000a07843db81e50f5e074c0ed839700223bac0298e2101ea0bfc7d08ecb061a05fc20f96a51f3905fe00281d303b607840f280531c4203d4765830d0f7a1ebc17f871f1f42004477587b7072e3e4c3c4875919c2331419b8b4681eb0044775800504161edc1ca87af03a6076c1cb83991bda03d41178f93035a061411a8e6d1ca255d4ac08f451f3a1e2c6d883ab01061d6c018817f176a2eac11887fe846b00141ca8399046908be005857b084208ba11ace9306860a445d4422f9bda00447758db10302074c0ed81a9000a07840f283971d960c345c9417f81063eca029c3950732014c73695751ca256047ce8f451b62028e2fd8f5c80a700447758005072a0e641a187f1184500460e981db03c207940088ecb05fa1ef43d7871f072e1a7a008c011001615ec02182cd001615eca238306802307840f287af03a6076c1cb87bd00a5002e0f081e50f5e074c0ed83970f7a0044005805385f608ba005c17f1d62028c6f68053013e002c7ce95751cda0e540e981db1dd606a40c091a282ff028c6f68053013e00441db81e1072a07943d781d303b60e5c3de82f52b1e0bb47d084a31d961c7c77581a919de0604ae18b008147002c7ce80112aea39b417c80a280a7002c7ce95751cda014c051ceeb03c207940e981db28fa3b2a029c3b7000e3ac4008800503c207940e981db05f60be47d08ded1d9612bc7014011876e08d4051801105fa08e2008c0a31c4208d40088f931b9a0bf46f640119c42002c7ce80a32aea39b42e4803b0446210c453880510764bcc9778081046a004475883a7000a082c17e8ded01ea1fa402b805304f21844af4937112a2392c6dc84012aca559c1a6829b08ae10fc45f817e814708d471080111d6200ec2e4800b1f3a0e541cc8eeb05a20b3c1118843100a0b547368619051a01f474980a301be3d7216ac223107621b49778081068609f442493710b263dec7a282d50d421464077848485a338840088eb11dd6002c7ce803b000a07840f281d303b60e646d894db1cda0d0c1688eca859f3e4c7108235007617243db81db04464f746e688431ef637b4402954b2bde14947298e6c84f310647a24237895257a2008c011046b07840f287af03a6076c1cb87bd045f3b2c38f869e824b0cdc3864011ab1e3dec1db80070b921ac417b8ded1e3e12641788dd31dd5002e0928fa100163ac417a958f05ee38847bd8ded0932562a005c1251f420044736800b10b221cc1178e2105f63bac1a1800503c207940e981db05fe37b476580f5061a0b3a117c00b25de20ec6ff400b802239b40928fa10016388411782fb1dd508be305800506861fc413c400b802239b42e0803b044620fc9a4800b013e0edc10c8239024a3e8466982fd1dd60d0c3ad884926e23e4c7bd8f4500ab1464aa5400b802239b46d880551c42020401a860b0b82362400281e103ca0e2c0e981db28b24bbc9bc95db06960d34148829905364f149ff8843107e20149a480a7014618bc0f787c910223b2c186800a80ab36c401a80111cda04947d0805505f63bac0c082ff1bd9015600295670ffe4bbc3f895da802304947d085c1072a074c0ed83991ca23d140088eeb046a0154ac08db1045e06a211ac0352b0236c202ac0111dd60e641ca8e511e8a04947d085c100aa56046d8822f845e0bfc710422f810618249e293ff1076210c97988050802029c28583792a9621247bd405580223bac1cc83951ca23d146f680f52b0218242e083a7000a082c0f28db10106060405387ff100e201497987e91242210c20080512bce1eec111850b0e923e4c71080410ab2519c039401187320e5472881251f4218941db95810022177c3c0842e802304947d08399072a39447a280052b02) (ReplayFast.packedGroup 6 0x416453b8a9b08d62a3c0978a4787620ed46c98a4709ae154c55289ab0ae207e45398331277d266e36e899a947b0ec41d983b5147a125c1ee9268947b16bc2ce86d307620ecc1ee926a94470ebc1d983b524964a2424b928a8e1f1b74195870e930f1ec43c440f9866a03e2412c13b0d051b9e373936924b105965c68165169200ac00d812f176a27142d7859d171a1b4c50f83af076a261c51189bb06622092511cbb50b5e16745c686d3138a135c558871b87620ed46c9850482cb05945da8a1f1446273457b89c482cb288c38d8909147a29e4549853102c928f65018a1f15ee288a4cdc33129191c6e2948a1f1446135c38d8b8514f228f44cd89fa970b14a42a68a1f1446059457bc85513f52a7e5c28af7144d215639781ff10a9266e1bb832b2c6105965118a1f0d6e1cbc2d7859d171a1b4c1d88a971526157c0b28bc7280a266c54f8a9514da2f0421c843724e92f063e3872f071e24345e0499b8d6e1f1c4cd4bc78f8e23a45e0c9532dca27ea38dc3b1076a364c26b85030e352d262a98b4912c12d360ff87d1066e5bf2511cb8d144515c63e884d7169a15c25dacb8d1446280c1bc8a1f02f616bc2ce8b8d0da60d0401583af00360ed435b812f071246822f9c7cf0bf217ca5d6c137066252a478b4ba9866e07dca6244b18fa60cdc2584b8d96fe2d8e1d783b30aa22d8c21449798c92192c4bc89d912e52e16324864d146126a61d883b50db61b744d44b7f89ae142438d4b79886a2de25bed081092e416a529d53514a52dee24b83dd21012de61d783b120de125c82b4b7187620ecc1da907320ee10d48344b63804e006ca07942f01712d8609d828c96bb50ac6d24b5b83f258fa5acc45308be29ba277c3b1076613ba533c3b1076a1b6c5334b4d969a117c5544b5787660ed448695470e5a2bca5a8c139133d014e0668052969b114c54a8a70909f19344274b4b866a24a24cdca971652135c4cd85f90e152a5e1d883b50db61b7454b4a818ac2157c5404a0787620ecc5034b49aa6a50e25a3c37927512a361d883b51476364c5344a7d889625e2539c3b1076a04e409b834a94cf1b741a54a2b87620ed45128d93145528fe3268d8e93532a046c98a3e933b135c38d49978c92265a2d2c7d90f9a2a92277c0cf08a1135e26b84d30b5e16742d585a509de299c4ce8a7289df29f427789a915192d061f7924496530e344fd4b1587864212579ca9314ee29524cdc6490c9629b44ec8a2e89af139426b899a93532bcc4d4899a95e7134c5338af3135313c42698a6709de26a24cec4f113392c1e721885e9603154c4c34af78c9629ba53eca7d09f6266a526ca4d14ee2a020c4c1f102c6062257ac72d0f9a1d82443c8872a392bce27d8a7c939f1a044e74ae58b924f5a571c5c50d221e5c43b893f1bf92b76377831e8e370ebc56e924f15ba0ebc92f83b10e352b761d783b115775b641ee83eb24f5110e1d783b1076a110c1f092a9092e4aca55cca7b08c625f2559c5c91bc5231e16b831f063a1ec44634ab1875e0ed425192611547423424c92aa8697291c6c98a8e84c30d2c130448b89a6122a54ac3b1076624724e0c65513812a465488a9513a12a7609d93e6902307d49c942c5858a030c3248810952f29046c98a84952b2a942978a9a95232a4429a853b15252a464e6852d1391299e37696ea94c70b5c1814a53a88a009c1d7801b076602e42144a118a9224224efc6ed09fa5baa4ecc65f07620ecc06c845092c3008c00d8072924f075c0e781ac923b194c224490982da52da472d445287122fe716873b05ee1e223c7c0d90f1d11e62e2847882cf059c09581ac91474734317461d98160c220e4c1c9109218749b092cd2d6652c2439cc9b12522e92433cb9705822ad242cc0612c8921561bb905e90935264a5a8e76907352d4ad282b090331ddc3b587c29007106497b47f18b961b122c8c2d70b211e0636787208c3b072403094b52b4a0ac40668078890f151424241c9839201e21e2c815064507266cc871f0d0220e46cc87810e3e1fc404388030ada018403b8043007e4f3454196450762033c11a93eb0c2e1e9434282010f8a1f740e483c5116620620e4c7dd0ada14442cb85a30c3a141c9e18419090e07245c68beb09464aba41cd4f129b236643c087f11006018403b80410086591473b856d0a22036c70e89570a123cba40cd5bd0b6520562f486f92b31200e0308077008236641a580612c8a200c5a78bf090072fc403083d70b46165c3c093cd07820ec440a81b717e62fd45f0880317d120563f28074900717e422a945321091fc60308077008236641a544f58faa17e427a83f48fd3420424c92928dcf0ddca9e43c5adb6255c31783c518c62c8c61286e718710f1615a8c33172230bc1e289288f7714ec0f9937c871717a4376959886970d2c84f838a8f030f2c3f086850ebb194c9e44753840a47ba3a5c9df13b20af44ed46138c2618543e1471f8e3e0f2a398c4f9026e0cc4a7e471fabee1c36043828c8d9715643b142a5854a51e47a846c5a6f616cc30c82ae8d8351ec10081e901da02ac9684581840a160421280ec8d2714642ac46738c2618649f3462f961a2fc45f38b8717ea2fdc27c89288c1b1f8c61545fb8d4212122f0c7b90f561c8a167c0d3059d177e81090cd21a216dc86745838d8a1b2c2d9452598c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8c98196df2639031e01385ab018d110e05486ef10b616942c88131071a135c35a80a905ae2b7411f859103ae009c2d5828906d20e044da4435870210d221bc0db12c1031e1c080c6886b02a416b859103ae009c2d580c785120da205dc0bb13f60ca44f740bb93f60ca40fb80bb0152006c16b8add047e3aa205dc0a9086a1bbc05d885b018d02ee05d80a9004e16ac1d883b30182030c513859105ae110a063c435086e031c05483af07620a76094808720c1031e21a80bb0152009c2d583b107660a744b9898312f2164416b80c70887075c22884398f66505a14ec435076a0ecc53b83b1140e2a7c0638a27145a28ac5188a2908aa0f0c235926c818f1f3405481bf076a0ecc53b80c714d62a34537859105ae0af40eb8add14ca08ac298846b270623b44788861113a0a741d1827106e60da221bc0a9004e28cc4c280c70b220b5c53881d715ba13bc3d9917306e110d651280c1018e25d45038a3a82cb1bbc191415d8f9615d2054c0a916fd054e324967e81532d8c054815d13a210d450181530b5e1674369802b075e006c4d5812f023a2df45b8415d886e02a45a48aa48153280c0b28439015214f40ae8443087202a4501853d16922722221ca1f0b5e1674369815314061adc29892a1143e16bc2ce86d302a6280c35b843900560ebc00d83b50aa6495c9498499025e420221cc4431406287c35b87c7086e10d42b181530b5e1674369816507620ecc1da8a5516522a5c53b8a9329f649d44a98b5708724a1a221c437140605941d983b5015214c457980a90a52280c298874f0a7a287c35b87c7086a158c2d7859d0da6059426b8a5302ba26a454c86490bf23ee4385415d87660ed453b8a11137902a65018a1f0d6e02a40ae8a0302a616bc2ce86d3088600ac1d7801b076a4a8492b92930aa612640978b7a8a1f0ecc1da8a4c88870ec493a415d9406287c35b87c7086e059426b83b3076a295454b8a7715261cb43b08959128e0b244fd8337134502a65018a1f0d6e1f1c21b84350ac6054c2d7859d0da6135c1d883b3133a1c6c0548b29152e29044d1833105922514943927508722d5a054c99d13f61c6c1bd8a1f0152280c35b87c702a616bc2ce86d309ae0ebc1da92a124ae4a4c580849903ee05742a989ba886f26742b68508886b280c50f843508861adc53884371549110e21a8a030b5e167436984d7075e14242219260886f276450f84d71466281c54a8985155217e4400443587620ecc1da84370d2e10d221bca030b5e16743698a1f075e0ec453886b70e5510d6501815302ca287c015801b07660ed421a86b714b62a3c4d58a7716922a6c0978bff13a110d650181530b5e1674369802b075e006c1da9257252612642488b7d2542154c097415382a6280a1a5c393147d054e2d7859d0da615540a9834b086a0f7424c802b00360ec4097906e886b15541d8834b0b5e167436985708697054c2aa802b00360ec41da8497095e0f74097906882a7054c47281530a1e0d2c4848a230b5e16743698a1f075e0ec41d983b5086a2ca454984270a62510431292ad150a10dc34b87f6886b054c287834b1212288c2d7859d0da6287c1d883b50a6e49fc9568435147a1fde4cc846b14d5143e1d783b3085202d43fb434b82a6059450f86b71196296a0a9c555143e14a42a9850f0d6e125c2578aa51356299c26b83b1076a07e453989891206207c470815309720cc41a54571876a15c2287c555076216bc2ce86d3076a143c2b8c3dd24f1143e2a685530aaa288c2d7859d0da6287c24c850f12fe11ac4be450f8aa614a41d783b1076610d479c906f034610ac3128a0b086f10dc007850f124a299c55287d1269a15c2492c00f09ae1f1ca7d895b12a6241c4868a9724b227ea2aac55512ee15344bb85551446287c1d783b1076a249435b8a9b0aa62a944cd923f086a29c45038a95130a1194554499b8d6e14a424d846b148e2a3a492c5af0b3a1b4c1d783b524ba15544bb83b3076224944bf846b143e154c4bec97d152a26665388a8d14da266c4cc497d92fa2d64536497d87620ecc1da8a070d2e25f45258a8492ff0ec41d983b514d6154c5038a950d2e2a4c4bf8a4b88ca29ea4bbc555144616bc2ce86d3075e0ec41d983b5121225dc4659263124a49742868a6b147b2a54a1c48cb82d6287c35b83812a4e1fde472898508c22a922aaca230b5e16743698a1f075e0ec41d983b50fee232c4bb8a3d0d6e27442aa853324b6490c2358435151e1a5c5384a3d875e0ed4931925d0a1a272429e855492ef16bc2ce86d302ca287c1d78a5b14a21adc2989262919716bc2ce86d302ca287c1d783b107660ed453b88cb14b6292c35b89248fef288c2d7859d0da6287c1d783b1076a1fdc92e923f0d6e10d45388a07152a26142318aa88fef16bc2ce86d302ca0ebc1d883b3076a28f449287f70ab229dc5258a55140e2a544bb846514b11fde1d785af0b3a1b4c51e83b30762249450f85450fee29a42358a6b140e2a5453c897e94d30ebc1d983b1124a29a45038a95157129e62318a7a8fef0ec41d983b5096a1a5c5468a7113861fdc4cc4a3d944616bc2ce86d302ca287c015801b07620ecc1da86b70936296c53b8a9b08d62a3c34b8a71025e2de2511c5af0b3a1b4c0b28a1f00560ebc00d83b3076a28f4924924d0d6e124c24d8a5b1446) (ReplayFast.packedGroup 6 0x578ca93429b819e4bda14ac2bb074900a601489b082c3167415a82b914b900a6014896f052a50bc0bb4029842e08540bb93a113e200a44fb829b02c6157c2ce82bb03de03041c983110ff6072c0b0889310c6222c4f6885f073a4cd43ca830d12bd0c4610b8213062227b40bf8a050272262a188c137131500a6014829502ee2824320839e82c3167415d80c10726085c10987fb1126217c3e98add143900a62ce89f705760a6c0f780c102ee0a5410b821527420e4c109831102fe0c5c0148a57150e05842b0834d0ff6224c189434d842e084c0bf8a8702722692014c217042605fc2ce82bb03de03040bb821527420e4c2d8802927da224c1a684df0ff6056c0b08a4f0a8e4e2c31844df842e084c2d24317842e084c188859d13ee0aec14d81ef01820e4c2af8163142e4fb444d85a503950c4e42f87d315ba2a9a188c59d13ee0aec14d81ef0182085c10a817727420e4c10984df09de157c0b1831314ae290c55387330fa60cac36e885f11360c5c0e5831121e50c4e0b1855f0b3a0aec0f780c1042e08540bb93a107264fb444d81cb062628d409b89928627167415d864b27da224c9aa895f26ce22143eb855f01820e4c99a831313d913be26f89f70aaa282414d859d0576192c0bb8295073e189427745558b3a0aec0f78177042e08549d08a5714862a9c0b087d3065616ba26fc4df0c4a16744fb82bb0536285c32584ef88c64fba26fc29502ee137c2a8878c89bf1b340bb439f8fbe516a1a6c59d05763a0214dc29b06ea27da14dc217042a05dc9d084ef14910a5614a8217042a05dc9d0859d0426137c4f889b1141e05840f985550b5643cc1a6829b05321a5c4f6839f13ed1a5e2ce8299053615741c983130fb227da2aac217042a05dc9d084ef13ed0e7e2ae859d0726085c10987d927ca226c44981cb073e243226fc59d02ee021c4fb82bd142e1f7476f4295941e1a5c2ae8217042a05dc9d0859d0726084c4fb89b109de07fc3ec81611cba43bc8918e5f2232021c14a82bd142e1f742aa81cb1116226c1ab83a10e4e0c343e189ed0dde05fc26f8507225d1a5e10b821502ee4e844f845af8b3a03041d2889b0726269409b81cb001e4fa20c4c533031105de71881768b57167410b8213042a448c8a2829121f9153e0078ee482ef05dc4fb8a2113e20ddc109859d13a657841089206873f1b54370417782ee278c2d58a450b3a2984109854e82ef085c10a836902d616ac2ce821302ee0e7c2d786970a9e26fa34bc17706f627da2d7ca3706f626e21cfc9db06f626b20bbc59d073e05dc11689d2873f16ac4f641778426084484d8217042a43bc1b4816b06d61c9c0bb83410b3a57844fb89d3141226c4193853503e2230c1cf8e3f0066171c87c93788b5b085c1098adc8b57085c109821506d60da43d896928b4b04c418e44df842e084c0bf85b10b3e16b42d38add09bd16764f385718ae2599c4b7457181b600622aac217042604c4188831d13d9143e8a3834322390c4e1a6831106264cb2277c9b106ea27c226bc5532581128e0fd899682f30ddc42f417782ee05e2247c659056510fe00d80cf072e051437c83212af628e404680ec80430f0c45e88dd087e1e7cb1e401980320084039418b8316545a245c4bd293111461b683690c3e3efa221c4e116a110e638b87190f8510de32a8772886b17242dd90b0876b1bac2f743b18946123c2458aa2873f1f3476c839e875f14cc29e85391ae50a767f3922b0306412a0bcc217042a1d141b840bb8a125302054c7d7125d00ae3ec8b5c8037006c1d783b11615009e3ed93570cfd006e00d898e80471f8438e401b93f60ca400d899d07620ed4b3185008037258405489fb065202ec1d783b1053a50bc2ce85ab0c8a081405489df0fc61594013828b0036008c03b85af00560ebc2c28bed013e03a4a168545025e05e43a38435047207a40a3949b141a550a21ac0a90fc6159400d802300ee09b48858a0d2a8627ba1d9c7db16550d2e440883c84931ecc3c4418ba5ae23ba05dc9fb065202ec4f740c78fc650b205dc43701521bbc05d89fb066607dc194838d076a0ecc53b83b10b220b5c42d813103ae077c56e89d7047e062c12485a5086a1144063834a886b02a42c881d705ae009c2d584388697135c5358a6d0d6a270a124c34b140e0924532434b815216440ef83b1076629f2124c0a90dde1f8c2c8813110b60ed41d98a770762364c540838d140e29ac5468a71285a270c9e381632625062e21b82d701521bbc42d859113f607dc19980bb13ae2b7411f834b07620ed46c9818b0492110c05482d715ba08fc21a896c888702a43f181df285a5a8c4db89c7139e193422a83f0849302a43f1897b285a27120c5c131076a0ecc53b8a8103ee0e3422181630ff61ff441388e1049214d41bd818b0cf625ea124c4d7151e29fc2358248831707dc1c6813102c61fec41381df06f6062c04f9466888700ac00d817b025e0ed41d98a7706820ebc1d8850f14ea04741e1905720ce0fac836434b81520b5c56e823f0dde216c1d883b51b2607dc1d98a770682135c2d2834b145a2a4c427850e869702a4377885b0b4a0b5c56e823f045616440eb8131076a0ecc53b83b11b262a040fb838d0682110c5428a2f12d62a94326872d018e2734548816306f61fec41888330696254c47588610dbe)) (q (ReplayFast.packedGroup 6 0x7cc27c91b311fe23a44a783ab02c614544808829110a240c43d838f0fa2515ca31835706aa1a54041811b022e083caaa92cf11ae021443b95070f2d27366b5861908550ace2a382b280cf019c03181e8939700c40c1931e93933874241435986b2272484484a920b92726248849320c90d661ac908e938f4ccc6c849c589e6507a4e1c4f90fa253249838730937f025c0f4432f8b8e00dcaa6832f127e2114af549bd8f7217a414d83d6932f170c10e41d583aa265a362c1d50d8910e60ea8438854b0754152461383aa184a40cc1d510311b060ea86c0915f075445749bb83aa272a4b8c1d512e1175e0ea85d6937307545dc46a583aa1a924dbc1d52a1126d60ea92bc93470754aa1472583aa1c92492c1d51b811a9e0ea86a69213075449248bf83aa53e23e1c1d512111efe0ea93448f5b07549c8468383aa2d12080c1d5020115960ea87c283d307540f445278f8e5b8a26ad2fb291d13260ea899707ad079e0ea82130eca1dc431d93910b65075679381d50992159420f87bf0f5a1a0c0ea84c90aca079c210852683cf2dd47b081e709a91e2eab48d9a8ad34f1401995688acb15942b4878b0a023c323c5c5650ad22c622b3c691061a57ec97e8df689ff050c2d941e38b96078a244c02505150eee1868796875f02d4b1c41e787ce2dca0f1c6190efe19120eec5bb00720eea0eac9b703aa0ebc2b285690d9a13fa0eac5670aca12244da8d0b117e079c0f185650ad207540ee89a30f163b1419b8eca934712244da85650ace2f3a45fc9b70d9a0eba3dac0131f851e2e24489b51e3515ae4d18d26891326dc24485d10ad612546af4489891215ae3da83af0f5a14a42b5878b136e3a4445f8f0909560bf46f548bf936e3a442e888bf2aa237aa45fc9b71d222dd47bf456b936e3a442e5856b117e0efc78448bf875e26dc3bf8e910ad63ba44da85290f5a07742558deb117e15942b38c4f0a5614e45cf456b936e553c24a8491075e19044db877f136a15ac29487ad0aca07742b38ee31bb63c1445f8c4f08b245e24dbc7ad0f6a14a41d789b70f090ebe4da83af13723d8a1d7c5650ace0ebc4dd852b0a622f7a4ddc5670aca0ebc5ed853717a926de4da85650ace26ec4db89bf0ad626f44e183af0a7219046b749c38aca159c2298bd4937b14ac298853317be19045ee456b937a14cc2b285670ad62f0c29c8d38937f26ec4db85650ace15ac4df85330a72115469c49bf937626dc4da8455137b15942b3856b178a14ac5e149b7937a3d6c7438f79095a26da4dec4931ef126ee4da8b9b0ace26ec2978c749377159463b49b9936a15942b389b91cca2f324dcc5650ace14ec29a8d54936f37ec24984a91bd63cd46ed49b5936a15944db89b9137614c41c38c94937726ec4dcc9b7136a159c1c389b8936f159c63a89b718fa0e1c4da49b78aca14b463b49b58ace26d44db89b918fa14b463a49b98a6e14ac64749b7936e15942b48567190232242358c76936f26dc29481d503ba06b47438f5a936f26d429481dd2a4e15944db89bb137231da4ddc5650ace32224dcc5650ad614c46a2845715f926de2b589b70a5614b4696845b15e126de2b3856b136e116c7dd49b795d614dc57c49b58a5207540ee81ad1d0e06bca9387b50f5a15942b5878b083a19042118ae70ace3d047828f5b0a1a124463a4677857a19da275c4eb161d26b63e5943293575a6411f909d044a089c169890d12fd26a631c863f0b65269631d864312ed268e22d845d1ab9267636786c70b6523b609496af11d9266e0fb87d32ce109e613c80789333564497992e4931715340b6898a932f01a4ad1499392f606aa4c7c09b0c420a224c5c20126c5262606b802c81eb171c13380f51bed261609295da930704dc18b46c58bca51a200dc01b0d891b0600d86c08fe3006c3f845838036160a4bfc01b2971232600d88c887a3006c1e8473d80361cf20bac01b02e901d600d807492fb006ca26497b803651ea4bcc01b29ad25de00d94e692eb006c9cc4973803650924b7c01b1e4525b600d8e3c92d7006c6bd49618036354a4adc01b16ed256600d947e92a7006c4fa443d803610f24a0c01b2a3d24be00d950a924b006c99b490d80364dea484c01b292523c600d93b491db006c5fd48e580364be2465c01b22091cd600d87349187006c968488b80364b4a440c01b259100b600d802c8b67006c2d9486183ee49923b1c2552799148e2918762909f1ecc342474b8f9a1b9a23ec4ed08f90a560fd829482f31f340bc416182c21d2a401c0cf100520de0fc8836838307fc0e04833807636322d8c0c329e90b9e2d882e68d531f646d2451b8d52146a418c033128108de2e28236904f16f46a3480183f65312169c13d05a51ff61c191da859f195c16747fb801e37923fbc00f1d1d1e560078f028ee7003c7b5471b801e3d9238bc00f1c911b860078eac8dbf003c76146b5801e39a234bc00f1c3519ee0078daa8c63003c7b845af801e3cfa2d5c00f1eb116960078f768aef003c7924555801e3d7a2a3c01b051e16749d943f18c9a0fc2277c1f30aed11f60f693a2837313940dc420f841e11f226fc03322050e7e0f6867a873b1f4c911434da192435218bc33723fd0c4e106935a81cf118407342e78de60b9a188c3311e2d05de19490b4805300a400c80b5003200a40bb82b98aae) (q (ReplayFast.packedGroup 6 0x2043c5471595c258c4389435b84aa1a0442794bb03fe53c41ad817f28323aa49cf8673007a0a2caf1926e82ff095415a8afd0ec61a044d381ff0e2a141c0bf82db13510d6e12a94f10ec60cec34081ff155200f43d2832328324e7c339828b06b62a4a34acb01164517fe191896f0f490ad63f086850ca207fc37783970d02184c12a93cd14a109362298c6f164a270c61d41ff90aa07fc126808729762c8c61c8c6318be17fc4e1424d84aa21544ab81ff18c617fc8b041ff83fe08b6320882483ff09540ff89c10fca09343bd41ff90aa07fc193822d0d2a218415a93af0a121e8215ac2b504aa2162430c69510aa0c9c284915c90b35b6c6198b4b17211a5642a83c6845b21540ff8b2b04590d3e1a786810d0a021c20f869490ab09543bd87e1278209323bdc2550ef61a023d0d20b04ca4eb485c477b934e09820ffc1ff06e6080412a93f3016a07640658ada869f4fac42c932883ff07fc193c333064e2c7a0ffd44503fe13a44308029040258c4294816727e6425c4a041ffa88a0e040ff822d078e58c42948b0f2e12284c9f980b503b20d3c3d0877a869f095415a96db186630a442a8c22845b2cb46498c4102ee08ac11693af185d07fe27481ff056a0d3c430cb2d1882325409b87cd28510d3e44f9631112e207cb8495b5142630820ffc4e903fe2cb44308c4083ff13a43f0820103fe227c44d8893120e4d54a998a13282a2a241a78c7089d349c427484f1165921be1ba886e938b07b44e24b2ba4ce32523d0c1150f412ca6095812d00592c3e3e987cd19352c06599837b15fd2a266148c6715123b3a3afc75f07452bf62699531078d02ee05d850495f3134c27c953117e12bde6cc83c495e742e49058fe30f1700cc3c5431797ce2fd418b8b0c866b0cd4631833316610cd619a961295e300fc541812e95db2f9c586832917c525e64bc86eb07651eb600287ac95d71b140ea4713992a2cb46498c770e262e82570cc5f18c62c8c63296c518b114860ba8520813b075c04e88c288a30b5c2284325872e230c01681e9021a0c9256dd38703512aee377861314a127fe607832d1989218609b8860890f1efc4ff43e3803a0f6a11ac40904690f7e1ef83e3157649041f2925e87c74dd41f18b40817702ec2438d9295830fa49974abf8ca61a5255cc0290b061e1a558d54f0e3927aea7889ea95533aa455446d38b2e168c3694aa9a9e225ca553c09705160a240b7865512f92a9685890a907c2429a551d169153f45bc1f5916695370fac55990b091db23b48624a99a2a645641ee9154952f53441294a9587de45f2549c33b06412a468558de322e929f60758a7c904b1f744124a8f87063d42546c61725ed2a1e51e8320950b004ca65487f90fe0e22540c0972c9525762a2895c94ff15147a64a7d81d204044404a7b85060e2253cc2d70711289637c895290eb21b44668a250d1e21d423980f7205928968439605238921d661388752aa922be51288ae94eb4774382925694e747e490583e523d929c63f2850891db1b3c476437186e20e22537c6130c8929b69db871d0dde094a535c0ad1115238e3a29480869b0d3447196a921ad29a63ee867e94cf1bac129437185da0dc40b9816f12c12996321863b147928a600e8a2894c3364452ed3332931296e20492f6909f1e9c42741d583aa0f623bdc20103551dbe3b7877a94b328f42b24013803a004a52bc4fd03aa0f5252ac5a32715294e37783b294a3267438e4a4f8caa0a3c2ce83990fc225dc2b24a4d8652300a4f9c4d313e527d62e489f4949712ac1ac4a0d86b212bc919401380262832524ca150dea16ca523c5092a1e1402522c7430b651166570845915d9290e28c8f4c8ef71dec2b24a41a9ba3d32349c693085528fe36283d6947b1bdc37985b294770a2c2d482ea9473430c41b4a378fc6161251ac28f0b3a0d6c1418a33933a0c1a518c62126fe26746054a2f9fda3fac1f08ff6945b0b441564a2b8c3216ca514c025028d289e1af80971ea128961af81e892cb2594b474a238eda1de42b24a218cb224340c6828a943f04ec9de47678ece489491683e12441287689a913a937b26f41d993f5277a0a6cb034a1b92ee1c72507d23d141d023604680b89423173c6fa4a0f8d9a1f6c3c344ff8052089c27f4a0d803e25f2505cadf08a62b6a0d6c1d903a206b2504c7b10f4e1c72503c1d102cd28161c583b2940701849b08838940300fc18449ff828e07a2487d2e7121d27ee021945c93eb12ac6f149f1a64a53624f7c99d21892766082802c8d830e5c19181df02821e9401e86c0909b21344ec49e393c6210a4f6c88b09a1279e04e802c93bf117c4ef49e38062205c40295fc929f053c4a749a1ab3e086a489c9ff1402244a3a0c7411226268422a8d05065233323a0c74113c6286c68e49e399760cdc22a8b3c93bf114c66549db8eb61d64953484d909a115c63549d9adba2b424ebc5c72bd51ffe06f818f8066063c3ff44cb9116132a3ffc0331b951d06198832b0e81094630482508a3f559428f87fe93a30ddc5ca49cf873633124a7c30d167521de2728b9c8ad3020c2b4479782e61cce0b7802c87bf0f7cb6c4695a79241821abc41d04690d5622f86a8841f598499f933c83e73954673411b90464f7a08bc11708be115455f88231821045e60d8ac108a6208c60940858e66) (ReplayFast.packedGroup 6 0x1e4a3383c68ea7230c03c895d0ea613a49d8495d866a45748a983e922b124be21894670192257228fc0350a3d0cb68b191590cd24582193c32718720cb45914925861229e418348f1806600dc7e448d5a03a12b48cc48cb965e320c26d8c788ec710ac52184308e3f2574218468396262ff41948c0886d314ec582425984b257441b444d780c24182127d153202e12648ad41618ae20582125cbb717a20ddc5dd41438286227c03c93cd29e23be43d2824b010e0f2c146824f0dd610d61d993f4849753c49e680790286135c3668a530fb60ecc50486eb0d0610d412585cd0c76286a26bc07902861e9477c94f1279a227c9fa824f086a4ff412544358c3253644ce90c50519092e03c87a502864f34a788ef9049e269c13080db113e092c830806100ee00fc21a84d70b961b1c46a89bc89af1c84acd8a5e886b10d454d8a90849f017c9ca824f157616443d58f5127cd092e7eb90a72236092c26f44cf8b361912125c24b22f9133654591a922c21c0c8b244c9887a113a18bc90d0561050e4d3814285cf255c430414380f2036c44f81430992519ca17805b019203349fa82e729b2093c1e58957222e09847e984df21450b9e06d93f528ce016c06480cd09ae536412783cb0ec6231c13082e6828701e40a184d3113e0dcc2649467285e1e9402d80cd27ea093c13084cd17c60c5c09b8b0c899b50bc18e832314f21ea4a1644c98a12050a125d0f504b6429a0a1c0790286092c4ab841f0b124db49e58fb704c21444539424b82864db40a18079083e162445987a50b9a036c44f8fb704c20c741918217147a186438f8b828287269c0a141e59d524ae20a1c07911e2255c465824b04c22a0c2888205169e519c2c4962d03b2077c0f285450f52138c26784cd02861322125d2cd04964e5406685eb28ce1e9421b48f191e2230c9d848f191e2387427148f180f20f1c5a793612982138a465d15d03924d2a297ca3d0a5d230e0e483de91674f2c4f948a38276288a44fc08500f121ce0e781a883cf190c0f3464d866e266a0dac64d0369006e2b8801a8fe315c43f844d983ee13623a6c1ed0e9921660428a1e8e1f1f4c3874825aa7e25fa33cc7d70cf11cfe37c896a852f15c446542598e7e0a5a12bc25904ad13ae3e884ea8fc31f844d4445d88ba4f6a3f0c08500311eb611587ac8f8f07bc58341e18f9207823bdc49b13011d7600e897089b31364a59474d8272480a258c4f3096113d622f84f48cf317f433c4731a22224ba160c2c100551c5616d830085d30ba41b64335866a4732389c5a91399062e230818a8dcf0c8488888c28d832a1c109831c8d5f1254525925c8ce7454cac590a28c5f09948fe45ff8f8e1aba297d11112e510de2698990871b0ca4668410d821a07a212ecdcb28da4cea12cc00504b20974700425784ae00121a7c02912810b9e1a782e686b727fc5aa4357949a2c6a1a7cbb306f60dd460342e7971e2e245c542e585ba0da214bc2df06d509361488984846b222c266422d80de220444588bf09a107fe9198a0d274e0d620a1c5a3090902ee31e87dd11e21cd450a40279c6225e40134085845a02ec04289c1275e284c0ff8143047e228a0a1c085138207fc509869f275e08ac57e885902861c546318c392a0e53343984143810a284c4e081ff0d3e02ec3178afd10b21a0433993af04860334b3395bd003626549cf806f154e0b9438a877b104a4f640a183730e2507fea9d808482ff2cb4649833718bd02163408085042605fc0ff82471352091403782e7015a1e9487d41ff8fc22bf405d8be7161a2fdc5fa834f066e2fc444f850923f105fe04287e11b221a7c34093fd16150216340833b0d8209bc71885ff0fc21a7c3ae87e5010a2c8c62f8c3918c631940fc909118b102163f0875d0fca1ebc3d5869f15fa213c042892523f102161c687e10eba1f943e2869f0dbe2bf431281ff03ee02140bf8c2f192631ac64a8c410c9a04dc36e815728521d3489b417f8d3e2bf412683eb14e2013c8f04085909e033c994823502fe4fec9ec948f0782578c43f836f086e07dc373887318aa2e9c647829721060dd4297808483ff2cb41ab835b040207fa3aec69f0d0a021c3ae8861a2b243a48b046c186761f8405d89d317ce2c345fb8bf5161e07dc19b8861010e52ec5f8862f0d822f8c8488bea90c3218405d8be7066e07dc19d83a5112e207c459832328ee2f8a459c13102ad1f8605d87e0913f02ec5f3845312522fa49fd8b868fc31f8434288ed1c62274a43eca490ac90d3ea9a82050fca0d3a439c87318c5218605d8af890b30d5c596485599360ddc62946e7aa0224a43738b94904b21cc4128929188e31541ba8982904b2e4c5d38b9506ee260a1abcb23166624a457f42e586ae04dc6208c3905ca311a1abc157103e225c1ab8c3918c653bc62f4357961e21f41ab83a08ef70d6c38a845318ae31c44948b988e2b317c21bcc9318820d5c4c1435b964a114c59643579656317a15ac30707060baa12bce7d04ae38120ffd3eb02ff0d5c34040bb84aa4f3454194f106b61d7432a9005056a07fc0bf95352a6210dc01e88c3116602ea0bfc35b0caa0954802865102fd10de1ad825503fe1e9421b47138e2a2b84a818712816302ac058802c86b7095415a94bb06b61dec75485ed00861e8628483de8ec745bc7ea90a52232)))) (q (q (ReplayFast.packedGroup 6 0x28ae10a8a2a942f00640428a169463085451842a5804a0a9251cc4f7147128863778a5092ab28844aa4ab98fb62ae2582c2df06d52bbe64a8c890a6a2e822b5d2fb15cd1166577856b08b10ce619c8154960309249de43db81a60f6a2b5c4650ad5268601989a095fb25ec0d74afbac2a077ca70447997220afc5d1429d88f2463a10dc29d04352be695f91e883832e5c5d08ba303822ad257bc61919f25122251cacd18ce316463c918509452bc65688aed99220b1c62f42a985525b3a570c23f1c39143e287916893771ea44dd4adb806a3e2255dd3b90b192ac671b8e4715531c1c38492a494eb29d49294a9b947a25b254cc5f925392a5697b83d695274bdc225865b07b12a1e54384ad092641da46ac8d52325296652c8031006e3f4252cd00700663f2a14eca5905392a4680390db09364392544ca87251a126c83d4a87a1024a4c24a92a094934d8497d8a48899746648c98493231d066e08384ca8327066c0c987be87bb0fac1ee4a5b8dba04dc89b462fa2ea2acc8554235881636f411a40d3805a034c52d43e987d218ba541c6bb043918be8c8862f22e929e606a8d9094e712a45594a718fc64d7a06ad39b01a9290e14b941d0a8d035652193610b2e035252cc185030e3f2a2a3c54705552936863849522ed292e0ca87b49493526498d8d9094874e6c9b0829722f60aaa0d4c1d903a206a250fc22b000926262a382ae81a7034c4c44987aaa61632031c063089d09263d58248833b1ea44c34195833a06540f44a1b9eea125c7ab4a158e6a1e2223fc7a908fd096672a8ce704b11a9694692a1092e494223fc7b10f7221f2071c47f01c61a924ddc7b10f721ef443e41f383e65632244c61f06ca12244dd48d991b22bec2d94a0d966a30924dfc5391bcd024e04989be93ff162c907899693f3005cb0b49f38c1250024b8c43112e210aa4f5c8e3131e29da207c6ed24e50f8e4e08b9687ab0f542079272859f0b3c1f149e79fe212647e549d399aa0ca468649cd9c3a1412476c085003223b409449c383fa203441b49c195fe0ca45c949a993522ab23afc7cd0ebd26f64de8b2c8e8f0d943a349bd98be0ca462049a9ab962b224cdcba1156a116c5cc4991955a2b5456894ef158926164fc8baf16060cc45df409d863e0c7451e81df0c2e02724c0cac915aa0cdc556497f860a04244b04979aaee2c9a15ac2b506111a96352847e92e70c0cad9830892e310142ac434b809648ea19fc33f0696087a3a3c61f0e8d0f4e9b083d292df1bb458c496b947a0c8a1e9ce1d07a656ac2f483228d8728f418f46bd82025c322c6c6c30b1a1af2375c1f727551ba637586e892bb1bb471447338c964ac2374c6e90fc1133e06696ce86db10f4224436b86d60db4140873286f716a4267424b86f6092c687837919c507960f283d890e7436c24c90068e1b1f2c799437b84960dec1ba8cf085cf340460e426198fa31641bd8b9a83cb4dac362411783ae21ca000c70d26da0b9c00040779922114c6364001800201e407581e50e1a1a24b2280610846017404280db007a3aa40b282612a9e4314504811722b210848cb9199292a464c3aa80768d131f8c288c4210b090b9e03c8001010a1a24b2241e580f2021400080eb2c8a018401e86890a221c3421085090b0a1ea40f282e68a2301e404280012c8a1a24030803d1d521c34210936d0b12466c13085108e1b01e4000964500c2021434490608d5f00a40d084668797021438683ca86b319a48d6410d8cd2409a084c109021907fe0ff8359095a1aba429c7e310a5156e272855a925f172c30987650c8923c680d8491203d23163ed871c91871ee43d58ab09167151471243e987d2460a44fc0e3136d21865de8b5f08a62e02240c51909011d4e53286828e2709a413190e08d13021c00983ca87bb0f748364683810e2062339ce772b32196c14d43e987d22a548ba43e987d218be1f6919489bf18bc85b435b8fb6286a1abd3cf16310c9e3ed878885430e5c52c422392f6279a10dd22b1fea060483d41439bfe23c410d40cb9ffa0604845405182762062000c89f019601e400080510086553c75490c5051a0f2a03bc35706b501460a180cb0002072403c889f0d122c2a000c00126da00040218ea9019601dc02e81652796553c862805115064f3403c89410286227c13080db10c2519c4118683022e30148c091971fb243dc2e1803309be178c2b488c50541000603c87a50002032c83083270b220f1457b94b126c100060a18001008201dc0308a988003454c7e9803522c6170403c80db150619cc85182230ad2210c8ab8805000205ec5789017049e12bc0c191650146457a344c7a5010e0f2c19393e7085616449bf44cd8dde1cc2193c32715d9032e19a80ca82c32d3c497811b8b42166438940cb899a032c03c889f150605840e4811b1615133654193cd00f2032c266811b8086250408d44cd80f21e9406593d512ae418457b80cd0237519c28440cb8ea61a2408d87532796050c44f80cb13fa133453940cb80f21d4c02180770196230a08dc75302361a263c083be8237050c44f811b22ba46948d384cd0cd24642266cb17256e1a2208dc07912ba08443a980432796227c541894128ce22cc4f589570f72456408d954f099a350a4aec7532796466c03c875300864f345418ea912820984a3385109187) (q (ReplayFast.packedGroup 6 0x8cc4358b91018207d43f180c3173a2e6c26d8139001e0ffca51882125aa03942318ba30e3a1ba433e43ff8fc6003c50489a307c50c4615d8b9684670c441198b970732003c1ff833713822e9411f86ef0fc62b742b28afb05ae187c992828a87ff030c5ce84e504662ad45cb8139001e528c40d881f11ba225c4008ba3109204a4a6e8ba52d162e62188c233156a2e5c0fb80c3173a04e45c3886706661394a51881b1042207c46e92d5112e16c41d28b990f265354a6e4233972e07dc0618b9d010a2e8c1198b8706660b0c375829f912e207c0abc13909ca055a119cb9703ee030c5ce8139001e0a3411f822b1726270427294cf2a25030e0618ba5001e13f437687e323de074c9bb856483c313ec5d185f901f72e8c3e7800f03c1030e06184fb001e03ec5d187cf0bf207865cb884b058e0b0c55a8b87051a08ac11f86351725056e392868681f71f940078684818b106c5a740c3818603ec5d380c5173503ee07d8ba308c608ca07dc7df001e3b7a062cb970fa607dc19b83a5112e251c27d800f0d6e20bca5d8ba2818703140618ab4818b02145d185f92329030e5cb80a983ea13ec3e9833729ca4fa2007c647010e03ec5d2800f01522e8c04286530caa2ad45cc8b9115fe07d498c880b1012207c470935506225a2c4af80c3172502a607d8ba50bf2003c043864715fe2e5c0fb83370151030e1158e1d1739003e07d8ba5010e1f043d58647136626bc0078b8b01862e845cc86530cbe2e8c5c884630f9e17e41c98ab5040a58b49e8942f0a0a15142698b9b0a522e9c5cf86b70e5a1c2c0f086d90dba1b5c3138629172620d40a288b92af6056c220894b128a22449aa94051c960ffc062829e888303ec5d28b8b17421eac0618b990ca62e8c2318ab5173650bc5d386b72c5a134c2fc8aff0e22083e19b8b9681f71f043d580fb17162e8457f80c31732194c32d8ba308c62ad4102962d045e4f44067942f116611042698b9d173614a45d38b9f089604e423583c103aa12dc0ad88df11d64e0a061c45708aa2c92010c0c32632008440440fb95fe083c32c8b910cae2e6407d85731741083e57f80fb1742083c32e865b17222e642b9c40f0bc22e742698139162a0f0c5cd88c1036a238455a84b708d622cc5cf420f936227ba07dc56d15fe2e845cd856d010e13b41078ab50ae62e8c32980fb17321c345d3420f810a2e8c2c184f7041d160e0428b76841f07e42b680870f66191c3dc92b10c4a083c5d28b9716e200ac1b989c1141e20b44e88ba6841f021c1078b968ae71f540439487120a4b542b98b910cbe3ccc5cc457388ca07e49a340fb974213b40fc808713620214329864f0ca22ad44cd8b9901861b945d2858301ca4b5448280fb0ae51b960428ab50fa23cca220caff173610145cf86531746021c3d587b909e2110448a93d10b0a13f45cb8ab5039e2e743eb94df08c611ac5c9918f09060c82220c653174615445d387c9080a2e7c39684130a52157c220865f17220e4c32b865b0f56191c5c483df112213f44888b9d0dca25545c94b899736104c2a883df174e13f45c48b9c97172ddc2308a8297130fe42028b9f0e5a5222592cba31507021455a4887910e51524efc4bf057a5722430c5c7150517c60428c61097f02142f842e1810a2184170832913be02144308329164a3372229c453097d2e1628089ed8dda27b25c1c30d18192e063a88b5f023a212a2f1d1532146457c53991648ab7315c6128c390ab6316a02bc5e300ad2dfe03789411102272604794668a931524a8c41f3939207ca034c4c500d1018e6c8806304a52afe0438abe96fb2bfc5d08b9329de2e92433c867170d28563ef85510c8628525bdc7d116f50d3e22f8c4e835f08040d7812b025a0d3a065cb7d1f9a032a5bed04d1fd2060c91a4b7b8faa325a5bccc5f2bf232424fbc9f7057a285a5bbc45f17452dd621184210f192dce047948e86b319bc1ac4a898a4e2a1e3cc82c8828f2a1c544406980d2051a5b8cba1248e2e5a5accc3518ca0af464c434986923182565c66f1595212e4258b968e8f02145ac46a78d4e1d1c2b24b63ab2a31925afc0852ced08ee15e8b9106ea308a02bc29100ae08ea5aec50d133108f62ee823c96b3021c62c8c79051a0af4614434f834a0d3c0ca4b578f561ecc3c34b5588ea4a025a8c7df0f0d2d2e36283d88feb1fd4999484b90962e8a5a4cb490a7214dc5d347518ea231e213ac41d04ea4bda5a4cc950a7a2e825a2c53b176110f6b57965308792d066e48edc967b315c5cc8375189528ee64885f919250d8e04b810906c628ea1e8d5990ce6169c1e84b3b95ee37d259acef11c8a3b52497c7b10f4e24ba595d211207e060c7f24b2588aa3322577d50315dd2c6e3e58578963331746329407172d2c5e62e82bb18591c4e8ba871323212b5611f94b49443288456a4b13810e58e41cc85649443588464b4683803200b451080b883ff297c34181fe9607544ca66941085b70b6c3f04aab95562c0a389c4a52039137e589871309bd2c4e8ca90ab04ce4562587c7ad04a52c36ac682472d4d2c1e4bb8022955303dc24a9316844706c4960812b044528864bd811292ab16b451043a9842a255212fc25f075129465548e06862f15c418b49ab8ae226aa26cc33709b1186e05793f8881f1f8c20742a98c360aa24ecc21713b1) (ReplayFast.packedGroup 6 0x9b43618b070d3d0c462e78df5062223f41c38783001e060c8e543118622173c6fa91b705ba00941128305062a155c0974315a372173c6fa91b705ba186404f8211239606740c3800f258a2a6c1d9869e8623027c2e794d91ea20c446fa95051c5a0e0c00781cd03b246e40c391cb083215448e180ed0ad50c46a6c91b705ba021416fc26d00950b7630c85cf24760d2c00a830529b23d441b08a811c5a19145278334858b40bc0ee84a506a20f848e4959b23790b062118fde85773f6c2be883d0b1e56da15bc06d008208442cb85a105760adc70e852f12d628f401287a507a2021c2f742bb8b42165c0208211218a0ed42f881650a5e0f4c6e187a4856f0214489429f87960ada14ec72f06f21eea14bc0832bce51b4a2f42958a120f1c85c903b23c227d49044233940201ca110c3c72c49083e2618aea83ff521454081aa83c309bc00041c5806638e4af641c18b8e1aec10f41b992e60c0c16e836511c906d601f95110001062e34f81b70fd505e601c85c50add032e0d880cb001d052e27b835481fb0b1c23180a881f7058c9d2404b81fa28b432a85cf01f615c448686c90f661eac0a587890aae107c32e8a15010e1ee4a5a80c3073205e402582f3224d05e63a486c9060a1ab40ff845902cf45d48cc829d1fb1052e2e780fd145a03ec2b8890d0caa52d436485cf0f060e1c17c80870c4a0efc81184a281fb01042e785710732290c07e87ab0f66243407d82a90d920b7c1c187891c5a0dac0eb8a4b060903f66d488248187173c2b89359008e03f406182310c32023c39d838302b62d846db84250752052a0adc24104862c142d940fd808e4d642e780fb2ba603f40428db7084a09b40a5ca2d104a0ac41c08a0681fb173c9ac837b1bea09b414b40fb8caa4ef2061ca9d084a4d642e78571018624343648249070e36dc13690bc8187011cae982af131236dc0e8838702cd02860428751023a2d7a013c22b2969003e57f80fd1746030c5d08027174e1f2c0fc845f106e242c44e800f170e03845cb400f8142052c0618ba1004e2e9c3e580fd1746117c41b890b113a13dc0078b9701f6212c4e08ba50dde5272050c14b0142030c5d08027174e1f2c07e8ba308be20dc485889d120621ec27b81f9001e26c45cb80fb10962cdc5d2828d27ce0dcc1bb822b048608fc5ca8b93050604dc18a899d16b60b34876414b81862e840138ba70f9603f45d1845f106e242c44e8b970dd6030c5d08027174e1f2c07e8ba308be20dc485889d09ee2e5c5b880fb13820dcc1bb8ba50dde2e54463882d0e86091c3d3895481432ad407e8ba301420b1c5cb40a18142030c5d081f9156a03f45d1845f004e2e9c3e58837120a4b540f084f702963ccc5cc8ad507c5028655a80c31742009c5d387cb01fa2e8c22f8837120a24ac96a8903115a13dc5c380a10bfa06e4408867501ce0fdc9b980bd15b5052e3e589ad2a42070c0de81c50295047e12387e081fb03f45d2800f025103f60618179010a2ad45d08027174e047c5ce820f0f9613e40fc857901fa240a08fc085156a009c5d380c31742047c37c8b93026e0cc44d6411f81862e8427c86fb010a2ad45cb8b8b01522df40c58867028a58545c8402781862e845cd84ed023e2ad40da8b970d52242c44e80bb170e009c5d181c1175227045298ba481770ccc16040278176009c5d240bb823e06d40618ba1173613b45cb86a91216227448189470fb22ad400789b1066e2d3414a8b9d17220e6411086370c7a02ec23f824302b508863ee932683c32e4423c934683732ad412a80c3174213b40fc8ba301421f54a438221289e0b142fe88ff120a0f045c88b991f3623a496a878f0f3620441fc8405037e2e7c2958516836b030c0bccb8b1741047e5cd80c317422e2c0618ba1010a2e8c3ea883712162274481887b09da07e45cb80e1170e03ec5d2811f25b6294c4e0411f810a003c42580cd051a08fc5c983e3026e0c641d940fb972e2e8c0618ba10bf203ec99e40e185860ccc1d240c383c206e435882331722030c5ce8139001e2e5c15d8ba5053e2ad4070811f02f2528c40d881f11ba225c25d963d052a0f045cc87cd089e2e9c0e8940c82f3030c43b411f81c208cc5c880c3173a06e435881e105762e9414f8ab50f260a5444b80fd903e04e427294a281c3030c5ce81b90d62078415d8ba5053e2ad43f181f704662e4400789af13820ccc1cb89a3170e26dc3668b9b174e06d45cc80fd1136224c070880f26aa1e7c477895f08c608ac5d18add260a53fc16b936b0fc103f63e6800f13460e8c0bc8373172a231c3a1824712a9038627280c103ee0e4c09c8561112e226c40f88e1101e072c0a884b90976038408f83c900fe03f4b8742bb83ee139c36d833719410a7e0428ba30fae07dc0f080c3173a0aec5c38333053e0e9215dc1b9010a2e8c0618b9d0d9a2e6c1198b91001e0aec4e086ef0de207945cc845503ee0fc20f2c7e313460e5c22693d110461474a4c81e5118e0d7456e42bb81862e74272808517461f5c0fb81e1074a225c40f941083c308cc5c88b9710960aec54141b984662e440f08ab50622030c5ce81b9174a0ffc5cd41e183722e945cd80c3173a07841ffc4d9172d078604281b903c22e920dcc3ff156a02145d187e301862e740078a090e3a268c5c983e303722e641c5882287ff))) (q (ReplayFast.packedGroup 6 0x4204334825b04ae1084847907500860efc2cb859f07ca41bcacd90890a42143418c8c8a84b701c420b8fce80e301c480580432126099412a825b1d52403a132d08104ca41d48498071201616f43ff902884cb105484a82650826423a132d09300e2402c1329093210219a4038900b00863f6c1f2857d107620fc83785930c1623349a48061202a162c1f782150136423401680ef077e165cacc959b096a422423b853108e50c6618c836506863f3c8329029212601c480585bd21021a043ff841520e90d961a1872920c90d0e16e90808633424c038826520150b761f5909284cb09948144071800201c418c82dd18c10c66814831921250b7616e826d201e410c03890290736415404388fd05da0c3456e8c43058e0af4562828d18410b7613680712052424c16e83198cde420216ed043165e325c27d8331211a27346214071a1260214038827904af018483783e52101092e86f958b24a1054e4ca921f167a313c0a9918a83a7074c20594a483b7364454b414182820c720e9c1910256066400c8057800e0b72022c04515f2484a022c045240a125c8f14045a57e124c8ef400b99ae0ca46874007868610941a18dd5008a027c00580070bb20be40ed83190f6e2d4402b83950af60e5c1258b41034755fc34f40578686375404f800b000e176417c857b06aa0c641cc8ef71dce125c3a88e7e808b074c0ed87af03461612003c00704320d92003c21904ae027c00580070af62cfc42188a7107621b40d08319008a32d40028dbd025e2d04077836b00ae0eec7c7436b8076001424b8b831d5d076e1a181db05f20c64005809f0bb215ec6ea8b3f1086229c1b587c1072e106c65a829b14360b845a0436b8686068c2058e3283b70d0c6ea81a306321edc3d781db083610941b543658016027c1b2436b8f0e58ca1a1c09f001615ec18c835d068617641b58e9d14e63a521b5c09f00160d0c2ec857b063201141b581a106f20e4c25484911b7a3e3a1c9c09f00160d0c2ec835d156615ea1bcd581000a002c2bd883310764bbc01d835d013e001c18c8faf1d6a39c414889511e9210747d5860b1da209ec186800d18190dae005809f06860d9618c800706050d0e1b29581013e002c0038319000a1edc1ca87af07320be43c4836b1cfa3b7475d8e5b1d421d64148834319510daeac08005072a0e5c1b58e9d1cf6395c73f830d06861d6465c436bab0200141cb836b061a3aac1488e791cba1d644e7436b9d46391472c4365ab0239c474a82f91da23914776435d84aa0002005c3192afe002c3d781d30a21002e18c87af148e0f1c00543558f821ebc342431985fe0c621a5c045025e0d2c6d44351899a1e8a1a5c0eb01d21af418cca1f03c10c3e18780b504020efc2cf803f02562504076430f807e01cc02f804f03c10b1627884dc8583061425580390ff10ade643826980be078212ec4490552112a11dc23b231505d60ba8484849b182c8f9934e841707b40f88b22812728a404941ff8d1e4b8a0e0d3c51086201441d92f30066182404184012802029c2858f6c834f581c1ef4063a93253740314015802a51420cfc7052ab502762508185024501ee01982670382164ca004057a39e470c0d3807b2376015c04e826f2795037e40a831e813b473c02b90b3229e099406f91bb15ca0f848de85ed1086229c04e80db2b9e0b1206fc19f23a202748a791c301be0b020cfd1cf033e46f41f291c2833f07fc8e1820b237e015c859914f239e0994ad0891b033e2482105c09d229e470c06f84171fbd07fe03d91ba813b473c8e1809d034f0f948de409da39e453c04e91d10cd6017c02b90b304ca16f42f683d9266659346c8419fa5e621149b0893b08664ba204ec0572166453c8e782650b7a01ec8dd842323863f7c20a87ff237d01ee04e91ce80af000418c914f239e015c136808704f2004cb1c405780ae474433585b7010e095403d8fdf01b6067c47e803104da43fc146824d224a263c12e91be833f067c8db407b80f609b41a5419fa3720e6c630407b80f6021402b91d1236e09a40cf88fd21fe01ec042805723a246dc75c914f010e0a345af814f239203a407591cf238619ac15b8c3107ca0a448de912520fe22ba0cfc07b010a015c8e891b72372453c1cd8c610cd6473a03dc34b04da43fc105807b06a20c140d391cb033e0e1c1c08047298e0dcc1a582550632015c8e891b71d721efc8a791cf010e58e42db866b0bba5aac85e89ab055a286464c8c6118a2310c0ef868304e207fc3a796d1061e0cac2348603111a1a6c2ca435180f60c6402b91d105f2068c8dc91cb0f1a1d6c64c8ad718ca0b1c8a7407b80f60d2e18c91b700ae4744134d1cf229e09a4aee407b80f627e418c805723a24494023826d229e151c8e790ff0cd60a44618431980ae1a0216ec0af0f8502761f591c280af02747ef935904aa011c136914f0186473c87f94db224a0a4402b8085186219bc8e14057883a46fc308808900ae51748de409da29e027416e89a7062309b4025963885bb269c04e82dd224a173c8db8859229e4f9c13691cf21fe0a446188b1d0bf230cc56e89df1849027616e809f0b9e08441888041134e09b404e4315810e1a12188c3110b9e084431c8b068623021416e9125236e255c136914f21fe0a440258a0d13b90b762e791b70c320b7418891b70422) (q (ReplayFast.packedGroup 6 0x1af21b1c00506c5038e00280e288ff00145254195800a06520a9c00502a5062e002818a82130014084447b800a29ba23cc005125d0146002805088e7001444f4467800a288a116c0050459114e0028486889700143b741d5800a0752220c0050d8910e60028438886f00143094405800a3ec2200c00513710ffe00289b687e300144da43e3800a55ea1ecc005117d0f2e00287c2879300144b14101800a04021ddc0050ac907a600281e8876b282c2308ade875305ac04a4399859a1ac48764317966217e459740e583ea0392068c0d1062d079e00281e6802307dc0084397801e21bc5b14395842a00021bac1ed2d010dae042865f225609ba171c1f51759005e00b82e30dcd0976a6e898f04b90d0e828904b06d641141a183e513f6411a1b5d05107d6412a12fd2ef108e097a1a1d04b20320d0c042836b20a619b482885b70002553c12a83751f8e0e54209804f20921ffc801439580e20dac829904f0f1a58021bac07106d6414c2108b752c02413a1b5d3fd0686412a1aad14115a50bae01486ef118e298c41682470d9e1b1c52242e9858e515214bd1950bb64602143c2871e022c9a143c9d316d90a16413884112461c1425687550b1908e638280708347210449181fe808b1e744cf4007808a2adc555400580020014115826f009e001c2bd81a307d63a32003c7b70f5e1ef41428085050e027c00382392b02068c0028399052e396c1488ec10cde30c2143cef9050d0a5e1cc8b5f000a0e5c174869f13be55fc61282f505223962143c7b70f5e1ef4142c3551625068e3db83950f821ebc3de839906d6068c7399581289219fc77c8b1283470dac0d1857b000a0e541cb83991cfe395c7288e892892560414382851d3236542d4802505d639ec14b830d1cf90a5e1ca8397186e30e41ba8377052d0dae74b81a316690ba61cc8b5f000a0e5c18689df18710a7e01f82e88347068c002822b07323a5c137829e83470e5c76a82fb03450d86257856685d336a409742e5897a5732170c0c9000238c444042d5884606c2153c1f110e10a960428b8085134dfc4c781b31481096e3ab85bf0c16334c48d92ef10da1a4416a424b92de0f1a11acf1d077d086e3478df6842b001c53e40cb8b5a032a0eec4ab03b907be2e0933a81c307dc07040fb8a6603ea0f5ce312799054e3d3815283c7081434441db800e1d720dcc0071211025e29b809682df05bc172401b810a006a0c5c97f06110576233823482b700a457e41538f66122209fc3970ea5032e377895280cf08ac00289b500ce1332059c7e30e46214c533409783f213b40ae404583da07bc0f88aae802b08c49bf80151ea1006e00d80450c32133c2c0401b816637d400d804503c61c84aba8619042a025c76289bb1145025e54787210276026c3bc876d0c320854150829b06f21a7c8fc401b800202cc6fa804500da006c3b58777083e025c09d8802812f55d451f83de803702cc6fa81e31602006ca6d80cb0461006e0f180b31bea01bc0368b01033a006c1bc8619099e4fcc02287210c4a1e9404b828702a6280c21b9228812f02cc3d282150c32078c0228df500de01b4580819d00360de454d95e3099e4fcc39080db271a032c144807d012e0bcc170821b1096456204bc26f03b6138c04b40cb8e7601bc30c821502b60a3200dc619099e085413a829b01a6578c4c7801b26fd02ce000804503c6190c2e786190166133c06580ad01da08041c4840b0c39032e39085cf29b25a640c540b38c32133c9f981e30b9e0c24181803f2569025e065869f05e62bca022c045040a025c0668399042a5a8ca33800116fe1f8c11880b302de07a41d28504808b0ba45088097008a0a9c0f04045812e033415882e914220ed40f18df506f6173409f94dd04b6011209fc399019a04fc000823f037104fe10a8231011e04fa0dcc06d00de07ac20c81b907120a0430e846f14ee1b2a0f5c215070610a4140946f1102549423d8500808b0ba46fa85cd06f6025c00080cd056208fc1218a1100da01bc1cc83b509a6078c10a8a0320fe566c97d880327ee034c1fc809b054a07ac1b0871d0f8a0dac022857511fe23a458c81b906e658c425f845f0d4a092a1b0c7e70aca1a9c1b0830285d3078c30c821505d2231428442e98c860eea12dc4c3109104fe00080eb12b622040f4813f0a01006e39d83990cbe096c51182e900350e0e118930e864f2acc8ba4097812e536c30c96cf0f4a519c144801d28924fd450881e104a61644284409796a6512404b81e30e760e0c19342e185c2086c4c240978752186414480972d2e51221ddc9bb12ee141a1d4c6192aea0a241d48093040a14021d4d57500a21ddc30c82150f721bd41d4404598ee31045968c5f065201121daca1329b6080430c96cf01d9078e2e58df50b96186410a81e30d9216ca0f1c5cb0b461dc43b287ad076a078c59d82f503c10ed606683168753190c39a887c80ef59cc03b43a594d61e921c9c78125b10de61c9969f06f10e4e042845286f30214648436b801e2d2463e853b18ed0d963048da126224bcc2319338868741141f5905086330c6487085bb21950c662de85c924a50b762f681e084cb1f7c40c8584835306b421281a884b752d42f694dc84af0c1c30e958c80e3420403882dd20c901c6849908100e20fbc8464071a12601c47e78423212a) (ReplayFast.packedGroup 6 0x56409380350ff6015407780ff0b56028c17f825a80ab19ec0c5863102b2049c01a87fb04f617041448697265620ec12d88cd055601542d542ab8abe1584aac4289824e00d417f87fa83170a240c585aa851305641558772831700d409387fb05ee1b8413d855f0ac203fc34c847711ae211417f8dff0d2d056601a87fb024e062c0ac871b04f600d43fd867b024e157c2ae81870a8223dc4528cb505fe1a5a0acc71b04f612442d5849d0aaa00d43fd81270d42555c1fe40358cf609ec01a855f0aba056431882890e3612ac1b588d2851309ec3b9828907da1552144c1590ee60b0c2bb8127051216ac13d86a1076e12f4ace842a85870f8413d41598ee60a242d5827b0cf6157c2ae85bb05561c6c255818302b257a2155c27b024e172c3be959307da0f842aa85770e32018425e851b09110a2633d827b093211c44688917116a23d445293730c62157c2ae8d030b5e106474f871a84f71e54aa7812684b716bc1c68696845b11e49de84391965071e3b887650912130c1dd418b85fa153a093c1270b4a19ec0e3818b045a16ac12d8795095e37543fd425b824e19ec21081c6845b125c116418b838e049c33d818b045b10843ca418b824e19ec0e385a5031618c411687fb2642228497983fb083616ba116c1270cf6071c2d28dd50ee616ac1e686de838f16940c58631024e19ec38d81c7045a1e5455088130b5623cc47b92f3114a0fec65a93210b5e1a5c3fd80910422074c0838881000108b6093867b0e36071c0c586310b4a105c6a485ae838f062c31885a50eaa16fc093867b09521e543b984170b5e18ac33587f6824f062c2d28631024e1c6c3aa82ab0f2a09ec0e387fb095a060c4f18942838f071c2d587550459049e2d2818b0c62071c2d582c30aaa096c34b82890f2a049c3fd8107071a16bc24084bd07fb15dc192c3e10ee50a26209838d0b5d096e2d2818b0c62096c09381bb809e1e52093c1c70b560b0c2aa85bf013e157c2b083b7264212bc19288a1114a146409388ab10da248c6a686e1097a57ecaa6857703762d9a12dc5a5031618c40e385ab058615542df85630ff6041c17c854f0eae330c2d7812709021b8425e825b05121ad2161c2c30f2a0fce1f687728587104c16185ae838f071c3ca83f30b5e2a84209871a87e7071c3ca82c38ac60b0c13dc04f0d2d071e01a8df883770cc427d81bb038e09eca679506871b158c161cda11be222ea13dc5630ac2330203dc70500f508de00c846f264a064c464422d8abe1574237817b0a8608b49e2418b85861e541c687fb0ac6157c11b818b01060ff445d88070b4a171413d8497006a16ac71d817b08dd062e0c5867a846f08dc2d7438d858608dc0c583250b490dae45281831aa10c9633d85af0f2a1714257827a858708dc0c585a50b9a19ec2d782c3083e1c6a161c55f0aba340c45b88f72aa21fec2568e9e846f062c2d2867b046e10543ca42378ee60b0c2af855d046e12a415588a9114a1d6442288f70a9e15040c187fb05f21a5c7d287f68587106438d42ab8abe157411b84a9201109ee68188b12bd109ae2e382632bd908b642288fa83df13f4222418b8b4a062c2af855d083a109421186b50b5e1e5438d8403095222dc97988f7114214fc9908cb50eb21fec34b82f90a9d022620e86b50b5e100c04486111176217413d828f2c71062ea6d85630abe107497d8c69046210949f8415787f64b840f7414b934a0eca07cc5eb086903860e180e48017021462c800b031630a463c8beb164e1f5c070833303ee225c44d8899103e22b44288907125603e433c85fd02ae052c633826b18e631dc11794dd036e0f041f9962302a903e60428c790fae2c9c070889b120e225c40f81f70666055c0a58c7318ee08bc0db80f918f5062e63c82c317d5002e62c859d1852002c0c5808727ce1d1c0428c79047e006c1b48b648317062caa793d48317062c9b2832506d1062e4a48368801730a462c859d0316284c11682ab06d626ac1c682870e42134c6d692bb0766002a1b5c08522b245841bc939b0036458c3348c78855702143a38c7918ee13a411f845f06d25952116ca13019a519c116826d015a081424382ab110108b603680cd28ce08141468839217a1ee43d5822d0b0e43142824325819a08fc14690bd0f720c921b4cc3d06522c9a155c109060d062e1b9818b051a0aac32e865904c20dac0b584ff06d10dae1308201019a5aac9b2418b86e603341158243047e09041b582012a5e0804594818a86d70dcc042826121d61cec63c8c3d164e0ca454e801b05062ae43c68b5118f614a463b83c712ca379a155c0cd051a0aac00d8b5686d30334146836b05550c96036806f0649002e1b48329168a002a1b4c36916dd0e361c68b68896f170c6e2415382a60efa25ac087055e58e2068c24301a1129660083b2877b197415742b598c62c8c63085f31871054ea07942f053e054c2a885d12b7a50bc15a83bd06ba2af45f9846311a90ef61ae8bea856b190c2a885d118020ef4a178019056a4c944a942b5a85e166c2e885d51b520ad20a9c6430aa21744ade87df0f0a520c2ea83bd285e58e4afb89ab150a12940a98306894b58e46d489888947004c0394005800a18b2049c005012509960028264832700140c9420f800a083a250c00514ad06be00281ae891300145a54487800a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c81a8fc520221fcc800826d201a0a440928950822f00040368085008640dc33783ef07ca40ec81982352072045c2108417207a148481a850d1915045e1f290330b6e0004036866f1f8a0efc027859720020f5c15d8b4f0df6088204bc085039a08041a49697231501f6144811f0d0201f470e9333048e0b6a03ec8ed00fa0c543f2850711da01f414483150fca05fc08f8117135602144ee898108c2294203ec117012e2a2c34088ed023e0a24a2286390c7e01f204bc6810c4a02144768981002a05ac5988c9b18c6314c42a81f50f9a217c397889b2886241c294944b02fe025c4bc416b823e05ac98492dc82d705ac08f811705120e0496e88c714c6185412384fe822f045c08fc8ed0d3d045e1448085022e0bdc0a094ca822f1a0408f82890b960a5417883b9022e09bc12388ed0c721b040ef95410a0a107c20c8919034d0a561448085003200f4057833b12a5047e08b87150d020a2408f826e822f045ca9586f70de61f8208bc28905ea089417d83210dce02bc08b428991da0cd213dd29f0eae4a82122c139264505061228140804304e40fa802084eb53b41c084508043115c010427380364f9a131c4931f51087e30483ab043e12dc91c883a84bf19bc3368ffe8463016c02e847e8447098ca9b4207889612920f9c11d0d29072e042806104f106c6a65805b038e11fa0d6c5c313ae1d549634199810a00640694193a45e43047f381c1244d062e01b89d71086205c41d88cd08da0f3c29a931e825b081c0f440d182220c1a045d4cb03261ed203ac7e50629015e147859d1219005600080150316015c3be87650efe01d417f81b1124e030c1d494db08460bd436682ff0efe1dc43be808b0d3e066418a96388117172c0f94075811603440e5801500ae172c3b8818b281e1b2436683c700ea12d4498825b232101d600c80748117034400a80570efe1df40c5801903b207440d6808b02560f2a068c01500ae1dfc3be92c101a208c43dc82af0316006400a80570efa1dfc2e581b1258a034417b812d04be1b0418e8617048a088a12fc7650ee20926137805f161d08c600a86c9002a015c3b28771077610dc2e5818b00322ba42d940d1802a015c3bf877d03620bdc02b80150b961dfc3b2877103160064a828af701a20eec364890c81a318642e587b90d3a034451541f3803218ec532896c8397005402b85cb29b608c4a8286a31456090c1374035806a0b8a0ddc03525e9067601a954682f300d40e540b78eea1da41dd405782f229a42ab818b00320e1ca38819d00ae1bc40dd8557070e51c442d8179293a55740c580150da20064493896d0e6e188c04880b712a5015e00a86cd0d3e0924a0783c703e606742ab83870316015c17f82f5035a02bc12f827301de24c48e9903b23c248349048ac7058109ce02f896084bf5aacaec96390333259c80b915322be12ac62640578d3e006412f8199032204ac02b425f84aa0a52124c1f3002a1b342ab8255281e1ceca8283a905ee0a520f9c19d002a1b446a7419d8aae0e1ca3880150d9a062ca0781b1258a4b0417b950506421a7caaf86cd078e10bc9bf84b5126245720bcc387291500562ab801480fb1cfc281401580fa00541c38308802b545403e8015070e0b5200ac38700fa06741249023002a07cc0c5940f0e9205ec0d881ad060a5634320827508b240748cc917502f2463a124c01503161904b1c41f3a7020e14a6d81b0833b54542e7807d00020e1c0ce89270c7625b203ec07d2a2907164ec86e680fb0e1c1248015038a512403e818b04be186c0f9425f889e112420e92c083e700640308b28838b00540c589f1270101f60c5801504be58e40008255281e05ec0e2950527020bcca6d94d900fa2b9c85589a11fb107160c5801504be58e4000940f02f6512431d8643070e04b477a8ae7038a0bcc8ba91992326143c2548c4c838b095418181c503e62b9c26541f3961a07ca0e2c4590c5e105421181c484bf1f741398ede802b155c1c395150492097c06192c103620abc17995050029097e0008557070e09240c58019061225d41588241264a2ca212dc35508c2118c64841c780ba532a0e2d19921563f648c485c7038906ee0578b28831702d40c541b3949a23c4863418b870e0ae20acc4d306ae0f1a0abc9f70b39049e9fd8378821f0b7c4d340ff89a61c841e340d784da42aa051c81f0021009e56286dd155a0cc437d81f9010e15b44c880270d0a1f7456b8b111599009e2b68ad32c722b9c013896481133fdc3358ff88093035ca0940358dbe056401a803d0ee609ec0448049024e15dc34b806101fe1fec413883b119a028c2d584bd05ca39dc085810f080a01ca07fc0350002532c357834b01560852044c0890375023e52e8a7881131dcc07f855501124d0c38b4089811e1fdc01a841d26b2012404380890b42055c074806d152a15da0abc035018658e431c8089806a021c06194db26b2049c2e9855d02ae0224a5d96b88113022401a41578092049c042806d0c8a071c2bb408f8456049c01a82fb0fee062c04782f50c62055c2d7937f131e18840d994b50821055e335815683171ad431885bb04be19ac26041598aaa03fe1f9827a809300d407f8049288e049a07fc3250f29028e24c847080ab172c3b8863b088216ca01ac127006a1fec02a82f70dc1015633d818b0c62) (ReplayFast.packedGroup 6 0xa4aa783088053010caa7804f21a600a405a81d28053000401d87a5008600ec01c8553082600a44ac82011dea013c1f18379032500ee0e3804300e6016c0ca8043007201cc02f804f04dd00e601489592a4d007e0d189d6801b00348cc954f01ad00361ae803b203a00e48558037003e46448ac814f0b8e1c1c3bd918f0d620c1c16684a71d16275c19f93151076210c420800d01e603c497788171246220c091858d0d7e0cf444381f128aa164c345830b112e226c12b887b02f2447418d829904fd00e609e803b203a007c8c89159029e1c1c2538069007200c48ba8fd9232a159c8a382ed22d20274210919280d30d7400f9191007640748ac814f0e0e253c8a382ed22d202748c984a701ea048c0c08fd9084201a48ca40f5803e464401d901d22b2053c383809d2326129c40b893d0b1a1d5c8cb841f07d100ee01d82ff22b2007c8c8919523321c0c01d872105e600048a3801f232209b41f390f723020c3406f8c4481af007c1f4403b81ae3c4426f803b215646542de801f232203d48cc8703027e451caa6893f108a1e4209fc01f2322465407a91990e06465c26f803b21560bbc8b48757130e265a07ad55f01af137c317803b803e0fa400f919101ae464c24f803a81af035c8c784df2156107c20995510b364e7428584212312465c7ec8fdb0106094206bc01f2322123401dd55f2331007e01d954f2332035c85585c7003e407401b820922b2465426f88270e0a210449181ff231e0efc11a85cd052e465c14291930842104c7ec91890382087c2a2832f19ce451a06bc04f0077456400f901d22ea00ec8ca80d7228e03d48cc8361027b4d0c87b40f5803e407406b91750076465400091750072095409f806881af45d401d80d705ea466206bd175003e40748ca8039095e0d74034401f827a00fc000801f01ae46640368e31007645d4aa8859b01ea1a3c348918f228e4e3c464846f19ce0e9410083c881eb007c09e803b22ea3c448cb803f01ae46648559159232a036c187846f06963f642b480f52312104c265413d807e035c8cc91952686013c87b915922ea418438282f3228e0c345718daf231d035ea23917505fe00ea00fc03f00e600fc00f812f061e135a01dd0ab0b9200ec1db84df015600040f08e3100be4184a6585ed09164d8483f80db019e463c21980d71fb2519c4ea911d0036465c5599311092e462428491990c42267206bc1db042902ae26f8185203901a6034901d20c205a48cc9159030a084410c80410002035c87b813d02ce08a48b48061000209e40558287140a0982055c97b0402583405581cc82d301a480e9159030a086417a800101ae059c87b406987d241846d3806923320bdc17f800b03c20a3c530906080d30004036803f22ea4564718870520c2086c85580d705f20bcc87b914701be0c34571918f020e23246de806903b605a40d7421ba2b2086449d81e11082122c491821b231d04f68ba83e12302018470e83c504f204f41e887a4845345d41b082ed228d06160c290ab22ea46541f69191064e12648c7959b20c1061616e906082cf08ac1379147008246540b3818505f646620c2c3612b0e45d20b3c115060a08ac137813f228e0c34aa7917507c2460406f8c3c827f174c09f804102ce553c8ba8499231e1a8483080612b3612f403985e52b3a39dc226850082cf04541df8712827f451c13690f7232a456408a813f02ce553ca114167a2b2465413690f7228e04fc8c9811505f645a40c28167002a003a0b3c2fb22d209b487b9159228e0c340b38229118e0c74493839684531a7c8ac416795ba30f209fc115233223542b340e38c860064a6e96390d920db420a906080f30ffc0f3405180a201e4321863b04521cfc3a4877d0f060144320854b0aa21064212841f045200a409f86430c761dac3bb82a10552299437880e31526077c54d40e395ce038c0b342a995aa2b84a4d894915ce0aa42008166852b0d3c8c542298c8618ec114878300521df41ad869e80a31ddc3be80510aa2291a028c77d0e4218ec32182290f0600a40288a3d0d3d08a62a88229083e0a260d5916b15820fbc8f242298452142211ed607161508a63c180290efa26944624149837a0524a314221810a30e4591867118c1073644080e902110726020822883574cc42f391e0834f13f430640e78fb2039a0b5c4831c3a56320b0d5f31865049672789d6813b129c04e87591575048659481aa81bb0d648d540a78402264a03fcbe508ae31b201ac5bf0b1a1afc3aa868f2519002610c96ad1ff600cc952893b107e4d24953866b0b86556c9a786fb227e002492b872b15660fb403081c9253600d4a6581610a1100d692b821900e21264137848b2525002610c96ad1ff600cc952893b254e19ac41f934923b24a1c2c5955b1086201441d88471ee6104c95081210eb648c4021812500e2060c4b480a701b60374004807f00e600d402f823d2225049627d929b0df61a0428282ef26660d1490041219ff64a8410c8033254a5ab449d8843102e201409280710306029c0068120824b08649538ffb25425ab401992a5127619ac41f93490b161a0421881250a7a0c3c5844125a54e4a94335868116d5045e81b81252062045c80b412587d640fa08bc35d022e40fc81b83e513f640ca08bd03f206e19bc06d80011c62045c82084150846)) (q (ReplayFast.packedGroup 6 0x1f3435b84f314b502c604f8c912c7231846218b2f065207dc043801304f22cbc621822b081e320c4658b02813f318405c839b0fb2000463c809f018615b40438b2f065213b462192590dde240c47f8901293a207c4709355110a23a44148c312c72294c64c80f30d621acc35c80fb18a2420c397874b001e04c4166951b06a606f4149819d0162126c98640b180021bbc50b86f105b202c4100965d191605b40a081450792153409041419432320c371812a82634ccc280872081f730c437783410b225acc16b813119060c7c11580fb027a12e43cf86e30282322c3a288e325ba09c400782a3037e0e7a0a0c5150a2606fc18982a2827b11a423589eb191503ee3cc872d0972322c23489ea81e7021c00080c318c202e41948c4314a6326463c809f0dde5274b1c84ed24b2240c46d839b297e03cc393872f08d2314425992dd054903ce2769259120224cca5f8af50e5e322c62882d713d5030e6308c97221202e604b80a398f2027e29c8537013e003a04bc09709ee2cba04bca171bce4964b18800112060dcc057881f0146310cb5982d7118e320c0a0823f2c72057c04b8443022a0c0411287972d2e09d41a440a3965e49640518902815f462c628801506ee326204fc01519310236630918b06920dcc1cd808c81270cdc049408d98c202340eb8b2f1cce024e1948c970b22310a046c73b18c2285cb4b8c430656325c50786cd218a03ca024c0fb0f32059a023c5a1059d0096012819a804f1ca40c28047010a027c3318681109e1a1409480c30f8a1f943ee94db004e27e479e80b9011a21fc212813d06de10341cb8aa313ba5ae40078aef246e48ac8ea81910e124f8c04940278e52009c006807d2229009e3409359010a006419d8047030a030c0578953084a107434287e5010a5ae409489dd109e50243ee868100fa05ac0138b170316064448e80491b2209e20c8d6b908b65b041da418ba3f653bc2968c46830b1ca455f41798e8208f20bbc70521c9018e0af806280f31dc403c416b82be27820b4c4930315059e26d824480431394010413d8ca60662050c7b10141042e085813c807300e40004017804a005a0afc05316bd052623985b282570834126410f80a6277a050c7a9041d022e02980a080471f8c1ea401d811600740878148803b0a7ca65805f003a0bfc0f0401d8002017c030801d002a006401f812b0a1214046d689ed004609640b58303044e4fd41bd88d9273904ae095805f000208c400e801500324ff410183cb0322511413782271cd5043e99294d9021e45cc0f04149a9964c9400994d8827f401c133907c827b131c52a94748247118c0064109ac72021c542410195ce003207ac6cd03dd03ce3ed89a50775037656580dc81df09a4adf40ed90460de204cd529013207a2049cc8b010a2b3a005cc970a4a318c005965a80d313dc0348ad1010a002c5bc406981b62bb4a9d96b8807700ec5624063ac762cba029c00b285e002c043800100a613a402c869f01ad01661d98dad1111002e043828d00024d0c005805900a655e404993e7019a09cc147806301da272403440edaaf204dc04283c714762dec9a982212cda0de4b2c93fb069101a62b8800111020a3c0438273019a0a341158093001601640299579010a036c12a8205020204241ec8b6518c2326464b82cb03ee05dc03484fb10ca0ddc35b8757160621d2031c0db0002095490a90bb0b86087441f886916ca0b2a02cc00b010e00040298273010a2cbc34f8b64801700040318b2301da2cb4599828f001614dc274925912060214597845f010e0a3403793430f9226349f382710486090411580cd04e615c412a89fd27e60294280800f0d2a0e94880847516420d7c1408a3503d253cc4968115119203bc04484ef13da00cc0df81bd02be0f0402c95d681db0004043828d048609049f380cd040a519c0dc934301e5018e0008087051a09049f380cd00c603d410081b901d903d600080cd00c60a3c0058093026e021c02982730ae2003c2058101040a03d45b289bd08be11f2080c101110103d60428c9118c232642f884ed1251018e031828f0016024c09b8001010e0334029827301ea4fcc00740f5823a045c2f889bd0dfa11f2079c571016a00e45198a7b0601018e147800b0002021c1468243019a014c13987e328ce50b47128421001e08bc031811d047a1a342f84093810e000402980f3188a30e407a839b163e021462187d7019a15c40498c4108be20dc48088290246045451c8131187e1bb41d98c47027a003c100895903d104f629d81488247021c0008053010a310c0498c4108be2c7c27b828d268603cc6228c3901ea0e6c9f38271048609cc09182cd027a080423a800f146a0d1c61b413d859a021c0008053163e021462180f3188a30e43eb80931882117c41b88ff110a01bc07a839b27ce09c4066810906c625f422982810dda30dc1d996d1188d048e58f828f060e0c0435886cd146a002c6239397186d024e043800100a60a349a180f3188a090c9f380cd0ae20814207809311020424080830706021b3451a80c7071103d6043800100a60214621827316c903ce043800100a602146218b1f04e6570c5b240f192b6222c0f440d78a1206aa04ec7d30f9e3182034d50710f2251427d94730e1e318201dcc39058e310a01cc21701d602b40e64029809e) (q (ReplayFast.packedGroup 6 0xa2c4ce861c8137009c517409383c201fe83093430082021c03f405b805a36a4585809300b62c2c000949b0d3d024e02093430a8d016e0168da90002016c02e949b0125016e00c94cb007e017c02d82b3077a123c4f74093869a0a3c830802d07be134c058803b0446019c4d482c71076287404992ef12a21924b79845d18b622f420788ff290e2bc2033cbe5002d017602e8c16804f009c0169325007a41840438da912fa58e2013c02d004e0ada02ec3dd00cd004e8308b0b26860104016807300ba021c00982ed063a047cb1c4067982e415c1f29062805b418403380871046014c05680eb01d20004036806f161638c401683d9012e02a434f4097810a005c02980cb13da057c0878c5708aa156a033c7a500ce4d0c0518b0b02ca17c404b809b00ce028c3d2934302ca2c2c2f8801b012f442c830808702be043c4118c57184a1154af28a1d052244341f0910e80cf1e94af1800100da01bc12a808501b60f7c05d801b0172030c1bc820528ce50bc9b280c9015e10a42a982e100ce4ad4137835127ea094a033c205010a09bca1e809701f2019a04bc5052b52025c06884d0815f036c00082550176006c05c80c306f2519c064942f2bc601b4042841927a238943d380af0a4638c41708179119204443698306818741840438822817702ec04dc25d013502ee2ef834d00020954830808501b602e400b825f0cda2754899409b800238c4215843100de0f7c53f809b0ec62e143d040b9869a0c6450e89d5145d02be3d08001040a4d940378b0b20c2519c5a78e31019202a6042815f02c2027c15e8a2518c6315c9c48c5a81471e849a180a328ce0b4c17040a38d3e2c2a04bc7a90f621ee437c82730491024e1638c5680134394004800c811b19ac04f404598c605841cd804480ff0a34251404983d20f640ba40458c9619da010c90f1f01005e63c8017165e01fc641809f09b2318200bcc97008a31840108c91165e01fc50b808d06e6012404b801506660ca464c8bf318860ddc3778c510de2063404982eb105a231c00b81df044e08943d387b30e86091c11f83db141213240a44049808a00840248c90811b318403f8c83165e008464884e1013e028c95d4049802a326429b8c78808b0084648800f1f16318403f8c83165e138404f92bb011a025a010c07f19062cbc09c809f09ca02a40078049285e1f7c2a88ad318c2008463694ff0b0a322c63c81cf02c604742998171008a1f1c049918a81532cbc03f8c83013e29c464b8e6718c1012664c8b2f00fe320c04f800f18c20d247338c970092322ca7f88b3015101263e6809f165e07b41d1889b1122225c470807f1906012463c40a995a60084636407f965e02bc03f8c910152318404f80b9002a12fc64c8145012631441bb94e318f102e664884f7013e049c01540a980fe324427b8ad304b602a45f980bb18c102a603f825b15a6324427b81f9015e027c00a8c990f962c6c48292d501ca318406094df18862b84618407f98c207dc057940f1932027c63c807f06ee31440548c97066e13cc35b8ca10dba02e2054c1a7015d01fe057940f19321f340fb809f0746225c44a8947126601fc05480c3192e1f8c2a48c8b15ea1ac40f740c3866e149c2798a86815301fc057940f19321f3404f81f7074622544998897128e134c27e8c97066e2a2203fc0af281e32643e6809f03ee0e8c4499355112e251c1018a190a62322c0b694ff034e31b464b833709e61adc16487110e1e1e6436b86d918861d7c0a285b703d204ac77e8c31019a2b4c03f80a8815f003c0578c9918c2030c6218329058a31e2061c0af1932003c04f8c6128aa22544998893110a226c4158c792d66030a057c00f015e031c63040f383862032063c0f5192231e404f84ed137e420c1948c5101735acc62140af98f2325c007809f023a13cc0578c43066202e440f8897054e3182057c0c719221f7c64b80af001e07b404f80fb18c202748c58103074614cc44b8c8b103e03ca081cb43096103ee39d96972d2a1ff41dd817322e503ce0a28c9709e6003c08e80c719221f7c057809f0e720eec323813b15a60ce45f98ae1064630c4115895f26aa224c6308337054d031e64b800f013e31e4275890b113a4cf463040b986620dd2057c00f013e1be43768c43192e04dc1988c61054e225c40f89c518f1027e63c809f192202c40008c61018e325c50b8b2f066e13cc057800f09ba047464c811708161ed401f8dbd038a00b451286d5020602e464140af818e325c279809f192202c40008c61066e07dc0438a17002a080c64c86b701e64b7462880af0e5e199c2ff86d50a5214c4a4e86f119160ebc0b6840d024103ce04f8c910162000404387b10f4e5274a169638818f02c404f8c910002021c377949d2c72031c04f8c91000202c43778087293a58e41178c830de2294c0f28c6d07860f4c63c8c990fc6268c00782a5069214f4079834320d60e2428d82d7027a41a2079c40b007e032a058c0b1165d030e0078c990a7a31843e6834903e231441c4872f168e54741cc8760816302c4007809f192231846218a17065231e408e84f1022e0dd426e840b0f6a00fc6de89d9103a326401688290206111c7168c8b2316062205cc74d088e3e12058cc43016202e404f80c7192102c662180b10173325c63c8c61165e0ca40fb80151932) (ReplayFast.packedGroup 6 0x5c03d8b790faa05ac0fc8579120622b41ae83b7009e553c00583f727fa17e404685f50d1a02940048307003e4a443568111090a262c152407b804a01a40268085002e021c000806d2bc608145a7807b09420f5c05083d30d3e2d9413293f480f70094a3382e101922d3c0348157010a005c000806f00b60edc027954f00164ff45b2830705b2044404b869e80d3021400b845f08aa2de45a78390809b05ac0428017004a0004037804d00d2016c03d807d252e41e42fc808d029a0e4c022407d810a005c3d28159029e162420f868c80f747f48f583e7035501a60428017000201bc0348b651dea0a22034c16b010a005c000806d00f6581c1e985e90d3e571c011806927ea27f203dc04d02d6021401295e30f4a2d3c0028b7909ee0a9483c404d82d6021400b8087004a036c08a800b074e0edc02d8289009a2d3c06792f716f2263c27b87d5147244e47f98059826604d428f404da6c20f4c0f0869f05fe1c82012c085075e03a4000806d010e0214012804d08464fd420e8a9500b501360ab80ad072a021400b82a50d190096056816b000201bc0ab8085002e50bc026802513fa2d9402c8507144a55e2012d42f009a021400b8b790faa003c105845f0af2242c44e8903128e055c312801b029601f403d80248103036c85b8fe1031e47c2012c025184a30cc1d0839d04761ff4610407d8c960af4b3f8c6280f705fc0b0864b0e6659fc022404d89a60f1c12595c68097043c61c402b83fe233c1b340258fae0274631400b804a011c026955f1dea013c014800b00f61084209807d00f61d5c8728ffb250e00ac2b4400b808e0d74012804d009e3bd400580810096011c1ae80252abe0134027800b1dea10840408413013e55442da8997107e4d2431985930c122184941870523e102060268ef50842013c209807d9ff2438c951928501061e2c015c0db0361002e014955f009a013c77a80c7085a022400592a7253e438c418818710822684447808106fa44f41a0937e8017002c027804d1dea031c014802b00974384061800c8057557c0268ef5009e02240048fdb1082223c491884311f227fca0086070c0a164caa8859b0b6a557c430802b00fa022a015c4d3273a142c54c8187032e0df41bf8543071e0b1c025802a81133f447fc89ff01120032063c0292abe013402795510b3616d477a8417018e4a9c978929f250a032c89e821d1076210497989232b221804285939d2521032e0268ef5253e013c978955f254e105c01495510b3616642da821d1082248c30083ad2521031e20b955f009e55442cd85990b6a031c872841721b2437c980891f1246032c85080d121b6124c60f40d1882e0eb2065cb5d1332436c28586aa818f265c4ff883f269218cc304807d250502c68ec800c813f4a9c7fd928713e6439204ac00d0cd63742045d2a5253a1804947407b93b609ea005d55f009a2ac477a8721001a1a0404f800b13fa054c1e34025808e0d7404580252abe01ec94d804d1dea013c94c92971562437417791c10d2202547f98fdb2ab6003204ad0dd2532108494a875510c101eeaa8859b0b2e01ec9c782ef266611bc02f82371426094a03dc04f00f606841a5407b809a3bd4006804f2abe0024063807b012a017c24980b12b7d031e20982ef034a55442cb8213009a06c402f840b06a2094c97d80cd26c2519c5c28508812b437c94e91fb253e3fd40cf826a80f7436c94791f71fe24a44946875500f50096012955f09a61c82012d55f09a6084c02680ff09c6031c04a8107004a057452487a9082615fa063c4d3025e03fc04ac1a52b81022e17c81e080fb19ac006405d827e045a025c6ff0e021c140dd4047809600340238013007f00fc02f8213010e17b4a4c960701a604144e380532995012e006804b001e011c043905b00ba04a4031811d011645fa02ed05b23ba000434f823f02d604744bc404ba3ba01f400a80c724aa011c006808706f64fd402e9639009604240d482af0fe22844184404b801a011c063925500ba00549fa83810095017602993fb26c2016a025c047001a0004b1c824129620172023d10d001a00040439253018e49548ee826f044e08940259131055a0a4404a8085002e2c7400985f918660e2c61283b3021e19140658e1d008d0256006910d009644c41488087055a4774b1c808702520582025c00d0002031c92a826f044a021c00d82d10c32012c188884f02522a9c04a8a7513b9031e312800d24a6030e340808c8177021400b40b996ca0cb2058c053010a1d42024c5a70b46042c02440af80ea41f2054c2671565028e336809e813707f4230883701e628e2049c0510f11015eb29805680ff03540094075a1c24a949478169253901761eb8012804f1be40a287f507921cc2009c02700265374340805a804f004ca6e805b123a009c203805d0ca600041ef863f02522c2c283873f2af1017600994dd02d64182013d56b08325432009c0010032004c9e0953b0f522c2ca1d869e8027418400c8b0b00fa006404386850fba0f7c01680270d0227c400e805d0c4a000412a8075109a026c00780072d7206040c18a1d0ece02041c4834100260d340a1883b25de01fc13b96bd15ad006600c805a80ff4df414e860f04f9016e016963920c1006603f8027005a024c02f94cb00022c2c02d811b047e090c00c93250d3e)))) (q (q (ReplayFast.packedGroup 6 0xfa015d3fd002618ec3218001003e52640258035009a020c015846700d6006c034402b803e01aca4c873f005500d6321804d0efe079c03c86a3010e020c32f807d1676023a015c65f11cd007e00d826e80171a3404590248007006c00180af012e027c04c4003828e006c001801f21be439486d90e10b7207fc07b893d126e24e401588170fda4d2428689cb21b2002c20e90e30eaa0d7404a401f8036000c00f84df00e9007e1ae85bd0036000c0a38045013a00dc49d88411246210c45385bd003e00d4948805d001657a49fe804680bb108c0ee80468007051c08b807120f641f483b900700ba16e41318935127e2334422893b1f82000c52c804706ce105c2869070812f025c870409f803602bc2de809d0e0a47dc0b491fa813b006c94992a11552060c030800a813308e408b409782ee42da046cdc30059022e086800c800b0014077401d800a0072033c00500cd02260028108810b00145784083800a0402040c005144100ee002803a80fb00140714007800a001a03dc005096901560f5805480e707ac0a5406f800a096a036c005062101a6002823280c3001415b405383d62a6a027c0051b51012e0f589ba809300144c04043800a26a2020c1eb133900fe0029638807b07ac39e4039800a1492019c00523ad00b600294d2805300145564027800a2b22012c0051585008e0028ad88043006c00281b480370014020807300c2013c0094011a93209ba004d1e70146454a002c005001a00441bc8001001238c421e801106f2033c9f980210f4a578c0008e3100da01bc004808501da0a6c06984070036008c0f0804f05fe0bd402582fb022610c4507869280470a6c2038009000238c42f6899c803700441bc829b001203b41c580cf25964fcc010800104aa001404280db141223140118aef0ab23f748d591af215e16e44ea91210036037400b402380220de42048407019e4fcc01095e30012021401f804b291e21fc1b78017052a2d52010c009000201b40378011000a03ac07480ad016a0034718839511020de42eb83d900420e2c019948f1b220784027843d25960a6c20e841b0366008c50488c504c22bbc029402385f6283c54f816f072d00860088005001a0de4012800880230004004802103c201b420787e3040a52640088012804301b4004840f040a28dc027801300460314339401183c6553c9b28a6c80130014006802100220214014802d00c239dcb0383d30b4250bc9fa86d3007210c4215871f0aa6002420584c5098e01f40134039a85e1b4c0168061040a0014074803d016a121c88a804914be0a1a014c0cf00420814008802d004e00a4000803d129a38c40e6803316e6023c06f869e8067033ca5880f1109100a606794670041009e0088005222900860348011000a009c88a4011804200440348027810a005c22f817e80430084a338029000201b4008804f040a033c0f0936100861414013869e805350bc0088043009e58b42fb87a90f4e01ec014954f00660bbc20586e70d3d00ce492869e804302140198017084600148d880011c62003407480eb08aa00e40568421082e452c1ca88812356463481283d9233e12540104033809e0784002800d01d2108c1f280bb0cd2461c01c80ad082e4d8426a808e8023001404280110846458c006808322c100460278085000202241028033002e17e42fa936504aa036c6318011216e3f8404089d5131e44a2008c085062e00143758897103e07dc2fc83ef08aa0044a088c6f188a10fc642403380020954044820526ca013c04280db23fa42ec7f2801708aa00ccaa793fd242e48542df836513aa47d44c7912c811300148b0806907de035a041c669002d01f61d8828680f70dcc1cb8695105a55e203bc7e9092e12bc83b400b80160edc03d80771fe601f47f08fd1001602a47fb407d80163fdc1f08fed00c2002c00681e1000a122ca6589e680f74d0c0098061001a001413c407780160fb47fb400b9fd6553c7f5800b009e3f42005cffb1fee3fac00593fd1ff1002e03b835d00163f2c4eb8feb1082248c41f934901623fbc2098ff50eaa04942c685930bf206b203bc00b1f963fac2568ff5083e3fe41ae89d708263fbc41f9349016101a6002800c80b701343404059aa9e004a029c37122d901360268051a7fa004a026c04d00c202149b08278809b013400081cb298617b483f94992686021403094cb0c7e18e43f0873f1b2229e406c94b119ca0e04513812c809b0004028805329324d84026895d29864c6c1e3869f0355014e13780518b9e07240e5404d809a01ac04294ca809b17b431f863919be1f82025c2110b9e25dc1d98644808b41ec95090df251a007e2e3801e800b014c002403f819a519c9a194b506f1009641188c300250026042807707ae08142a285a101321042002c03f004a01a40008087010a002402d8005009601b40ab806f014e011c03d8b7902d60a94022404b810a01449fa88032c0d011600d83a7010a005c3ea80db1f9628e402c9012807f021400b807b16f21f54012806902d607e402684d30012016c2bc8903103e1e9408a8a3902aa04dc01f83c500950016042801700f62de43ea802500d205ac0fc804d09a6002402d83c107ea199404684f50af223fc45e95e30f4a2d94215804507f20e2c21d8391000a0ecc4b84009804a01a402684d3010a) (q (ReplayFast.packedGroup 5 0x7840048ab3002606dc9b0801129fe01b401580530d3e093a015cae1077200fc52f4009802e00240238463009100960028219081e00040088012800b0864002803104320004027803503c226ac015807f000708ac121802d00060c24012941a8007090c0018a31085500c601f821900570184055402988c60392012c2830081008e61280230052005c0b58122804700940118c32804b005c07e8024804700ac0118017007e27a44f2802500622c72015c023002e0094007803710ae30d2011cc2f14e2009400b8023001e0ba444d880f112e207c58e82c708c600aa011c03700a2005c011805d196207ec9f68463112e226c59c881f101e29c40158baa80a30dcc0288c34806305ec3ea84650136039c4e18031017a02fc3f78119185101561018553212e056a015c02b1851014e01c80630076260c013404b86d23162017ca09091100b600b803b007251cc031402b823a07d40708054803b5abc02b4015857e192c431806912bd003601680150aa200bca06802b03a2014c0068001003a01941c1804b0c39014ea0681cf005a00bc2a8940f00e6016c007801700a60004043866f003a01ac0468b2a80a7190c015863b002a000412a805300361a7c2f1402d82a61544218940f084e0244016406d99ce17ec183406b8d3e26ac01f4045808a0c22034c22b003d019e030800c80b7016c033401780b6005a031c05b00c500ee02d803a804f016c013406580b601ea030c05b00dd017602d8b58807f016c01f403980b600e2026c2190009002602c9153009a016c0048046809b01348f280470cde005a02cc01b000901562788150806f1b3439080370d9a01cc2a884a4806f01449ab8dad006d014636687db141e28240494037816e00da025c04d00d901160268cb2804f0ad4013403788ce081a01ac01b00c100ae3b286c900aa016200cc48305cd00560a98002800f01342e5822c80070134003805100320054000808700de095400f9361005600d4390848b007e03640014035a6c201342e58df5273600fa015c04d011100660288007009a4fd401581d903a201940ea80d90002007c1f886f900321f9c23d401980a200ac026800727ea019406c8001003e006424582550b9617342e7801d002a0204037809714ea01dc55940198056013400393f500a2019406c803f003100ae0288007009a000400f9361006a00ac2e58019007201bc5584035809a0054037808700a2000400f848b26c20954003801d000700ac97b85cb0832000a015c04d0c8a4ef45464019a7fa0fa200ac04d00de0032003c04d005601cc00a8007006a4ff400c4007802e0f0401c8085000e13d201ac04d29ba) (ReplayFast.packedGroup 3 0x6c0074023802e009400f822b004600542079499003601640194015802e00940248463002a0304407866100522cc2011c017004a019a002c0170036010c231804b0046553c00280468047006c016401d803a008a01bc07f0045000e0018022800b00144394033800a2a92018c28f016500b60028a90805726ac01140279092008a012c28f0065006612080228027090c0114011800a42b2007c0052145002e0028019060d001601080048013005c03180390076009c27d85f90c9900160268005001a0d7410c80250022078401a801700be0154004800f1566011400581f316a900461b98025009e0d7400080050432))) (q (ReplayFast.packedGroup 2 0xc0028009001a005c00380b880130014011802b0016006c004800e80170014001801f004600643f1840f005e016458540058006007c01180130056008434f801d081e012c00586cf087200f4a1880048017006c02c800a8007008c0158021003e006c02c804f006a019c00180368047005c01280230053) (q (ReplayFast.packedGroup 1 0x13ec031400789d2103c0be4003800a001c39080090006103c013954f07bd002600f8017004a006c008805f006213a2003c01f04561a7c00a802a800b) (ReplayFast.packedGroup 0 0x8005000606ac00380290072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36802 : (runProg 6 (evenMask 217) (s36802,get4 s36802 0) p36802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h76 h86 h88 h90 h92 h96 h100 h102 h104 h106 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36802 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R Z7041 u92 92),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R (R Z7672 u92 92) u104 104),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),Z5245,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2669,(R Z6178 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z200 1),Z3582,(R Z7157 u104 104),(R u1 Z200 1)⟩,⟨Z1063,Z4676,(R Z7795 u116 116),Z1063⟩,⟨(R Z2131 u106 106),(R (R Z5404 u22 22) u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6359 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R Z7334 u92 92),(R u65 Z434 65)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z4908 u76 76),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5728 u96 96),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3084,(R Z6542 u104 104),Z3084,Z3084⟩⟩,⟨⟨Z688,Z4034,(R (R Z7532 u88 88) u104 104),Z688⟩,⟨(R u90 Z1532 90),(R Z5051 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2502 u104 104),Z5903,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3222,Z6658,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3436,(R Z7090 u88 88),(R u65 Z26 65)⟩,⟨(R Z888 u26 26),(R (R Z4310 u22 22) u86 86),(R Z7698 u104 104),(R Z888 u26 26)⟩,⟨(R u102 Z1968 102),(R (R Z5314 u22 22) u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2745 113),Z6214,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3632,(R Z7195 u104 104),Z258⟩,⟨Z1154,Z4714,(R Z7829 u104 104),Z1154⟩,⟨Z2149,(R Z5436 u106 106),Z2149,Z2149⟩,⟨(R u113 Z2946 113),(R Z6402 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3817,(R Z7407 u88 88),(R Z480 u26 26)⟩,⟨(R Z1390 u92 92),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2343,(R Z5750 u96 96),Z2343,Z2343⟩,⟨(R (R Z3121 u92 92) u116 116),Z6571,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z714,(R Z4106 u76 76),(R Z7556 u88 88),Z714⟩,⟨Z1629,(R (R Z5084 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z6066,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),Z6686,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3493,(R Z7116 u92 92),(R u68 (R u65 Z64 65) 68)⟩,⟨Z949,Z4456,Z7736,Z949⟩,⟨Z2015,(R (R Z5348 u22 22) u86 86),Z2015,Z2015⟩,⟨(R u102 Z2793 102),Z6255,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3683,(R Z7241 u104 104),(R u15 Z308 15)⟩,⟨Z1199,Z4781,Z1199,Z1199⟩,⟨Z2219,(R Z5605 u96 96),Z2219,Z2219⟩,⟨(R Z2990 u26 26),(R (R Z6466 u92 92) u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z3852,(R Z7486 u116 116),(R u79 Z555 79)⟩,⟨Z1447,(R Z4986 u76 76),Z1447,Z1447⟩,⟨(R Z2370 u38 38),Z5832,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3164 127),(R Z6604 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4158,(R Z7613 u104 104),(R u15 Z734 15)⟩,⟨Z1765,Z5166,Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z6098,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),Z6710,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3540,Z7133,(R u68 (R u65 Z118 65) 68)⟩,⟨Z979,(R Z4550 u96 96),Z7762,Z979⟩,⟨(R u36 Z2048 36),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2855,Z6310,Z2855,Z2855⟩⟩,⟨⟨(R Z374 u4 4),Z3719,(R (R Z7275 u104 104) u116 116),(R Z374 u4 4)⟩,⟨(R u90 Z1271 90),(R Z4876 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2249,Z5652,Z2249,Z2249⟩,⟨(R u63 Z3031 63),Z6495,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3881,(R (R (R Z7509 u88 88) u92 92) u116 116),(R u15 Z621 15)⟩,⟨Z1482,(R Z5034 u76 76),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5849 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3200,(R Z6636 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z752 79),Z4248,(R Z7647 u92 92),(R u79 Z752 79)⟩,⟨(R u36 Z1821 36),(R (R Z5193 u22 22) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2609 49),Z6139,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3295 127),(R (R Z6975 u92 92) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3392,Z7047,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4294 u22 22) u86 86),(R Z7678 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5260 u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2706 49),Z6190,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3594,Z7162,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z4684,Z7804,(R Z1072 u86 86)⟩,⟨Z2137,(R (R Z5408 u22 22) u86 86),Z2137,Z2137⟩,⟨Z2912,(R Z6370 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R Z7341 u92 92),(R u65 Z446 65)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z4918 u76 76),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R Z5733 u96 96) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3091,Z6548,Z3091,Z3091⟩⟩,⟨⟨Z694,(R Z4056 u76 76),(R (R Z7539 u88 88) u104 104),Z694⟩,⟨(R (R Z1550 u86 86) u96 96),Z5061,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2509 49),Z5935,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3226,(R Z6664 u116 116),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R Z7094 u88 88),(R u65 Z31 65)⟩,⟨(R Z913 u86 86),(R Z4344 u106 106),(R Z7713 u104 104),(R Z913 u86 86)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R (R Z5320 u22 22) u86 86) u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2764,(R Z6222 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3641,(R Z7206 u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨Z1171,Z4728,(R Z7834 u116 116),Z1171⟩,⟨Z2153,Z5453,Z2153,Z2153⟩,⟨(R u113 Z2955 113),Z6414,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3828,(R (R Z7427 u92 92) u104 104),(R Z485 u26 26)⟩,⟨Z1400,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1400,Z1400⟩,⟨Z2348,(R Z5820 u106 106),Z2348,Z2348⟩,⟨(R u63 Z3125 63),Z6582,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z718,(R Z4116 u76 76),(R Z7560 u88 88),Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5090,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6074 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R Z6692 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,Z7120,(R u65 Z68 65)⟩,⟨Z960,(R Z4470 u96 96),Z7742,Z960⟩,⟨(R Z2024 u104 104),(R (R (R Z5352 u22 22) u86 86) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6267 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3692,Z7248,(R u79 Z328 79)⟩,⟨(R Z1204 u22 22),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2236,Z5628,Z2236,Z2236⟩,⟨(R u90 Z2998 90),(R Z6473 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z568,Z3861,(R Z7496 u88 88),Z568⟩,⟨Z1457,(R Z4997 u76 76),Z1457,Z1457⟩,⟨Z2378,Z5836,Z2378,Z2378⟩,⟨Z3177,Z6614,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z739 15),Z4172,Z7626,(R u15 Z739 15)⟩,⟨(R u36 Z1774 36),Z5170,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2551 49),Z6106,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3266 63),Z6891,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,Z7139,(R u65 Z129 65)⟩,⟨Z988,Z4628,Z7770,Z988⟩,⟨Z2083,(R (R Z5392 u22 22) u86 86),Z2083,Z2083⟩,⟨Z2871,(R Z6323 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z380 68),Z3733,(R Z7284 u116 116),(R u68 Z380 68)⟩,⟨Z1280,Z4880,Z1280,Z1280⟩,⟨(R u36 Z2253 36),Z5683,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3045 127),Z6512,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3886,(R (R Z7515 u88 88) u104 104),(R u79 Z646 79)⟩,⟨Z1494,(R (R Z5038 u76 76) u106 106),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5856,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3210,(R (R Z6642 u104 104) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4255 u22 22) u86 86),(R Z7651 u92 92),(R u79 Z757 79)⟩,⟨(R u36 Z1829 36),(R (R Z5200 u22 22) u86 86),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2634 113),Z6147,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,Z6987,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R Z7070 u92 92),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4299 u22 22) u86 86),(R (R Z7682 u92 92) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,Z5288,Z1923,Z1923⟩,⟨(R u49 Z2719 49),Z6198,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R Z7170 u116 116),(R u65 Z227 65)⟩,⟨Z1130,Z4694,(R Z7821 u104 104),Z1130⟩,⟨Z2141,(R (R Z5412 u22 22) u86 86),Z2141,Z2141⟩,⟨(R u49 Z2921 49),(R Z6378 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3773,(R (R Z7380 u104 104) u116 116),(R u65 Z452 65)⟩,⟨Z1355,(R (R Z4926 u76 76) u96 96),Z1355,Z1355⟩,⟨Z2313,(R Z5738 u96 96),Z2313,Z2313⟩,⟨Z3095,(R Z6558 u116 116),Z3095,Z3095⟩⟩,⟨⟨Z702,(R Z4072 u76 76),(R (R Z7547 u88 88) u104 104),Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5073 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6038,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3232 63),Z6671,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R Z7108 u92 92),(R u1 Z40 1)⟩,⟨Z934,Z4360,(R Z7717 u104 104),Z934⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5324 u22 22) u86 86),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6230,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z284,Z3661,(R (R Z7212 u88 88) u116 116),Z284⟩,⟨(R Z1180 u88 88),(R Z4743 u76 76),(R Z7846 u116 116),(R Z1180 u88 88)⟩,⟨Z2158,Z5505,Z2158,Z2158⟩,⟨Z2965,Z6430,Z2965,Z2965⟩⟩,⟨⟨Z512,Z3832,(R Z7446 u104 104),Z512⟩,⟨Z1404,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1404,Z1404⟩,⟨Z2354,Z5824,Z2354,Z2354⟩,⟨(R u63 Z3136 63),(R Z6591 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z722,(R (R Z4126 u22 22) u86 86),(R (R Z7564 u88 88) u116 116),Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5120 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),Z6082,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),Z6699,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3510,(R Z7125 u116 116),Z88⟩,⟨Z967,Z4496,(R Z7750 u104 104),Z967⟩,⟨Z2029,(R (R Z5360 u22 22) u86 86),Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z6282 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3701,Z7255,(R u79 Z340 79)⟩,⟨(R Z1257 u26 26),(R (R Z4795 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2241,(R Z5634 u106 106),Z2241,Z2241⟩,⟨(R u90 Z3009 90),(R Z6478 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z587 u4 4),Z3868,(R (R Z7501 u88 88) u92 92),(R Z587 u4 4)⟩,⟨Z1468,(R (R Z5009 u76 76) u96 96),Z1468,Z1468⟩,⟨(R u102 Z2388 102),(R Z5840 u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3186,(R Z6620 u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z744 79),Z4188,Z7632,(R u79 Z744 79)⟩,⟨Z1809,(R Z5177 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2575 113),Z6118,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3270 63),(R Z6910 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3557,(R Z7145 u104 104),(R (R u68 Z188 68) u76 76)⟩,⟨Z1023,Z4648,(R (R Z7779 u104 104) u116 116),Z1023⟩,⟨Z2105,(R (R Z5396 u22 22) u86 86),Z2105,Z2105⟩,⟨Z2880,Z6334,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z408 1),Z3741,(R (R Z7308 u88 88) u92 92),(R u1 Z408 1)⟩,⟨(R u90 Z1321 90),(R Z4888 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u36 Z2257 36),(R Z5692 u106 106),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3056 127),(R Z6522 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z3988 u22 22) u86 86),(R Z7520 u88 88),(R u79 Z657 79)⟩,⟨Z1499,(R Z5042 u76 76),Z1499,Z1499⟩,⟨Z2475,Z5864,Z2475,Z2475⟩,⟨Z3214,(R Z6647 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4266 u22 22) u86 86),(R (R Z7660 u92 92) u104 104),(R u15 Z761 15)⟩,⟨(R u36 (R Z1840 u4 4) 36),(R (R Z5204 u22 22) u86 86),(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u36 Z2655 36),(R Z6158 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3322,(R Z7016 u104 104),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R Z7084 u88 88),(R u65 Z22 65)⟩,⟨Z864,(R (R Z4303 u22 22) u86 86),Z7688,Z864⟩,⟨(R u102 Z1958 102),Z5305,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2733 113),(R Z6206 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3617,(R Z7176 u92 92),(R u65 Z238 65)⟩,⟨Z1141,Z4700,(R Z7825 u104 104),Z1141⟩,⟨Z2145,(R (R Z5416 u22 22) u86 86),Z2145,Z2145⟩,⟨(R u49 Z2932 49),(R Z6394 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z463,Z3799,(R Z7400 u88 88),Z463⟩,⟨Z1366,(R Z4935 u76 76),Z1366,Z1366⟩,⟨Z2326,(R Z5746 u96 96),Z2326,Z2326⟩,⟨Z3109,Z6563,Z3109,Z3109⟩⟩,⟨⟨Z708,(R Z4092 u76 76),(R (R Z7551 u88 88) u104 104),Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5080 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6054 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),(R Z6679 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R Z7112 u92 92),(R u1 Z44 1)⟩,⟨Z939,(R Z4428 u96 96),(R Z7730 u116 116),Z939⟩,⟨Z1989,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1989,Z1989⟩,⟨(R u102 Z2782 102),Z6242,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3668,(R Z7233 u92 92),(R Z294 u86 86)⟩,⟨Z1189,Z4760,Z1189,Z1189⟩,⟨Z2212,Z5597,Z2212,Z2212⟩,⟨Z2982,Z6446,Z2982,Z2982⟩⟩,⟨⟨(R u15 Z519 15),Z3845,(R Z7469 u104 104),(R u15 Z519 15)⟩,⟨Z1414,(R Z4965 u76 76),Z1414,Z1414⟩,⟨Z2361,Z5828,Z2361,Z2361⟩,⟨(R u127 Z3153 127),Z6597,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4138,Z7587,(R u15 Z728 15)⟩,⟨(R u36 Z1727 36),Z5134,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u49 Z2543 49),(R Z6090 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),(R Z6705 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3522,Z7129,(R Z113 u4 4)⟩,⟨Z972,Z4504,Z7754,Z972⟩,⟨Z2038,(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),Z2038,Z2038⟩,⟨(R u127 Z2847 127),Z6298,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3708,(R Z7265 u104 104),(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),Z4812,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2245,Z5644,Z2245,Z2245⟩,⟨(R u63 Z3023 63),(R Z6486 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z591 u4 4),Z3876,(R (R (R Z7505 u88 88) u92 92) u104 104),(R Z591 u4 4)⟩,⟨Z1473,(R Z5030 u76 76),Z1473,Z1473⟩,⟨(R Z2397 u106 106),(R Z5845 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3196,(R Z6631 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),Z4194,(R Z7641 u92 92),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),Z5185,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,Z6131,Z2594,Z2594⟩,⟨(R u63 Z3274 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3572,(R Z7153 u104 104),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨(R Z1045 u22 22),(R Z4660 u106 106),Z7786,(R Z1045 u22 22)⟩,⟨Z2121,(R (R (R Z5400 u22 22) u86 86) u106 106),Z2121,Z2121⟩,⟨Z2884,Z6346,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z420 1),Z3747,(R Z7315 u88 88),(R u1 Z420 1)⟩,⟨(R u90 Z1331 90),Z4897,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2261,Z5704,Z2261,Z2261⟩,⟨(R u127 Z3063 127),Z6534,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,Z4020,(R Z7526 u88 88),Z669⟩,⟨Z1510,(R Z5047 u76 76),Z1510,Z1510⟩,⟨Z2479,Z5868,Z2479,Z2479⟩,⟨Z3218,(R Z6652 u104 104),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4271 u22 22) u86 86) u96 96),(R (R Z7668 u92 92) u104 104),(R u15 Z765 15)⟩,⟨Z1871,Z5209,Z1871,Z1871⟩,⟨(R u36 Z2664 36),Z6167,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3326,(R Z7020 u104 104),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,Z7042,(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4288 u22 22) u86 86) u106 106),(R Z7673 u92 92),(R u79 Z788 79)⟩,⟨Z1897,Z5246,Z1897,Z1897⟩,⟨Z2700,Z6182,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z201 1),Z3585,Z7158,(R u1 Z201 1)⟩,⟨Z1064,Z4678,(R (R Z7800 u104 104) u116 116),Z1064⟩,⟨(R Z2133 u106 106),(R (R Z5405 u22 22) u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6362 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3760,(R (R Z7336 u92 92) u104 104),(R u65 Z437 65)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z4910 u76 76) u96 96),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5729 u96 96),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3085,(R Z6543 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z689,Z4040,(R Z7534 u88 88),Z689⟩,⟨(R u90 Z1533 90),(R Z5052 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2503,(R Z5907 u92 92),Z2503,Z2503⟩,⟨Z3223,Z6659,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3437,(R Z7091 u88 88),(R u65 Z27 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4312 u22 22) u86 86),Z7700,(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1969 102),(R (R Z5315 u22 22) u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2750,Z6215,Z2750,Z2750⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3635,(R (R Z7203 u88 88) u92 92),(R (R Z270 u22 22) u38 38)⟩,⟨Z1155,Z4718,(R (R Z7830 u104 104) u116 116),Z1155⟩,⟨Z2150,Z5439,Z2150,Z2150⟩,⟨(R u113 Z2947 113),Z6406,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3823,Z7412,(R Z482 u26 26)⟩,⟨(R Z1392 u92 92),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2344,(R Z5817 u106 106),Z2344,Z2344⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6574 u104 104),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z715,(R Z4108 u76 76),(R Z7557 u88 88),Z715⟩,⟨Z1630,(R (R Z5085 u22 22) u86 86),Z1630,Z1630⟩,⟨(R u113 Z2531 113),Z6067,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),Z6687,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3495,(R Z7117 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨Z950,Z4458,Z7737,Z950⟩,⟨Z2016,(R (R Z5349 u22 22) u86 86),Z2016,Z2016⟩,⟨(R u102 Z2796 102),Z6258,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3684,(R Z7245 u116 116),(R u15 Z309 15)⟩,⟨Z1200,(R (R Z4784 u22 22) u86 86),Z1200,Z1200⟩,⟨Z2223,(R Z5606 u96 96),Z2223,Z2223⟩,⟨(R Z2991 u26 26),(R (R Z6467 u92 92) u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z3854,(R (R Z7489 u88 88) u92 92),(R u79 Z556 79)⟩,⟨Z1452,(R Z4988 u76 76),Z1452,Z1452⟩,⟨(R Z2372 u38 38),Z5833,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3165 127),Z6607,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4160,(R Z7617 u104 104),(R u15 Z735 15)⟩,⟨(R u36 Z1770 36),Z5167,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2548 49),Z6099,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3263 127),Z6711,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R Z7134 u116 116),(R u65 Z126 65)⟩,⟨Z981,(R Z4622 u106 106),Z7765,Z981⟩,⟨(R u36 Z2049 36),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2859,Z6311,Z2859,Z2859⟩⟩,⟨⟨(R Z375 u4 4),Z3721,(R Z7276 u104 104),(R Z375 u4 4)⟩,⟨Z1273,Z4877,Z1273,Z1273⟩,⟨(R u36 Z2250 36),(R (R Z5656 u96 96) u106 106),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3035 63),Z6496,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z622 15),Z3882,(R (R Z7510 u88 88) u92 92),(R u15 Z622 15)⟩,⟨Z1490,(R Z5035 u76 76),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5853,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3201,(R Z6638 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),Z4250,(R Z7648 u92 92),(R u79 Z753 79)⟩,⟨(R u36 Z1823 36),(R (R Z5195 u22 22) u86 86),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2610 49),(R Z6142 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3296 127),(R Z6977 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3394,Z7052,(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4296 u22 22) u86 86),(R (R Z7679 u92 92) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5265 u96 96),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2707 49),Z6191,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,Z7163,(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),Z4686,Z7814,(R Z1074 u86 86)⟩,⟨Z2138,(R (R Z5409 u22 22) u86 86),Z2138,Z2138⟩,⟨(R u49 Z2914 49),(R (R Z6373 u88 88) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3764,(R Z7342 u92 92),(R u65 Z447 65)⟩,⟨Z1341,(R Z4919 u76 76),Z1341,Z1341⟩,⟨Z2295,(R (R Z5734 u96 96) u106 106),Z2295,Z2295⟩,⟨Z3092,Z6551,Z3092,Z3092⟩⟩,⟨⟨Z695,(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7541 u88 88),Z695⟩,⟨Z1553,(R Z5062 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2510 49),(R Z5943 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3227,Z6666,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,Z7101,(R u65 Z32 65)⟩,⟨Z917,Z4348,(R Z7714 u104 104),Z917⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5321 u22 22) u86 86),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2774 u38 38),(R Z6223 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z275,Z3642,(R (R Z7208 u88 88) u104 104),Z275⟩,⟨(R Z1176 u88 88),(R Z4733 u76 76),Z7836,(R Z1176 u88 88)⟩,⟨Z2154,(R Z5462 u96 96),Z2154,Z2154⟩,⟨(R u113 Z2956 113),(R Z6422 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3829,(R Z7429 u92 92),(R u90 Z491 90)⟩,⟨Z1401,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1401,Z1401⟩,⟨Z2349,(R Z5821 u106 106),Z2349,Z2349⟩,⟨(R u63 Z3126 63),Z6587,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z719,(R Z4120 u76 76),(R (R Z7561 u88 88) u116 116),Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5101,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6075 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),Z6694,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R Z7121 u104 104),(R u65 Z69 65)⟩,⟨Z964,Z4484,Z7744,Z964⟩,⟨(R Z2025 u104 104),(R (R Z5355 u22 22) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),Z6270,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3694,(R Z7250 u104 104),(R u79 Z331 79)⟩,⟨(R Z1205 u22 22),(R (R Z4791 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2237,Z5629,Z2237,Z2237⟩,⟨Z3002,(R Z6474 u92 92),Z3002,Z3002⟩⟩,⟨⟨Z569,Z3863,(R (R Z7498 u88 88) u116 116),Z569⟩,⟨Z1464,(R (R Z5004 u76 76) u96 96),Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z5837,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3182,Z6615,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z741 15),Z4174,Z7629,(R u15 Z741 15)⟩,⟨Z1783,(R Z5173 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2572 113),Z6110,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3267 63),(R Z6894 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,Z7141,(R u65 Z130 65)⟩,⟨(R Z996 u4 4),Z4632,Z7775,(R Z996 u4 4)⟩,⟨Z2084,(R (R Z5393 u22 22) u86 86),Z2084,Z2084⟩,⟨Z2872,Z6326,Z2872,Z2872⟩⟩,⟨⟨(R u68 Z390 68),Z3735,(R Z7290 u116 116),(R u68 Z390 68)⟩,⟨Z1287,(R Z4884 u106 106),Z1287,Z1287⟩,⟨Z2254,(R Z5688 u106 106),Z2254,Z2254⟩,⟨(R u127 Z3049 127),Z6514,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3958,(R Z7517 u88 88),(R u79 Z647 79)⟩,⟨Z1495,(R (R Z5039 u76 76) u106 106),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5858,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3211,(R (R Z6643 u104 104) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z758,(R (R Z4256 u22 22) u86 86),(R (R Z7653 u92 92) u104 104),Z758⟩,⟨(R u36 Z1830 36),(R (R (R Z5201 u22 22) u86 86) u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2635 113),Z6148,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R Z6994 u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R Z7075 u104 104),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4300 u22 22) u86 86),(R Z7684 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1955 102),Z5289,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2727 113),Z6199,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R Z7171 u116 116),(R u65 Z232 65)⟩,⟨Z1133,Z4696,(R Z7822 u104 104),Z1133⟩,⟨Z2142,(R (R Z5413 u22 22) u86 86),Z2142,Z2142⟩,⟨(R u49 Z2927 49),(R Z6382 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z455,Z3774,(R Z7382 u104 104),Z455⟩,⟨Z1356,(R Z4929 u76 76),Z1356,Z1356⟩,⟨Z2316,(R Z5743 u96 96),Z2316,Z2316⟩,⟨Z3096,(R Z6559 u116 116),Z3096,Z3096⟩⟩,⟨⟨Z703,(R Z4074 u76 76),(R (R Z7548 u88 88) u104 104),Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5075 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6042,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3233 63),Z6674,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R Z7109 u92 92),(R u1 Z41 1)⟩,⟨Z935,Z4368,Z7722,Z935⟩,⟨Z1977,(R (R Z5325 u22 22) u86 86),Z1977,Z1977⟩,⟨(R (R Z2778 u22 22) u38 38),Z6231,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3663,Z7226,(R u102 Z286 102)⟩,⟨Z1181,(R Z4747 u76 76),(R Z7847 u116 116),Z1181⟩,⟨Z2159,(R Z5587 u96 96),Z2159,Z2159⟩,⟨Z2971,Z6431,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z513 15),Z3841,Z7451,(R u15 Z513 15)⟩,⟨Z1411,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1411,Z1411⟩,⟨Z2355,Z5825,Z2355,Z2355⟩,⟨(R u63 Z3140 63),(R Z6592 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z723,(R (R Z4127 u22 22) u86 86),(R (R Z7565 u88 88) u116 116),Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5125,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z6083,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3254 127),(R Z6702 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3517,Z7126,(R u1 Z100 1)⟩,⟨Z969,Z4498,(R (R Z7751 u104 104) u116 116),Z969⟩,⟨(R u36 Z2035 36),(R (R Z5361 u22 22) u86 86),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2840 127),Z6286,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3703,Z7256,(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),(R (R Z4796 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2242,(R Z5635 u106 106),Z2242,Z2242⟩,⟨(R Z3012 u106 106),(R Z6479 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z588,Z3873,(R (R Z7502 u88 88) u92 92),Z588⟩,⟨Z1469,(R (R Z5010 u76 76) u96 96),Z1469,Z1469⟩,⟨(R u102 Z2389 102),(R Z5841 u106 106),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3188,Z6623,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4190 u22 22) u86 86),(R Z7638 u92 92),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),Z5178,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2576 113),(R Z6122 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3271 63),(R (R Z6947 u88 88) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3559,Z7146,(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1037,(R Z4652 u106 106),(R Z7780 u104 104),Z1037⟩,⟨Z2107,(R (R (R Z5397 u22 22) u86 86) u106 106),Z2107,Z2107⟩,⟨Z2881,(R Z6338 u116 116),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z411 1),Z3742,(R Z7309 u88 88),(R u1 Z411 1)⟩,⟨(R u90 Z1322 90),Z4889,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2258,Z5693,Z2258,Z2258⟩,⟨(R u127 Z3057 127),(R Z6523 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z3992,(R Z7522 u88 88),(R u79 Z658 79)⟩,⟨Z1500,(R Z5043 u76 76),Z1500,Z1500⟩,⟨Z2476,Z5865,Z2476,Z2476⟩,⟨Z3215,(R Z6649 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4268 u22 22) u86 86),(R Z7662 u92 92),(R u15 Z762 15)⟩,⟨(R u36 (R Z1842 u4 4) 36),(R (R Z5205 u22 22) u86 86),(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R u36 Z2657 36),(R Z6159 u116 116),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3323,(R Z7017 u104 104),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R Z7085 u88 88),(R u65 Z23 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4304 u22 22) u86 86),(R Z7690 u104 104),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1959 102),Z5307,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2739 113),(R Z6207 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,Z7177,(R u65 Z239 65)⟩,⟨Z1142,Z4708,(R Z7826 u104 104),Z1142⟩,⟨Z2146,(R (R Z5417 u22 22) u86 86),Z2146,Z2146⟩,⟨Z2935,(R Z6395 u88 88),Z2935,Z2935⟩⟩,⟨⟨Z470,Z3810,(R Z7401 u88 88),Z470⟩,⟨Z1367,(R Z4936 u76 76),Z1367,Z1367⟩,⟨Z2327,(R Z5747 u96 96),Z2327,Z2327⟩,⟨(R Z3118 u116 116),Z6566,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z709,(R (R Z4096 u76 76) u106 106),(R Z7552 u88 88),Z709⟩,⟨Z1617,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1617,Z1617⟩,⟨(R u113 Z2527 113),Z6058,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3238 63),(R Z6680 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z7113 u92 92),(R u1 Z45 1)⟩,⟨Z940,Z4440,Z7732,Z940⟩,⟨Z1998,(R (R Z5344 u22 22) u86 86),Z1998,Z1998⟩,⟨(R u102 Z2787 102),(R Z6246 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z300,Z3670,(R (R Z7235 u92 92) u116 116),Z300⟩,⟨Z1190,Z4764,Z1190,Z1190⟩,⟨Z2214,(R Z5600 u96 96),Z2214,Z2214⟩,⟨(R Z2987 u26 26),(R Z6450 u92 92),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z3847,(R (R Z7471 u104 104) u116 116),(R u15 Z531 15)⟩,⟨(R Z1416 u26 26),(R (R Z4980 u76 76) u96 96),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2364,Z5829,Z2364,Z2364⟩,⟨(R u127 Z3154 127),Z6599,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4140,Z7596,(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),(R (R Z5141 u96 96) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),(R Z6091 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),(R Z6706 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3524,(R Z7130 u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨Z974,Z4512,Z7755,Z974⟩,⟨Z2039,(R (R (R Z5367 u22 22) u86 86) u96 96),Z2039,Z2039⟩,⟨(R u127 Z2849 127),(R Z6302 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3710,(R Z7272 u104 104),Z353⟩,⟨(R u90 Z1265 90),(R Z4851 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2246,Z5645,Z2246,Z2246⟩,⟨(R u63 Z3024 63),(R Z6487 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,Z3878,(R (R Z7506 u88 88) u92 92),Z618⟩,⟨Z1478,(R Z5031 u76 76),Z1478,Z1478⟩,⟨Z2401,(R Z5846 u106 106),Z2401,Z2401⟩,⟨Z3197,(R Z6632 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),(R Z4210 u96 96),(R Z7643 u92 92),(R u79 Z749 79)⟩,⟨Z1817,Z5186,Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z6132,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),(R Z6954 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3575,(R Z7154 u104 104),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨(R Z1046 u22 22),(R Z4664 u106 106),(R Z7788 u116 116),(R Z1046 u22 22)⟩,⟨Z2122,(R (R (R Z5401 u22 22) u86 86) u106 106),Z2122,Z2122⟩,⟨Z2885,(R Z6350 u88 88),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z423 1),Z3749,(R (R Z7317 u88 88) u116 116),(R u1 Z423 1)⟩,⟨(R u90 Z1332 90),Z4898,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u36 Z2262 36),(R (R Z5725 u96 96) u106 106),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3071,Z6535,Z3071,Z3071⟩⟩,⟨⟨Z671,(R Z4024 u106 106),(R Z7527 u88 88),Z671⟩,⟨Z1516,(R Z5048 u76 76),Z1516,Z1516⟩,⟨Z2492,Z5869,Z2492,Z2492⟩,⟨Z3219,Z6654,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4272 u22 22) u86 86) u96 96),(R (R Z7669 u92 92) u104 104),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),(R Z5236 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2665,Z6168,Z2665,Z2665⟩,⟨Z3327,(R Z7021 u104 104),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,Z7043,(R u1 Z6 1)⟩,⟨(R u79 Z793 79),(R (R Z4290 u22 22) u86 86),(R Z7674 u92 92),(R u79 Z793 79)⟩,⟨(R u102 Z1899 102),(R Z5247 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2701 49),(R Z6186 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3589,Z7159,(R u1 Z206 1)⟩,⟨(R Z1070 u86 86),Z4680,(R Z7801 u104 104),(R Z1070 u86 86)⟩,⟨(R Z2134 u106 106),(R (R Z5406 u22 22) u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6363 u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R Z7338 u92 92),(R u65 Z440 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z4914 u76 76) u106 106),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5730 u96 96),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3086,(R Z6544 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z690,Z4048,(R (R Z7536 u88 88) u116 116),Z690⟩,⟨Z1536,(R Z5054 u76 76),Z1536,Z1536⟩,⟨(R Z2504 u104 104),Z5915,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3224,(R Z6662 u116 116),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3439,(R (R Z7092 u88 88) u116 116),(R u65 Z28 65)⟩,⟨(R u90 Z904 90),Z4320,(R Z7702 u116 116),(R u90 Z904 90)⟩,⟨(R u102 Z1970 102),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2753,Z6218,Z2753,Z2753⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3637,(R Z7204 u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1167,Z4720,(R (R Z7831 u104 104) u116 116),Z1167⟩,⟨Z2151,Z5441,Z2151,Z2151⟩,⟨(R u113 Z2952 113),Z6410,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3826,Z7422,(R Z483 u26 26)⟩,⟨Z1393,(R (R (R Z4944 u22 22) u76 76) u86 86),Z1393,Z1393⟩,⟨Z2345,(R Z5818 u106 106),Z2345,Z2345⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6575 u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z716,(R Z4110 u76 76),(R (R Z7558 u88 88) u116 116),Z716⟩,⟨Z1631,(R (R Z5086 u22 22) u86 86),Z1631,Z1631⟩,⟨(R u113 Z2532 113),Z6070,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),(R Z6690 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3496,Z7118,(R u65 Z66 65)⟩,⟨Z951,Z4466,(R Z7738 u116 116),Z951⟩,⟨Z2019,(R (R Z5350 u22 22) u86 86),Z2019,Z2019⟩,⟨(R Z2801 u86 86),Z6262,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z314 15),Z3686,Z7246,(R u15 Z314 15)⟩,⟨Z1201,(R (R Z4786 u22 22) u86 86),Z1201,Z1201⟩,⟨Z2224,(R Z5607 u96 96),Z2224,Z2224⟩,⟨Z2992,(R Z6470 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),Z3858,(R Z7490 u88 88),(R u79 Z557 79)⟩,⟨Z1454,(R Z4989 u76 76),Z1454,Z1454⟩,⟨(R u102 Z2376 102),Z5834,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3166 127),Z6610,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4164 u106 106),Z7621,(R u15 Z736 15)⟩,⟨(R u36 Z1771 36),Z5168,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2549 49),Z6102,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,(R Z6889 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,Z7136,(R u65 Z127 65)⟩,⟨Z983,(R Z4624 u106 106),(R Z7766 u116 116),Z983⟩,⟨Z2050,(R (R (R Z5372 u22 22) u86 86) u96 96),Z2050,Z2050⟩,⟨Z2866,Z6314,Z2866,Z2866⟩⟩,⟨⟨(R Z378 u4 4),Z3722,(R Z7277 u104 104),(R Z378 u4 4)⟩,⟨Z1274,Z4878,Z1274,Z1274⟩,⟨(R u36 Z2251 36),(R Z5659 u96 96),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3037 63),(R Z6507 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),Z3883,(R (R Z7511 u88 88) u92 92),(R u15 Z634 15)⟩,⟨Z1491,(R (R Z5036 u76 76) u106 106),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5854,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3208,(R Z6639 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4253 u22 22) u86 86),(R (R Z7649 u92 92) u116 116),(R u79 Z754 79)⟩,⟨(R u36 Z1824 36),(R (R Z5196 u22 22) u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2632 113),(R Z6143 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3298 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3395,(R Z7056 u92 92),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4297 u22 22) u86 86),(R Z7680 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),(R Z5266 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2717 49),Z6194,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3596,Z7166,(R u65 Z225 65)⟩,⟨Z1075,Z4688,(R Z7819 u104 104),Z1075⟩,⟨Z2139,(R (R Z5410 u22 22) u86 86),Z2139,Z2139⟩,⟨(R u49 Z2917 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3765,(R Z7355 u104 104),(R u65 Z449 65)⟩,⟨Z1343,(R (R (R Z4921 u22 22) u76 76) u86 86),Z1343,Z1343⟩,⟨Z2300,(R (R Z5736 u96 96) u106 106),Z2300,Z2300⟩,⟨Z3093,Z6552,Z3093,Z3093⟩⟩,⟨⟨Z696,(R (R (R Z4059 u22 22) u76 76) u86 86),(R (R Z7543 u88 88) u116 116),Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5068,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),Z6030,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3228,Z6667,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,Z7105,(R u65 Z34 65)⟩,⟨Z922,Z4352,(R (R Z7715 u104 104) u116 116),Z922⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5322 u22 22) u86 86),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2775 u22 22),Z6226,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u102 Z277 102),Z3654,(R Z7210 u88 88),(R u102 Z277 102)⟩,⟨(R Z1177 u88 88),(R (R (R Z4735 u22 22) u76 76) u86 86),Z7839,(R Z1177 u88 88)⟩,⟨Z2155,Z5485,Z2155,Z2155⟩,⟨(R u113 Z2958 113),(R Z6423 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3830,(R (R Z7431 u92 92) u116 116),(R u90 Z502 90)⟩,⟨Z1402,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1402,Z1402⟩,⟨Z2351,(R Z5822 u106 106),Z2351,Z2351⟩,⟨(R u63 Z3127 63),Z6588,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z720,Z4122,(R Z7562 u88 88),Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5115,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),Z6078,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),Z6695,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,Z7123,(R u65 Z70 65)⟩,⟨Z965,Z4492,Z7747,Z965⟩,⟨(R Z2027 u104 104),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2826 63),Z6274,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3697,Z7251,(R u79 Z334 79)⟩,⟨Z1235,(R (R (R Z4792 u22 22) u86 86) u106 106),Z1235,Z1235⟩,⟨Z2238,Z5630,Z2238,Z2238⟩,⟨(R u90 Z3004 90),(R Z6475 u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z577,Z3864,(R Z7499 u88 88),Z577⟩,⟨Z1465,(R (R Z5007 u76 76) u96 96),Z1465,Z1465⟩,⟨(R u102 Z2383 102),(R Z5838 u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3184,(R Z6618 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z742 79),Z4176,(R Z7630 u116 116),(R u79 Z742 79)⟩,⟨Z1791,(R Z5174 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2573 113),(R Z6114 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3268 63),Z6896,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3553,(R Z7142 u116 116),(R u68 Z173 68)⟩,⟨(R u68 Z999 68),Z4636,(R Z7776 u104 104),(R u68 Z999 68)⟩,⟨Z2096,(R (R Z5394 u22 22) u86 86),Z2096,Z2096⟩,⟨Z2875,Z6330,Z2875,Z2875⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3738,Z7292,(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1319 90),(R Z4885 u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2255,(R Z5689 u106 106),Z2255,Z2255⟩,⟨(R u127 Z3050 127),Z6518,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3980,(R Z7518 u88 88),(R u79 Z648 79)⟩,⟨Z1496,(R (R Z5040 u76 76) u106 106),Z1496,Z1496⟩,⟨Z2454,Z5859,Z2454,Z2454⟩,⟨Z3212,(R (R Z6644 u104 104) u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4262 u22 22) u86 86),(R Z7655 u92 92),(R u15 Z759 15)⟩,⟨(R u36 Z1832 36),(R (R Z5202 u22 22) u86 86),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2636 113),Z6150,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,(R Z7002 u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7081,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4301 u22 22) u86 86),(R (R Z7685 u92 92) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1956 102),(R Z5293 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2731 113),Z6202,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,Z7172,(R u65 Z233 65)⟩,⟨Z1135,Z4697,(R Z7823 u104 104),Z1135⟩,⟨Z2143,(R (R Z5414 u22 22) u86 86),Z2143,Z2143⟩,⟨(R u49 Z2929 49),(R Z6386 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z459,Z3793,(R Z7389 u116 116),Z459⟩,⟨Z1362,(R Z4933 u76 76),Z1362,Z1362⟩,⟨Z2318,(R Z5744 u96 96),Z2318,Z2318⟩,⟨Z3097,(R Z6560 u116 116),Z3097,Z3097⟩⟩,⟨⟨Z704,(R (R Z4080 u76 76) u96 96),(R (R (R Z7549 u88 88) u104 104) u116 116),Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5076 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6046 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3234 63),Z6675,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R Z7110 u92 92),(R u1 Z42 1)⟩,⟨Z936,Z4422,Z7723,Z936⟩,⟨Z1978,(R (R Z5326 u22 22) u86 86),Z1978,Z1978⟩,⟨(R (R Z2779 u22 22) u38 38),Z6234,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3665,(R Z7227 u92 92),(R u102 Z288 102)⟩,⟨Z1187,(R (R Z4752 u22 22) u86 86),(R Z7849 u116 116),Z1187⟩,⟨Z2189,Z5595,Z2189,Z2189⟩,⟨Z2976,Z6434,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z517 15),Z3842,(R Z7454 u104 104),(R u15 Z517 15)⟩,⟨Z1412,(R Z4953 u76 76),Z1412,Z1412⟩,⟨Z2358,Z5826,Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z6594,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4128 u22 22) u86 86),(R Z7573 u92 92),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5126,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,Z6086,Z2541,Z2541⟩,⟨(R u127 Z3255 127),(R Z6703 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3519,Z7127,(R u1 Z102 1)⟩,⟨Z970,Z4500,(R Z7752 u104 104),Z970⟩,⟨(R u36 Z2036 36),(R (R Z5362 u22 22) u86 86),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2841 127),Z6290,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3704,(R Z7258 u104 104),(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),(R (R Z4797 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2243,(R Z5636 u106 106),Z2243,Z2243⟩,⟨Z3018,(R (R Z6482 u92 92) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z589 u4 4),Z3874,(R (R Z7503 u88 88) u92 92),(R Z589 u4 4)⟩,⟨Z1470,(R (R Z5011 u76 76) u96 96),Z1470,Z1470⟩,⟨Z2390,(R Z5843 u106 106),Z2390,Z2390⟩,⟨Z3194,Z6627,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4191 u22 22) u86 86),(R Z7639 u92 92),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),Z5183,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2577 113),Z6126,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3272 63),(R Z6948 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3560,Z7151,(R (R u68 Z190 68) u100 100)⟩,⟨Z1038,(R Z4656 u106 106),(R Z7781 u104 104),Z1038⟩,⟨Z2108,(R (R (R Z5398 u22 22) u86 86) u106 106),Z2108,Z2108⟩,⟨Z2882,(R Z6339 u116 116),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z414 1),Z3745,(R Z7310 u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1323 90),Z4894,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u36 Z2259 36),Z5699,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3061 127),Z6526,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4000,(R (R Z7524 u88 88) u104 104),(R u79 Z659 79)⟩,⟨Z1503,(R Z5044 u76 76),Z1503,Z1503⟩,⟨Z2477,Z5866,Z2477,Z2477⟩,⟨Z3216,(R Z6650 u104 104),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4269 u22 22) u86 86) u96 96),(R (R Z7664 u92 92) u116 116),(R u15 Z763 15)⟩,⟨(R u36 (R Z1843 u4 4) 36),(R (R Z5206 u22 22) u86 86),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u36 Z2659 36),(R Z6160 u116 116),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3324,(R Z7018 u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,(R (R Z7088 u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4306 u22 22) u86 86),(R Z7694 u116 116),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1960 102),Z5308,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2743 113),Z6210,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,Z3619,Z7183,Z244⟩,⟨Z1151,Z4710,(R (R Z7827 u104 104) u116 116),Z1151⟩,⟨Z2147,Z5431,Z2147,Z2147⟩,⟨(R u113 Z2940 113),(R Z6398 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z472,Z3813,(R (R Z7404 u88 88) u104 104),Z472⟩,⟨(R Z1388 u92 92),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2329,(R Z5748 u96 96),Z2329,Z2329⟩,⟨(R (R Z3119 u92 92) u116 116),Z6567,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z710,(R Z4098 u76 76),(R Z7553 u88 88),Z710⟩,⟨Z1627,(R (R Z5082 u22 22) u86 86),Z1627,Z1627⟩,⟨(R u113 Z2528 113),Z6062,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3239 63),Z6682,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3489,(R Z7114 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,(R Z4444 u106 106),(R Z7734 u104 104),Z941⟩,⟨Z2001,(R (R (R Z5345 u22 22) u86 86) u106 106),Z2001,Z2001⟩,⟨Z2790,Z6250,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z302 15),Z3680,(R Z7236 u92 92),(R u15 Z302 15)⟩,⟨Z1191,(R (R Z4768 u22 22) u86 86),Z1191,Z1191⟩,⟨Z2217,(R (R Z5601 u96 96) u106 106),Z2217,Z2217⟩,⟨(R Z2988 u26 26),(R Z6454 u92 92),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),Z3848,(R Z7472 u104 104),(R u79 Z550 79)⟩,⟨(R Z1418 u26 26),(R Z4983 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2367,Z5830,Z2367,Z2367⟩,⟨(R u127 Z3162 127),(R Z6602 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4144,Z7604,(R u15 Z731 15)⟩,⟨(R u102 Z1757 102),(R Z5144 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2545 49),Z6094,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3259 127),(R Z6707 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3525,Z7131,(R u68 (R u65 Z116 65) 68)⟩,⟨Z975,(R Z4542 u96 96),Z7758,Z975⟩,⟨Z2040,(R (R (R Z5368 u22 22) u86 86) u96 96),Z2040,Z2040⟩,⟨(R u127 Z2850 127),Z6306,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z356,Z3716,(R Z7273 u104 104),Z356⟩,⟨(R u90 Z1267 90),(R Z4854 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2247 36),Z5647,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3025 63),(R Z6490 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z619 15),Z3879,(R (R Z7507 u88 88) u92 92),(R u15 Z619 15)⟩,⟨Z1480,(R Z5032 u76 76),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5847 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3198,(R Z6634 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),(R Z4212 u96 96),(R (R Z7645 u92 92) u104 104),(R u79 Z750 79)⟩,⟨(R u36 Z1819 36),Z5187,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2598 49),Z6135,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),(R Z6955 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z194,Z3578,(R (R Z7155 u104 104) u116 116),Z194⟩,⟨(R Z1048 u22 22),(R Z4668 u106 106),Z7790,(R Z1048 u22 22)⟩,⟨Z2125,(R (R (R Z5402 u22 22) u86 86) u106 106),Z2125,Z2125⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6354 u88 88) u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3756,Z7321,(R u1 Z424 1)⟩,⟨(R u90 Z1333 90),Z4900,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2274,(R Z5726 u96 96),Z2274,Z2274⟩,⟨Z3073,Z6538,Z3073,Z3073⟩⟩,⟨⟨Z676,Z4028,(R (R Z7528 u88 88) u116 116),Z676⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5049 u76 76),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2493,Z5870,Z2493,Z2493⟩,⟨Z3220,Z6655,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4282 u22 22) u86 86),(R (R (R Z7670 u92 92) u104 104) u116 116),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),Z5239,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2666 36),Z6170,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3343,Z7027,Z3343,Z3343⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3380,(R Z7046 u104 104),(R u1 Z7 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4292 u22 22) u86 86),(R Z7677 u92 92),(R (R Z810 u76 76) u96 96)⟩,⟨(R u102 Z1900 102),Z5257,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2705 49),(R Z6187 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3591,Z7161,(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),Z4682,(R Z7802 u104 104),(R Z1071 u86 86)⟩,⟨Z2135,(R (R Z5407 u22 22) u86 86),Z2135,Z2135⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6366 u88 88),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R (R Z7340 u92 92) u116 116),(R u65 Z441 65)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z4917 u76 76),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5731 u96 96),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3087,Z6547,Z3087,Z3087⟩⟩,⟨⟨Z691,(R Z4052 u76 76),(R Z7537 u88 88),Z691⟩,⟨(R u90 Z1545 90),(R (R Z5057 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2505 u104 104),Z5931,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3225,(R Z6663 u116 116),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,(R Z7093 u88 88),(R u65 Z30 65)⟩,⟨(R u90 Z905 90),Z4340,(R Z7705 u104 104),(R u90 Z905 90)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z5319 u22 22) u86 86),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2755,Z6219,Z2755,Z2755⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3639,(R Z7205 u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1168,Z4722,(R Z7832 u104 104),Z1168⟩,⟨Z2152,Z5442,Z2152,Z2152⟩,⟨(R u113 Z2953 113),Z6411,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3827,(R Z7425 u92 92),(R Z484 u26 26)⟩,⟨Z1399,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z1399,Z1399⟩,⟨Z2347,(R Z5819 u106 106),Z2347,Z2347⟩,⟨Z3124,(R Z6576 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z717,(R Z4114 u76 76),(R Z7559 u88 88),Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5087 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),Z6071,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),(R Z6691 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,Z7119,(R u65 Z67 65)⟩,⟨Z952,Z4468,Z7740,Z952⟩,⟨Z2022,(R (R Z5351 u22 22) u86 86),Z2022,Z2022⟩,⟨Z2806,(R Z6266 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3690,Z7247,(R u15 Z320 15)⟩,⟨Z1202,(R (R Z4787 u22 22) u86 86),Z1202,Z1202⟩,⟨Z2230,Z5626,Z2230,Z2230⟩,⟨(R u90 Z2995 90),(R Z6471 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z562 u76 76),Z3860,(R (R Z7494 u88 88) u104 104),(R Z562 u76 76)⟩,⟨Z1455,(R Z4990 u76 76),Z1455,Z1455⟩,⟨Z2377,Z5835,Z2377,Z2377⟩,⟨Z3175,Z6611,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z737 15),Z4168,Z7622,(R u15 Z737 15)⟩,⟨(R u36 Z1772 36),Z5169,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2550 49),Z6103,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),Z6890,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,(R Z7138 u104 104),(R u65 Z128 65)⟩,⟨Z985,Z4626,(R Z7767 u116 116),Z985⟩,⟨(R Z2054 u38 38),(R (R (R Z5390 u22 22) u86 86) u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2870,(R Z6322 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R Z379 u4 4),Z3724,Z7282,(R Z379 u4 4)⟩,⟨Z1277,Z4879,Z1277,Z1277⟩,⟨Z2252,(R Z5661 u96 96),Z2252,Z2252⟩,⟨Z3042,Z6510,Z3042,Z3042⟩⟩,⟨⟨(R u79 Z645 79),Z3885,(R Z7512 u88 88),(R u79 Z645 79)⟩,⟨Z1492,(R (R Z5037 u76 76) u106 106),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5855,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3209,(R Z6640 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4254 u22 22) u86 86),(R Z7650 u92 92),(R u79 Z755 79)⟩,⟨(R u36 Z1826 36),(R (R (R Z5197 u22 22) u86 86) u96 96),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2633 113),(R Z6144 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R Z3316 u96 96),(R Z6985 u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3397,Z7067,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4298 u22 22) u86 86),(R Z7681 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R Z5267 u96 96),Z1913,Z1913⟩,⟨(R u49 Z2718 49),Z6195,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3602,Z7169,(R u65 Z226 65)⟩,⟨Z1129,Z4692,(R (R Z7820 u104 104) u116 116),Z1129⟩,⟨Z2140,(R (R Z5411 u22 22) u86 86),Z2140,Z2140⟩,⟨(R u49 Z2920 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3767,(R Z7363 u104 104),(R u65 Z450 65)⟩,⟨Z1350,(R Z4924 u76 76),Z1350,Z1350⟩,⟨Z2312,(R (R Z5737 u96 96) u106 106),Z2312,Z2312⟩,⟨Z3094,Z6555,Z3094,Z3094⟩⟩,⟨⟨Z697,(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R Z7546 u88 88) u104 104),Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5072,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6034,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3229,Z6670,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z7106,Z35⟩,⟨Z923,Z4356,(R Z7716 u104 104),Z923⟩,⟨(R u102 Z1975 102),(R (R Z5323 u22 22) u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6227,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3656,(R Z7211 u88 88),(R u102 Z282 102)⟩,⟨(R Z1179 u88 88),(R (R Z4740 u76 76) u96 96),Z7845,(R Z1179 u88 88)⟩,⟨Z2156,Z5501,Z2156,Z2156⟩,⟨Z2961,Z6426,Z2961,Z2961⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3831,Z7439,(R (R Z507 u76 76) u106 106)⟩,⟨Z1403,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1403,Z1403⟩,⟨Z2352,Z5823,Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R Z6590 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z721,(R (R Z4125 u22 22) u86 86),(R Z7563 u88 88),Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5116 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),Z6079,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),Z6698,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,Z7124,(R u65 Z71 65)⟩,⟨Z966,Z4494,(R Z7749 u104 104),Z966⟩,⟨(R Z2028 u104 104),(R (R Z5359 u22 22) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2834 127),Z6278,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3699,(R Z7254 u116 116),(R u79 Z335 79)⟩,⟨(R Z1256 u26 26),(R (R Z4794 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2240,(R Z5633 u106 106),Z2240,Z2240⟩,⟨(R u90 Z3006 90),(R Z6476 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z581,Z3866,(R Z7500 u88 88),Z581⟩,⟨Z1466,(R (R Z5008 u76 76) u96 96),Z1466,Z1466⟩,⟨Z2384,(R Z5839 u106 106),Z2384,Z2384⟩,⟨Z3185,(R Z6619 u116 116),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z743 79),Z4180,(R Z7631 u116 116),(R u79 Z743 79)⟩,⟨Z1808,(R Z5176 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2574 113),(R Z6115 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3269 63),Z6900,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3555,Z7144,(R u68 Z179 68)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z4640,(R Z7777 u104 104),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2104,(R (R Z5395 u22 22) u86 86),Z2104,Z2104⟩,⟨Z2878,Z6331,Z2878,Z2878⟩⟩,⟨⟨Z406,Z3739,Z7296,Z406⟩,⟨(R u90 Z1320 90),(R Z4886 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u36 Z2256 36),(R Z5691 u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3051 127),Z6519,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z3986 u22 22) u86 86),(R (R Z7519 u88 88) u116 116),(R u79 Z656 79)⟩,⟨Z1497,(R (R Z5041 u76 76) u106 106),Z1497,Z1497⟩,⟨Z2465,Z5863,Z2465,Z2465⟩,⟨Z3213,(R Z6646 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4264 u22 22) u86 86),(R (R Z7657 u92 92) u116 116),(R u15 Z760 15)⟩,⟨(R u36 Z1835 36),(R (R Z5203 u22 22) u86 86),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2645 u116 116),Z6151,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3321,(R Z7009 u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R (R Z7083 u88 88) u92 92),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4302 u22 22) u86 86),(R (R Z7686 u92 92) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1957 102),(R Z5297 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2732 113),Z6203,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3616,(R Z7174 u88 88),(R u65 Z237 65)⟩,⟨Z1136,Z4699,(R (R Z7824 u104 104) u116 116),Z1136⟩,⟨Z2144,(R (R Z5415 u22 22) u86 86),Z2144,Z2144⟩,⟨(R u49 Z2930 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z460,Z3794,(R (R Z7399 u88 88) u92 92),Z460⟩,⟨Z1364,(R Z4934 u76 76),Z1364,Z1364⟩,⟨Z2319,(R Z5745 u96 96),Z2319,Z2319⟩,⟨Z3100,Z6562,Z3100,Z3100⟩⟩,⟨⟨Z705,(R Z4090 u76 76),(R (R Z7550 u88 88) u104 104),Z705⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),Z6050,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),(R Z6678 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R (R Z7111 u92 92) u104 104),(R u1 Z43 1)⟩,⟨Z937,(R Z4426 u96 96),(R Z7727 u116 116),Z937⟩,⟨Z1980,(R (R Z5340 u22 22) u86 86),Z1980,Z1980⟩,⟨Z2781,(R Z6238 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z291 102),Z3666,(R (R Z7231 u92 92) u104 104),(R u102 Z291 102)⟩,⟨Z1188,(R Z4757 u96 96),(R Z7852 u116 116),Z1188⟩,⟨Z2211,Z5596,Z2211,Z2211⟩,⟨Z2977,(R Z6439 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z518 15),Z3843,Z7459,(R u15 Z518 15)⟩,⟨Z1413,(R (R Z4955 u76 76) u96 96),Z1413,Z1413⟩,⟨Z2360,Z5827,Z2360,Z2360⟩,⟨(R u127 Z3152 127),Z6595,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4132,(R Z7577 u92 92),(R u15 Z727 15)⟩,⟨Z1712,(R Z5131 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z6087,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),(R Z6704 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,Z7128,(R u1 Z104 1)⟩,⟨Z971,Z4502,(R Z7753 u104 104),Z971⟩,⟨(R u36 Z2037 36),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2846 127),(R Z6294 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3706,(R Z7262 u116 116),(R u79 Z344 79)⟩,⟨(R u90 Z1262 90),(R (R Z4798 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2244 36),(R Z5637 u106 106),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3019 63),(R (R Z6483 u92 92) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z590 u4 4),Z3875,(R (R Z7504 u88 88) u92 92),(R Z590 u4 4)⟩,⟨Z1471,(R (R Z5029 u76 76) u106 106),Z1471,Z1471⟩,⟨(R u102 Z2394 102),(R Z5844 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3195,(R Z6630 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4192 u22 22) u86 86),(R (R Z7640 u92 92) u116 116),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),Z5184,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2593 u116 116),Z6130,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨(R u63 Z3273 63),(R Z6949 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3561,(R Z7152 u104 104),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨(R Z1044 u22 22),(R Z4658 u106 106),Z7782,(R Z1044 u22 22)⟩,⟨Z2109,(R (R (R Z5399 u22 22) u86 86) u106 106),Z2109,Z2109⟩,⟨Z2883,Z6342,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z415 1),Z3746,(R (R Z7313 u88 88) u104 104),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),Z4896,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u36 Z2260 36),Z5700,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3062 127),Z6530,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4004,(R Z7525 u88 88),(R u79 Z660 79)⟩,⟨Z1504,(R Z5045 u76 76),Z1504,Z1504⟩,⟨Z2478,Z5867,Z2478,Z2478⟩,⟨Z3217,(R Z6651 u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4270 u22 22) u86 86) u96 96),(R (R Z7667 u92 92) u104 104),(R u15 Z764 15)⟩,⟨(R u36 (R Z1844 u4 4) 36),(R (R Z5207 u22 22) u86 86),(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R u36 Z2661 36),Z6162,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3325,(R (R Z7019 u104 104) u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R Z7089 u88 88),(R u65 Z25 65)⟩,⟨(R Z887 u22 22),(R (R Z4308 u22 22) u86 86),Z7696,(R Z887 u22 22)⟩,⟨(R u102 Z1967 102),Z5310,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2744 113),Z6211,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,Z3620,(R Z7185 u116 116),Z247⟩,⟨Z1153,Z4712,(R Z7828 u104 104),Z1153⟩,⟨Z2148,(R Z5432 u96 96),Z2148,Z2148⟩,⟨(R u113 Z2943 113),(R Z6399 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z474,Z3814,(R Z7406 u88 88),Z474⟩,⟨(R Z1389 u92 92),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2342,(R Z5749 u96 96),Z2342,Z2342⟩,⟨(R Z3120 u92 92),Z6570,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z711,(R Z4100 u76 76),(R (R Z7554 u88 88) u116 116),Z711⟩,⟨Z1628,(R (R Z5083 u22 22) u86 86),Z1628,Z1628⟩,⟨(R u113 Z2529 113),Z6063,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),Z6683,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3491,(R (R Z7115 u92 92) u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨Z948,Z4452,Z7735,Z948⟩,⟨Z2002,(R (R Z5346 u22 22) u86 86),Z2002,Z2002⟩,⟨(R u102 Z2791 102),Z6254,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3682,(R Z7237 u92 92),(R u15 Z305 15)⟩,⟨Z1192,Z4780,Z1192,Z1192⟩,⟨Z2218,(R Z5603 u96 96),Z2218,Z2218⟩,⟨(R Z2989 u26 26),(R Z6455 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z3849,(R Z7473 u104 104),(R u79 Z551 79)⟩,⟨(R Z1420 u26 26),(R (R Z4984 u76 76) u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2369 u38 38),Z5831,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3163 127),(R Z6603 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4146 u96 96),Z7611,(R u15 Z732 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5146 u96 96),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2546 49),Z6095,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3260 127),(R Z6708 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3536,Z7132,(R u68 (R u65 Z117 65) 68)⟩,⟨Z977,(R Z4548 u96 96),(R Z7760 u116 116),Z977⟩,⟨(R u36 Z2047 36),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2852 127),Z6308,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z369,Z3718,(R Z7274 u104 104),Z369⟩,⟨(R u90 Z1268 90),(R Z4855 u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2248,Z5650,Z2248,Z2248⟩,⟨(R u63 Z3030 63),Z6494,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z620 15),Z3880,(R (R Z7508 u88 88) u92 92),(R u15 Z620 15)⟩,⟨Z1481,(R Z5033 u76 76),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5848 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3199,(R Z6635 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z751 79),Z4242,(R Z7646 u92 92),(R u79 Z751 79)⟩,⟨(R u36 Z1820 36),Z5189,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2607 49),Z6136,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3293 127),Z6970,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3581,(R Z7156 u104 104),(R u1 Z199 1)⟩,⟨Z1049,(R Z4672 u106 106),Z7793,Z1049⟩,⟨(R Z2130 u106 106),(R (R Z5403 u22 22) u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6358 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z3758,Z7331,(R u1 Z426 1)⟩,⟨(R u90 Z1334 90),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5727 u96 96),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3075,Z6539,Z3075,Z3075⟩⟩,⟨⟨Z677,Z4032,(R Z7530 u88 88),Z677⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5050 u76 76),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R Z2501 u104 104),Z5883,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3221,Z6656,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4284 u22 22) u86 86),(R (R Z7671 u92 92) u104 104),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),Z5244,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2667 36),Z6174,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3372,(R Z7034 u116 116),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36802 ok36802)
