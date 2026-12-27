import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35079 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 765686706665242632) (lf 57349)) (node (lf 12953329821) (lf 927848738507571264) (lf 1098989367538040880) (lf 12953329821)) (node (lf 6912860231) (lf 927843789363068986) (lf 6912860231) (lf 6912860231)) (node (lf 1080992019110461608) (lf 945837291984273428) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2751668233) (lf 3359067) (lf 738667307924226060) (lf 2751668233)) (node (lf 128104447385737) (lf 864783491727163416) (lf 945864779573641286) (lf 128104447385737)) (node (lf 794705) (lf 8855392018564662329398) (lf 794705) (lf 794705)) (node (lf 16443662547) (lf 1099000915765919782) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 11544059928) (lf 8560136008302017871892) (lf 3422724115)) (node (lf 12282388627) (lf 837764099160358940) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 8043744303011894837332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018073) (lf 891820484734795844) (lf 17249018073) (lf 17249018073))) (node (node (lf 14698373275) (lf 1134999476013858856) (lf 801731996492890150) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 1008900885806055464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 118756383383560) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 118761349439570) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597575) (lf 3309875) (lf 7305757404690416893960) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1135014321366990912) (lf 882803388868755506) (lf 10773348921001831055364)) (node (lf 7047094341) (lf 1008919577772163150) (lf 7047094341) (lf 7047094341)) (node (lf 16980517099) (lf 105014366699556) (lf 16980517099) (lf 16980517099))) (node (node (lf 5033385995) (lf 3539297) (lf 7231970430594467725324) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 138550008840216) (lf 127557845188688) (lf 6862972516324592599178)) (node (lf 120410953375891) (lf 8265123232001670463546) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028083) (lf 105015306240048) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46730922074117) (lf 136350381572120) (lf 945837291782946836) (lf 46730922074117)) (node (lf 1548437) (lf 6863008536317934354460) (lf 1548437) (lf 1548437)) (node (lf 104576584825608357357895706) (lf 9150593986731289870426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1044942878508122180) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 131952938975299) (lf 909818390368567334) (lf 85837127663781805736230924)) (node (lf 103916399599773) (lf 9150422822457658785832) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852597349) (lf 122604942131212) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 134154915053663) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 891787499184635912) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 1008926174237950042) (lf 1044938474622943292) (lf 88859811120682653817520134)) (node (lf 15772377291) (lf 1135026964408533082) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 1004418176631062564) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 3252619) (lf 9002956940865608237068) (lf 95118293049483)) (node (lf 26941189316623) (lf 963883575726948376) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045589) (lf 8043744292016778559552) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 14496292912) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 927848736091652124) (lf 765702102780821540) (lf 1677910023)) (node (lf 11437512784544503480342) (lf 7822347314543632957468) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725987057693) (lf 115461539487826) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549821) (lf 1044943978019749958) (lf 16980549821) (lf 16980549821))) (node (node (lf 221207) (lf 1008913530592428078) (lf 972885283060613162) (lf 221207)) (node (lf 516151) (lf 8043744278822639026216) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 118756651819020) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 7231754255613330292744) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 118756383358984) (lf 2617368583)) (node (lf 57727112241189) (lf 1135039058432458864) (lf 972892981386952772) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 8855364992568851546158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 1004406082137194534) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3359103) (lf 891794094777827348) (lf 11745222791)) (node (lf 3288719401) (lf 1117015860944044056) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 9298113889528636407886) (lf 1761367) (lf 1761367)) (node (lf 1693423836756623476) (lf 1044957721042681906) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1261025489527685128) (lf 878297596123529256) (lf 882795692287361060) (lf 1261025489527685128)) (node (lf 1531963) (lf 9150566931048665137180) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 1004400582565707784) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 1098989367538212938) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 1116999922186387510) (lf 891820483057057840) (lf 1564823)) (node (lf 565315) (lf 954858790057574446) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 122605479002132) (lf 8121032807) (lf 8121032807)) (node (lf 3490077) (lf 9002677715489687502856) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3260715) (lf 801715503818473480) (lf 155655)) (node (lf 1335331) (lf 963877535526600768) (lf 127550328799280) (lf 1335331)) (node (lf 127008023044231) (lf 1116994973712973882) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 122610043224084) (lf 1925227) (lf 1925227))) (node (node (lf 92368171745412) (lf 3490139) (lf 8560054939110678544396) (lf 92368171745412)) (node (lf 32438747488267) (lf 1134999473395925016) (lf 1098987168514932806) (lf 32438747488267)) (node (lf 50033618231379) (lf 9298239977124063477814) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 882798991828877354) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 107214597963800) (lf 972885281584218132) (lf 10134659219)) (node (lf 133603213631667) (lf 963864888726962204) (lf 133603213631667) (lf 133603213631667)) (node (lf 136904298930389) (lf 9150566961834990714964) (lf 136904298930389) (lf 136904298930389)) (node (lf 8389615723) (lf 1004413780731969604) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129237069845) (lf 102266125443130) (lf 118758396264486) (lf 51129237069845)) (node (lf 35738222026781) (lf 6715398561528040243240) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 1044909887320743944) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 1044950569250971730) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3506487) (lf 8560136001704948105224) (lf 1335443)) (node (lf 95119098552453) (lf 1008919579315667022) (lf 882808886426894396) (lf 95119098552453)) (node (lf 1477237857080344584) (lf 1008922876307046484) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1925293) (lf 860290893927120932) (lf 1925293) (lf 1925293))) (node (node (lf 11476770955) (lf 3211625) (lf 882782498147827724) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 864793387331960856) (lf 1099005860212703312) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 9298167921729048674362) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 107764957872176) (lf 16980549875) (lf 16980549875))) (node (node (lf 10182981046450943836164) (lf 756694358065217564) (lf 1044953870738718740) (lf 10182981046450943836164)) (node (lf 2007189) (lf 7084387479601361141788) (lf 2007189) (lf 2007189)) (node (lf 999919527894007962) (lf 9298276025712291807322) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727732084797) (lf 1098986069003329604) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 103914654638221) (lf 138550009159804) (lf 9003056034351061729318) (lf 103914654638221)) (node (lf 16980123837) (lf 9150449844055423057960) (lf 16980123837) (lf 16980123837)) (node (lf 7852564517) (lf 882810539720867852) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 127558314950748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 972888579313844232) (lf 11074084997)) (node (lf 127004935774343) (lf 1117012562409111587) (lf 891820483728162884) (lf 127004935774343)) (node (lf 8634058124478159274122) (lf 1117024660526923888) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 122606553104420) (lf 7449927727) (lf 7449927727))) (node (node (lf 774704907278172292) (lf 3449251) (lf 9003056020057410568204) (lf 774704907278172292)) (node (lf 61026049810447) (lf 1117005965339246616) (lf 61026049810447) (lf 61026049810447)) (node (lf 119311307530389) (lf 8855419045659984740416) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 127556167467056) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 963877533110681628) (lf 891802890870849572) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 8855364982673246896156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 630578720997998600) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1099000917913403462) (lf 1056879) (lf 1056879))) (node (node (lf 778263) (lf 1116999921649516590) (lf 882803388063301680) (lf 778263)) (node (lf 1564855) (lf 8265123222106065813544) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 122604942491660) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 630578720796672008) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3539279) (lf 1098953083654471688) (lf 10134560903)) (node (lf 26940786647049) (lf 756690501989793816) (lf 118760409890884) (lf 26940786647049)) (node (lf 131405532684431) (lf 8265123225404600696878) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 1004413778718703654) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3288457229) (lf 3506559) (lf 118757188304916) (lf 3288457229)) (node (lf 7583703087) (lf 1135043453861691416) (lf 7583703087) (lf 7583703087)) (node (lf 12617996332616565440534) (lf 9150548944137946316878) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554793) (lf 1004410481660166204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 864783498371137576) (lf 8560181053094384680996) (lf 3959660571)) (node (lf 32439015923739) (lf 9298167905236374257692) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589668568) (lf 882780300131205128) (lf 140752589668568) (lf 140752589668568)) (node (lf 2056383) (lf 122609640030288) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 878307492936286266) (lf 107758314094640) (lf 8191210140627507527822)) (node (lf 1614019) (lf 1080959579624177710) (lf 1614019) (lf 1614019)) (node (lf 8121098345) (lf 1004406080929234964) (lf 8121098345) (lf 8121098345)) (node (lf 3440927) (lf 7231862342004387381256) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 909801896485978120) (lf 1106053)) (node (lf 417827) (lf 1008913531800387648) (lf 1044950569250865200) (lf 417827)) (node (lf 1035945575395639430) (lf 963875884916981824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958123) (lf 1044916484390510612) (lf 1958123) (lf 1958123))) (node (node (lf 11275411590) (lf 3277149) (lf 891789696731316236) (lf 11275411590)) (node (lf 10994736881380117200906) (lf 105564659515416) (lf 1044946171204337738) (lf 10994736881380117200906)) (node (lf 102158438020455122562727954) (lf 8855301948771138011194) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 105014769614890) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 107215269134360) (lf 891794095449096212) (lf 12013723795)) (node (lf 1466517) (lf 1116987276057837596) (lf 1466517) (lf 1466517)) (node (lf 136354006221012) (lf 8265123247394833252438) (lf 136354006221012) (lf 136354006221012)) (node (lf 16980599027) (lf 945863686705791044) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 116561320181844) (lf 6936777503711955402790) (lf 51129237020685)) (node (lf 1423205656064114716) (lf 8264925063722461151272) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892515) (lf 860268902083624972) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 1099000918718709842) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3506491) (lf 7748515291257270468616) (lf 872488965)) (node (lf 1368103) (lf 1135020368882270286) (lf 891816085681651772) (lf 1368103)) (node (lf 50033081278475) (lf 981902378054402134) (lf 50033081278475) (lf 50033081278475)) (node (lf 2072817) (lf 891817740586237988) (lf 2072817) (lf 2072817))) (node (node (lf 11476885643) (lf 3457393) (lf 909804096717406220) (lf 11476885643)) (node (lf 12684992683) (lf 927847081589604376) (lf 1098993765584699474) (lf 12684992683)) (node (lf 51132995625029) (lf 7896134310629814681664) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 122608834625584) (lf 16712114389) (lf 16712114389))) (node (node (lf 14295408787) (lf 878297595318222876) (lf 9003056024455457079316) (lf 14295408787)) (node (lf 16443023509) (lf 9150422815860589019164) (lf 16443023509) (lf 16443023509)) (node (lf 53332555817045) (lf 9298276037806919712880) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 108858027147334) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 846764701413228692) (lf 864786796906020910) (lf 93463857463338) (lf 846764701413228692)) (node (lf 12684992669) (lf 8265069178910537269288) (lf 12684992669) (lf 12684992669)) (node (lf 15638241477) (lf 1004411577950584844) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 1099005860212703327) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3375433) (lf 118756383260680) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 1135026965952036954) (lf 9002902928456405270596) (lf 6715398561535624495238)) (node (lf 1613965) (lf 8855256906177794457646) (lf 1613965) (lf 1613965)) (node (lf 16175194319) (lf 1098983323445657636) (lf 16175194319) (lf 16175194319))) (node (node (lf 385039) (lf 3219847) (lf 9002749779680795328532) (lf 385039)) (node (lf 131403384971431) (lf 1080980466318344216) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771141) (lf 9150666030031676768320) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 1004410480989077554) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 118758262046756) (lf 14429642887)) (node (lf 12953510057) (lf 8265096193911231774748) (lf 12953510057) (lf 12953510057)) (node (lf 778319) (lf 860277697908342792) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 945866978798223434) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 864791194952532022) (lf 118759201587248) (lf 1319055)) (node (lf 11806492703664705601584) (lf 9298167911833444024360) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15638257831) (lf 1098955282677751820) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 6936642379230459625480) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 6936642381429482881036) (lf 13355835527)) (node (lf 11342766245) (lf 927827290380009496) (lf 1098986069003305028) (lf 11342766245)) (node (lf 1071978770998018190) (lf 9298239972726016966702) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 945860936248999974) (lf 1990771) (lf 1990771))) (node (node (lf 3288604685) (lf 107214597963811) (lf 8560090972305744085012) (lf 3288604685)) (node (lf 7583834161) (lf 7600815248872875294748) (lf 7583834161) (lf 7583834161)) (node (lf 135804250415315) (lf 9150566958536455831630) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283625) (lf 103360469008444) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361555) (lf 981891932425502760) (lf 1044925280483409956) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 783720904437121064) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 909832137216704520) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 6376095824) (lf 1958111) (lf 1958111))) (node (node (lf 4362346525) (lf 981886984287633466) (lf 945864778902454320) (lf 4362346525)) (node (lf 1613893) (lf 864791195556511798) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 891794096455729172) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195173) (lf 738665111853760520) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 1044909887320358920) (lf 1597573)) (node (lf 1466531) (lf 1080971125838446656) (lf 134154915053616) (lf 1466531)) (node (lf 4765294601) (lf 1116998272247857216) (lf 4765294601) (lf 4765294601)) (node (lf 16040943787) (lf 1099000914557960212) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3440993) (lf 76971988353036) (lf 5033271307)) (node (lf 102815948431499) (lf 119858310889496) (lf 115454895603792) (lf 102815948431499)) (node (lf 118211795902611) (lf 8855364999165921312826) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329300565) (lf 122610043404330) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1220629) (lf 123156241842200) (lf 81370035126292) (lf 1220629)) (node (lf 12013838485) (lf 7822203199355556839452) (lf 12013838485) (lf 12013838485)) (node (lf 51133398278219) (lf 8855446079352376918102) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 122610043617348) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 123156846370912) (lf 846767994779959334) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 8855256902879259574312) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 860278797688422412) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 127557845901416) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 9002893888271801679880) (lf 1409392645)) (node (lf 56628540137479) (lf 1008923977362178134) (lf 909830484191166524) (lf 56628540137479)) (node (lf 99740291233317385788735498) (lf 1135024765385277526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980418733) (lf 105014366961700) (lf 16980418733) (lf 16980418733))) (node (node (lf 1155085) (lf 3178869) (lf 76971988615180) (lf 1155085)) (node (lf 12684992653) (lf 1080969471201902616) (lf 1099005866923688040) (lf 12684992653)) (node (lf 46734814781461) (lf 8043735284817523802176) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 14965932080) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14295408773) (lf 878304192388087836) (lf 972868789983297572) (lf 14295408773)) (node (lf 65424633258023) (lf 8265006121918684200988) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 12818571312) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599029) (lf 122610043633734) (lf 16980599029) (lf 16980599029))) (node (node (lf 270363) (lf 954858789453594670) (lf 1044928579018031146) (lf 270363)) (node (lf 9298023808194401632412) (lf 8265096200508301541416) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876133) (lf 76972189941772) (lf 1876133) (lf 1876133)) (node (lf 3293453) (lf 6124949611188743929864) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 972892977360420872) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 1117015865977405536) (lf 118760409792580) (lf 8486322024707295297670)) (node (lf 61028331806791) (lf 8265006131814288850990) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911055) (lf 105014500917286) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723143) (lf 3441021) (lf 8560054943508725055508) (lf 5301723143)) (node (lf 1071961176664260750) (lf 1008926169741606936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070630109380) (lf 8043735292514105196622) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9150697582724241866934) (lf 118759201955890) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330320810210796666888) (lf 1134996726765027356) (lf 7231970443788607258660) (lf 10330320810210796666888)) (node (lf 2040001) (lf 8265105201110486532124) (lf 2040001) (lf 2040001)) (node (lf 1827023) (lf 860280996443275272) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 122610043666506) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 981891933365026870) (lf 103359462211632) (lf 1269903)) (node (lf 17248559293) (lf 819750801236213806) (lf 17248559293) (lf 17248559293)) (node (lf 16577781927) (lf 860280997248581652) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 7748299118475156291592) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 972858892767887372) (lf 7305658333200028598407)) (node (lf 15637749927) (lf 1116978477548142616) (lf 118760544010310) (lf 15637749927)) (node (lf 663631) (lf 9150449851752004452406) (lf 663631) (lf 663631)) (node (lf 8255332403) (lf 105014501277734) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035389090458612383756) (lf 89620666875928) (lf 846758099175309332) (lf 10035389090458612383756)) (node (lf 11289668611578869858322) (lf 9150341751067296202780) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798002144061571270) (lf 9298167932724164952142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114409) (lf 122610043551804) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550627475) (lf 1080956277062393896) (lf 9003056033251550101540) (lf 12550627475)) (node (lf 138001394393259) (lf 927836092513239080) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 122604673957896) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 127558314950736) (lf 2105473) (lf 2105473))) (node (node (lf 6509830169) (lf 1116999922454822970) (lf 1098987168514752560) (lf 6509830169)) (node (lf 15369543813) (lf 1080963977670688822) (lf 15369543813) (lf 15369543813)) (node (lf 132506789388457) (lf 105013293219860) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 747672310303211528) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 972870987127537672) (lf 90117)) (node (lf 15100813469) (lf 954868685058244672) (lf 115454224498736) (lf 15100813469)) (node (lf 127008023109831) (lf 954865387127341114) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425576) (lf 1004418175557320724) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 204809) (lf 3391835) (lf 738667310071709708) (lf 204809)) (node (lf 15637749897) (lf 954855485616750616) (lf 8560235114981610897478) (lf 15637749897)) (node (lf 925777) (lf 8265123229802647207990) (lf 925777) (lf 925777)) (node (lf 16443662515) (lf 105014769352746) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570207763) (lf 13087637528) (lf 7305793440084505690132) (lf 5570207763)) (node (lf 12550824083) (lf 864785696924631068) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509781) (lf 8265105231896812109908) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712016089) (lf 1004411581708681284) (lf 16712016089) (lf 16712016089))) (node (node (lf 8043618171440365453450) (lf 95669055676462) (lf 846767993437683750) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 1080958479844114472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 122610043125768) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 122610043732050) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204363) (lf 3326259) (lf 846751502105542664) (lf 1204363)) (node (lf 10773348921001831055364) (lf 954876381639639118) (lf 972885283597484082) (lf 10773348921001831055364)) (node (lf 5436383241) (lf 1080977171810222158) (lf 5436383241) (lf 5436383241)) (node (lf 1974507) (lf 122606552743972) (lf 1974507) (lf 1974507))) (node (node (lf 5033517067) (lf 3162467) (lf 846753701128798220) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 864786790262095896) (lf 134154915053648) (lf 8633913991695816810658)) (node (lf 133605092909203) (lf 8855419042361449857082) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 122607492284464) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182728842672787832836) (lf 136352529055768) (lf 8560235087493820203028) (lf 10182728842672787832836)) (node (lf 2007229) (lf 7084369465202851627036) (lf 2007229) (lf 2007229)) (node (lf 104576584825607806998102042) (lf 9298167939321234718810) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298289549712696230074) (lf 1044942872669577284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 131954482970736) (lf 118758396526630) (lf 86322065875085)) (node (lf 139100906021037) (lf 9297996775047603634216) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047258181) (lf 860285394758287372) (lf 7047258181) (lf 7047258181)) (node (lf 9482761497348356702400) (lf 134155385634932) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 8560181037701221892104) (lf 4630814725)) (node (lf 100617059377319) (lf 1008926176385433690) (lf 118759873019964) (lf 100617059377319)) (node (lf 14698504331) (lf 1080987067414872160) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 118760074936356) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3375481) (lf 118756651794444) (lf 10537246859)) (node (lf 61026184060967) (lf 981897974504865816) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327135043605) (lf 8265105220901695832128) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 14967046192) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 954852741669879836) (lf 801730896981262372) (lf 3691192343)) (node (lf 12282388647) (lf 7896134290838605381660) (lf 12282388647) (lf 12282388647)) (node (lf 68725718556701) (lf 14497079391) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975676) (lf 1044943972181205062) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 221199) (lf 1080959579020197934) (lf 118758664962090) (lf 221199)) (node (lf 516143) (lf 8855401018067335692328) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 122610043158540) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 7305541231908302716936) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617434119) (lf 3440975) (lf 1044953869933412360) (lf 2617434119)) (node (lf 26940786663433) (lf 1135039060579942512) (lf 945863680062013508) (lf 26940786663433)) (node (lf 100949364644899552838074382) (lf 9150512897748741242926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 882810541465698342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13892706439) (lf 3383707) (lf 909808493555744788) (lf 13892706439)) (node (lf 62125695688745) (lf 1135030259721961496) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426781003847) (lf 8043744299713359953998) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693419988264583272) (lf 1099000916571226162) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261025489527668744) (lf 819747502097350696) (lf 972885282657959972) (lf 1261025489527668744)) (node (lf 33539064487979) (lf 9298140883638609985564) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095471648) (lf 860290892048072712) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 1099000918181838922) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 1135007172595253302) (lf 107757508788272) (lf 1826967)) (node (lf 581699) (lf 963865989312331822) (lf 581699) (lf 581699)) (node (lf 7047274537) (lf 860285395295158292) (lf 7047274537) (lf 7047274537)) (node (lf 3522845) (lf 6125057697579801018376) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3309867) (lf 846751500763267080) (lf 155659)) (node (lf 303139) (lf 981890282822516800) (lf 134148203872304) (lf 303139)) (node (lf 1035945575865442498) (lf 1135009372222488634) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960491) (lf 105013293318164) (lf 7449960491) (lf 7449960491))) (node (node (lf 9195012228) (lf 3539291) (lf 801717702841729036) (lf 9195012228)) (node (lf 10994520702000933650442) (lf 95669054717976) (lf 9003056051943247773766) (lf 10994520702000933650442)) (node (lf 102158438020456222141603906) (lf 9298276005921082507318) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 1004410480452206634) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 102265520603160) (lf 882786896999645204) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 981879287236476956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1117015867454570708) (lf 9298140914424935563348) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8389615707) (lf 107764957970500) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569883) (lf 105564660326464) (lf 91265639514150) (lf 51131384569883)) (node (lf 68723839311931) (lf 6862972514117985091624) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 1044957718224109576) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 1044957723190165586) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3522871) (lf 9002857859474782650376) (lf 1597587)) (node (lf 11342749829) (lf 1080977171206242382) (lf 972885284268572732) (lf 11342749829)) (node (lf 1477237857751449608) (lf 1080980470345105492) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16980517093) (lf 882810541331480612) (lf 16980517093) (lf 16980517093))) (node (node (lf 13624254603) (lf 3285391) (lf 972885281047347212) (lf 13624254603)) (node (lf 95119232770189) (lf 981886979388424216) (lf 118761349414994) (lf 95119232770189)) (node (lf 8929206032956583854226) (lf 9298239979323086733370) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662549) (lf 107758515421232) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981046451145187332) (lf 878294296783290396) (lf 1098997066267262996) (lf 10182981046451145187332)) (node (lf 12684927125) (lf 7822257242551085383708) (lf 12684927125) (lf 12684927125)) (node (lf 1126021967331868826) (lf 9150666047623862812768) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 1099000917779185732) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386137229) (lf 819750800632234030) (lf 801734195516145706) (lf 103914386137229)) (node (lf 106115557073053) (lf 9298023796645367906344) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778560549) (lf 882782499154460684) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 134153237332060) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 909801897694150664) (lf 13221568645)) (node (lf 100617059360903) (lf 1117012562409111619) (lf 972886384317087812) (lf 100617059360903)) (node (lf 1663173) (lf 1135039059036438640) (lf 1663173) (lf 1663173)) (node (lf 7449731119) (lf 1044940127917113380) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3506553) (lf 738671705970737172) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 1135020364117164056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704470319301) (lf 9150566950839874437184) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130775) (lf 134153237332016) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 981874339434151964) (lf 909817289648767012) (lf 12282159251)) (node (lf 1581239) (lf 9150512887853136592924) (lf 1581239) (lf 1581239)) (node (lf 794719) (lf 1004379691844468744) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 111063492853834) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 1135002774548742190) (lf 909824986230177840) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 8855419032465845207080) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 1044940126306500620) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 8559919828922833928200) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 9003056017858387312648) (lf 11208302727)) (node (lf 57727649128485) (lf 94568469200920) (lf 1044953873959944260) (lf 57727649128485)) (node (lf 1071978770998051014) (lf 9150566940944269787182) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194345) (lf 105014501179430) (lf 16175194345) (lf 16175194345))) (node (node (lf 3288457225) (lf 3539327) (lf 81370034864148) (lf 3288457225)) (node (lf 4362477609) (lf 774711505353768988) (lf 4362477609) (lf 4362477609)) (node (lf 12618104422856248672278) (lf 9298122896727891165262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775456473) (lf 1004411581171810364) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107144219) (lf 878307491728326696) (lf 9002902910864219226148) (lf 6107144219)) (node (lf 67623924949035) (lf 9150666010240467468316) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709958062240) (lf 1004410478170505224) (lf 123709958062240) (lf 123709958062240)) (node (lf 2023663) (lf 14496292944) (lf 2023663) (lf 2023663))) (node (node (lf 1318945) (lf 927843788759089210) (lf 1044942872669356080) (lf 1318945)) (node (lf 1630403) (lf 1116988376643207214) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 882810540257738772) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 7305649318299359805448) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 74772159791112) (lf 1138821)) (node (lf 1351843) (lf 1080969471201902627) (lf 1098993765584617520) (lf 1351843)) (node (lf 8486466157489704943750) (lf 981890283426496576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 1044957719029415956) (lf 2056427) (lf 2056427))) (node (node (lf 11275411588) (lf 3318163) (lf 76971183046668) (lf 11275411588)) (node (lf 102816082665643) (lf 113261241024536) (lf 118760812544074) (lf 102816082665643)) (node (lf 102158438020456222074355730) (lf 9150449853951027707962) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867123) (lf 93464864358442) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013756563) (lf 113260637044760) (lf 891794096254402580) (lf 12013756563)) (node (lf 2007219) (lf 1135001674567352348) (lf 2007219) (lf 2007219)) (node (lf 136354476007638) (lf 8855419057754612645974) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599019) (lf 945863680263340100) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 117659288232022) (lf 801731999311478822) (lf 51131384569877)) (node (lf 12953559227) (lf 8855220874082240544808) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 666609717040283660) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 14497079388) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 972885280778911752) (lf 1409359877)) (node (lf 30239724216359) (lf 1008922875703066708) (lf 891816086486958140) (lf 30239724216359)) (node (lf 12175256455500754599946) (lf 1008923975818674262) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16980517037) (lf 1004411579561197604) (lf 16980517037) (lf 16980517037))) (node (node (lf 13624369291) (lf 3482023) (lf 9002920912068589207564) (lf 13624369291)) (node (lf 11611234445) (lf 954868679756480536) (lf 9003056058540317540434) (lf 11611234445)) (node (lf 64327672045651) (lf 8043708263219759530048) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980549861) (lf 111063492804656) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312389) (lf 819744752848519196) (lf 747687701318516772) (lf 10537312389)) (node (lf 1098981675118133396) (lf 9297996768450533867548) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725987057755) (lf 105013293342740) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227422780) (lf 122608834707526) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 846764701413228684) (lf 878307492130979886) (lf 945849385739485226) (lf 846764701413228684)) (node (lf 16980091053) (lf 8855364989270316662824) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 909832137485139980) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 1099005867393450088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 74772965359624) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 1080987066810892384) (lf 909834882237677636) (lf 8486322024707362447522)) (node (lf 13557596300) (lf 9297996778346138517550) (lf 13557596300) (lf 13557596300)) (node (lf 16175194287) (lf 1098968476817285156) (lf 16175194287) (lf 16175194287))) (node (node (lf 647183) (lf 3375485) (lf 747678905225494548) (lf 647183)) (node (lf 131403384971407) (lf 1117009263874179096) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307415701) (lf 9298239982621621616704) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 1004411580500721714) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 1080953531236483100) (lf 90166127886372) (lf 14429905047)) (node (lf 16711688375) (lf 8855392004271011168284) (lf 16711688375) (lf 16711688375)) (node (lf 1843423) (lf 1004392885984198664) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 1004418179181199434) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 878307492667850806) (lf 1044932977064558640) (lf 1564833)) (node (lf 11806492703664705601568) (lf 9150666016837537234984) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 860277698713649172) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 7231790284410349322248) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 7231790286609372577804) (lf 11208417415)) (node (lf 92919941079177) (lf 981870486713761816) (lf 9003056050843736145988) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 9297996782744185028662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 1004418176765280294) (lf 7852679251) (lf 7852679251))) (node (node (lf 5436219405) (lf 102265520676922) (lf 7231970434992514236436) (lf 5436219405)) (node (lf 11216124835161333678120) (lf 7822176177757792567324) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135804250415303) (lf 9298140911126400680014) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 122608163618876) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537361547) (lf 1008898686447255592) (lf 118758262407204) (lf 10537361547)) (node (lf 94905178124557991190806554) (lf 819749701456150568) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876645) (lf 909801897895477256) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 14966030416) (lf 1958079) (lf 1958079))) (node (node (lf 6509830173) (lf 1008908582051905594) (lf 118760543928368) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 954863188104085558) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 1004411578487455764) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 8560027915313891016712) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 1098953083654111240) (lf 1138823)) (node (lf 1351717) (lf 1116998271643877440) (lf 127550328897584) (lf 1351717)) (node (lf 7047094343) (lf 1135012670757371968) (lf 7047094343) (lf 7047094343)) (node (lf 16846250187) (lf 860278799299035172) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885804043) (lf 3473761) (lf 1044912086343614476) (lf 2885804043)) (node (lf 129205167038635) (lf 123156845821976) (lf 1044950569250865232) (lf 129205167038635)) (node (lf 133605361361107) (lf 9298113878533520130106) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250681444) (lf 105014769713194) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944596496403) (lf 123158389325848) (lf 1044916484390387732) (lf 15944596496403)) (node (lf 16443138213) (lf 8043564128240474112028) (lf 16443138213) (lf 16443138213)) (node (lf 67626072694859) (lf 9150593984532266614870) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 107764958068804) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 123158389948512) (lf 846767995585265702) (lf 85837127663781805736280084)) (node (lf 12685107373) (lf 9150404808059149271080) (lf 12685107373) (lf 12685107373)) (node (lf 1990819) (lf 1004393985764278284) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 127557845188703) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 891787498379329544) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 1117010368419266646) (lf 945859281344397372) (lf 88858040197222780681601030)) (node (lf 14698537163) (lf 1008926174841929818) (lf 14698537163) (lf 14698537163)) (node (lf 1876141) (lf 90166329475108) (lf 1876141) (lf 1876141))) (node (node (lf 1946263563) (lf 3277173) (lf 1044912086343876620) (lf 1946263563)) (node (lf 846771849111306380) (lf 1116998268757737496) (lf 1099005860212703324) (lf 846771849111306380)) (node (lf 64327135158293) (lf 8855392024062220468288) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 115461539381296) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 864780749122306076) (lf 747687704271306788) (lf 954848892909928580)) (node (lf 65424633258007) (lf 8855301932278463594524) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605853) (lf 105015306608690) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598973) (lf 108864469696582) (lf 16980598973) (lf 16980598973))) (node (node (lf 270359) (lf 963865988708352046) (lf 1098971775351783466) (lf 270359)) (node (lf 1564735) (lf 8855392010868080934952) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 122604942393356) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 6272523563778688778248) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3260747) (lf 945830694713180168) (lf 1105927)) (node (lf 1384489) (lf 1135030262339436640) (lf 107758314192964) (lf 1384489)) (node (lf 61028197556295) (lf 8855301942174068244526) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 860285396503117862) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 3473789) (lf 801722100888240148) (lf 5301985295)) (node (lf 1071961176664227982) (lf 1080983764853276696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098997070630109332) (lf 8265096221399022469198) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2039929) (lf 122610043469874) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 1135014318951071772) (lf 846766895268331556) (lf 10330320810210796666888)) (node (lf 2039977) (lf 8855401011470265925660) (lf 2039977) (lf 2039977)) (node (lf 1843297) (lf 74771018940424) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 111057050501194) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 1008906383028650038) (lf 945859281344233520) (lf 1564827)) (node (lf 17248559265) (lf 837765199745728558) (lf 17248559265) (lf 17248559265)) (node (lf 15503777959) (lf 1004396185324437524) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 972858892499451912) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3473751) (lf 666609716838957068) (lf 1122313)) (node (lf 128104447402121) (lf 1134992876326060056) (lf 108857825820742) (lf 128104447402121)) (node (lf 6510223439) (lf 9298023804341949300790) (lf 6510223439) (lf 6510223439)) (node (lf 7718199347) (lf 122606687322150) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389090458612383752) (lf 107212852920344) (lf 7748479269057321205780) (lf 10035389090458612383752)) (node (lf 11289920813158002606098) (lf 9297915703657241051164) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191327264458147414166) (lf 9150666037728258162766) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114393) (lf 1044940129527726140) (lf 16712114393) (lf 16712114393))) (node (node (lf 14698111123) (lf 1080971124227833896) (lf 765703199339659302) (lf 14698111123)) (node (lf 138001260109995) (lf 954857690277511208) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 945830694914506760) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 134148203995216) (lf 8658067577) (lf 8658067577))) (node (node (lf 532513) (lf 1135009371618508858) (lf 111056043720752) (lf 532513)) (node (lf 1026937276495052932) (lf 1116992774689718326) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803241) (lf 81370236452884) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211559) (lf 972868788104249352) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 765686709618032648) (lf 155653)) (node (lf 15101075617) (lf 954870336271843392) (lf 14496170032) (lf 15101075617)) (node (lf 118211393151111) (lf 1008908582655885370) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465768) (lf 118760074805268) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 335881) (lf 3440987) (lf 747674507178983436) (lf 335881)) (node (lf 1044928033423917192) (lf 1080956277062172696) (lf 118760544108614) (lf 1044928033423917192)) (node (lf 7584096337) (lf 9150566945342316298294) (lf 7584096337) (lf 7584096337)) (node (lf 16577880275) (lf 860290894329774122) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422773267) (lf 95668450738200) (lf 882786896194338836) (lf 3422773267)) (node (lf 16308986035) (lf 927836091707932700) (lf 16308986035) (lf 16308986035)) (node (lf 136903762043093) (lf 8265123246295321624660) (lf 136903762043093) (lf 136903762043093)) (node (lf 9445854497302812360920) (lf 909834889686761540) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1286173) (lf 107214062059566) (lf 891803990382477350) (lf 1286173)) (node (lf 9224227823600260169882) (lf 1116987276863143976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 74773166784520) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 115461539463250) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335435) (lf 3359031) (lf 972880882732335112) (lf 1335435)) (node (lf 1315106069256880132) (lf 981897979403911246) (lf 1044932977064804402) (lf 1315106069256880132)) (node (lf 7046995977) (lf 1117005968829251662) (lf 7046995977) (lf 7046995977)) (node (lf 2072811) (lf 860285396368900132) (lf 2072811) (lf 2072811))) (node (node (lf 9597722763) (lf 3309923) (lf 972880883000770572) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 1080959575597105176) (lf 127550328897616) (lf 8633859947400709554314)) (node (lf 8929206034056162730178) (lf 9150566947541339553850) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114419) (lf 105015977410608) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046451145187346) (lf 138549404860440) (lf 9002956945263654748180) (lf 10182981046451145187346)) (node (lf 1351829) (lf 8855256896282189807644) (lf 1351829) (lf 1351829)) (node (lf 138003407855819) (lf 9150666044325327929434) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 1044957722250641476) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 136350985904248) (lf 1044926379995037734) (lf 103914386186381)) (node (lf 12953559213) (lf 7822284270745919422504) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 860290892316508172) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 127556167467100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9002902895471056437256) (lf 9463472261)) (node (lf 96218610196615) (lf 1080983768276009050) (lf 1044953873423073340) (lf 96218610196615)) (node (lf 129207314800843) (lf 1117015864433901664) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 122610043355172) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3408249) (lf 1044912086343974924) (lf 10537246853)) (node (lf 25841409253391) (lf 1008919572671741976) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311307530437) (lf 8855401031261475225664) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 12818546736) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 954870333855924252) (lf 846766893926055972) (lf 5838675991)) (node (lf 12282290327) (lf 8043708243428550230044) (lf 12282290327) (lf 12282290327)) (node (lf 12839492374438441861204) (lf 12818571356) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056891) (lf 1044957722384859206) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 1080971124630487086) (lf 93464663031850) (lf 778267)) (node (lf 1581247) (lf 9150548923247225389096) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 105012756447244) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 630578719991365640) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 1098997065461956616) (lf 4765048839)) (node (lf 57727649128487) (lf 1135043456478969976) (lf 8560235113882099269700) (lf 57727649128487)) (node (lf 131405532717255) (lf 8855392014166615818286) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 1004410480183771174) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892968591) (lf 3408255) (lf 81369229557780) (lf 13892968591)) (node (lf 4362477615) (lf 1117024657037197336) (lf 4362477615) (lf 4362477615)) (node (lf 47834326425623) (lf 8265105228598277226574) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693423836756623464) (lf 882810542942093372) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1269787) (lf 837761900606865448) (lf 8560172045895129923620) (lf 1269787)) (node (lf 67624059232299) (lf 8855446047466539712540) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450596896) (lf 846751503112175624) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 115461539381328) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 1135014320695902262) (lf 945863679390810160) (lf 1564815)) (node (lf 614467) (lf 981880387821846574) (lf 614467) (lf 614467)) (node (lf 7584161893) (lf 1004400583371014164) (lf 7584161893) (lf 7584161893)) (node (lf 3359007) (lf 6272631650169745866760) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 882780298319101960) (lf 286739)) (node (lf 319523) (lf 981891934036115520) (lf 118761349333040) (lf 319523)) (node (lf 963883583311200390) (lf 927847087897952320) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255266891) (lf 81370236551188) (lf 8255266891) (lf 8255266891))) (node (node (lf 92368171745412) (lf 3178845) (lf 846753699786522636) (lf 92368171745412)) (node (lf 10994736881380318601250) (lf 100067101294616) (lf 118760812445770) (lf 10994736881380318601250)) (node (lf 102157552558725185994768402) (lf 7822284280641524072506) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 891817740988891178) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 107214866432024) (lf 8560172037099036901396) (lf 12013707411)) (node (lf 1548467) (lf 1008900885000749084) (lf 1548467) (lf 1548467)) (node (lf 123159866687700) (lf 9298167936022699835476) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389615675) (lf 107758515519556) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537319477269) (lf 107215270019136) (lf 1044926379994775590) (lf 33537319477269)) (node (lf 68723570860061) (lf 7084333443002902364200) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 1098953083654496264) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 1098993770618060882) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 7305793433487435923464) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 1117005968225271886) (lf 8560172059089269456956) (lf 11611185285)) (node (lf 1477237857751433224) (lf 1117009267364134996) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 1974501) (lf 882795693293994020) (lf 1974501) (lf 1974501))) (node (node (lf 11476787339) (lf 3375473) (lf 891789697402585100) (lf 11476787339)) (node (lf 11611234469) (lf 1116994970222805016) (lf 1098997070428012626) (lf 11611234469)) (node (lf 8929206034056095482002) (lf 9298276008120105762874) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 122608700391472) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 94568940011548) (lf 1044916484390486036) (lf 10537312403)) (node (lf 16443220133) (lf 8264979100320919928860) (lf 16443220133) (lf 16443220133)) (node (lf 1126021967331803290) (lf 9298240000213807661152) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14020102025499227619420) (lf 1004413780866187334) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6936696433977169445004) (lf 878301994572759086) (lf 846770192460939306) (lf 6936696433977169445004)) (node (lf 139101174472877) (lf 7822347321140702724136) (lf 139101174472877) (lf 139101174472877)) (node (lf 1908965) (lf 1004410478438940684) (lf 1908965) (lf 1908965)) (node (lf 3260675) (lf 134148203995228) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 8560199052099731406856) (lf 10000375941)) (node (lf 127005875364007) (lf 1117012567442522202) (lf 891820484533469252) (lf 127005875364007)) (node (lf 13624713357) (lf 1135043457082949752) (lf 13624713357) (lf 13624713357)) (node (lf 16175194347) (lf 1044925280483532836) (lf 16175194347) (lf 16175194347))) (node (node (lf 122891) (lf 3539321) (lf 738671708118220820) (lf 122891)) (node (lf 91277957943850287122137102) (lf 981901273039798296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 117112149942421) (lf 8855446067257749012544) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 882810542271004722) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 981891931620196380) (lf 90165322580004) (lf 14429642899)) (node (lf 1499305) (lf 9298086840443081441308) (lf 1499305) (lf 1499305)) (node (lf 778331) (lf 666607518017028104) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 111057050402890) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 1135014320159031342) (lf 97861903990832) (lf 1319067)) (node (lf 1581121) (lf 8855446054063609479208) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1044912086343999500) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 6051198663690790535176) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 6051198665889813790732) (lf 13355786375)) (node (lf 57727112224777) (lf 837755296490422296) (lf 1098997069488488516) (lf 57727112224777)) (node (lf 999912930287337614) (lf 8855446057362144362542) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248952553) (lf 91265841102886) (lf 17248952553) (lf 17248952553))) (node (node (lf 3288440841) (lf 11544059971) (lf 1044916484390125588) (lf 3288440841)) (node (lf 62126769446953) (lf 6862945485923151052828) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248573974) (lf 8265123242996786741326) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130793) (lf 909832140706365500) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107127819) (lf 963862690173468712) (lf 118758262308900) (lf 6107127819)) (node (lf 67623924949019) (lf 9298239962830412316700) (lf 67623924949019) (lf 67623924949019)) (node (lf 140752589668512) (lf 891817738707189768) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023647) (lf 14967046224) (lf 2023647) (lf 2023647))) (node (node (lf 2214830105) (lf 963872585778118714) (lf 1098986069003108400) (lf 2214830105)) (node (lf 1663171) (lf 1135002775152721966) (lf 1663171) (lf 1663171)) (node (lf 7584161833) (lf 882786897200971796) (lf 7584161833) (lf 7584161833)) (node (lf 3522847) (lf 738665111048454152) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 118756382998536) (lf 1204357)) (node (lf 1368227) (lf 1080969474624847936) (lf 14496268336) (lf 1368227)) (node (lf 5436399685) (lf 1008911881190768704) (lf 5436399685) (lf 5436399685)) (node (lf 1925323) (lf 1098983322371915796) (lf 1925323) (lf 1925323))) (node (node (lf 1138699) (lf 3375457) (lf 945832893065068556) (lf 1138699)) (node (lf 96218878664843) (lf 116559775957016) (lf 9003056054142271029322) (lf 96218878664843)) (node (lf 120410953392339) (lf 9298023806540972556346) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867109) (lf 118760074985514) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 113262784528408) (lf 945837291111841812) (lf 14161436819)) (node (lf 12685041813) (lf 6862972507520915324956) (lf 12685041813) (lf 12685041813)) (node (lf 136354476007636) (lf 9150566962934502342742) (lf 136354476007636) (lf 136354476007636)) (node (lf 16980599003) (lf 1004418178778546244) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 119858311487578) (lf 7231970444888118886438) (lf 51131384569869)) (node (lf 106115557187757) (lf 9150368779262130241576) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925315) (lf 1004384090159480844) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 14496292956) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 882780299929878536) (lf 2483101701)) (node (lf 30239724199943) (lf 1008922877850550356) (lf 8560181066288524214332) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 1080981569856733270) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974445) (lf 909832139095752740) (lf 1974445) (lf 1974445))) (node (node (lf 13624500363) (lf 3506545) (lf 945832893065330700) (lf 13624500363)) (node (lf 12684992677) (lf 981890277923356696) (lf 127557845188700) (lf 12684992677)) (node (lf 51132995624981) (lf 8855365002464456196160) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 12818448432) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108525670533) (lf 878301993364799516) (lf 6567788577942053109796) (lf 117108525670533)) (node (lf 1499191) (lf 7600923335263932383260) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 122606687084582) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020088513050675216444) (lf 1004418178912763974) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 846763051944411276) (lf 927837191689322542) (lf 118758664699946) (lf 846763051944411276)) (node (lf 16980091037) (lf 9150512894450206359592) (lf 16980091037) (lf 16980091037)) (node (lf 2007269) (lf 909804096918732812) (lf 2007269) (lf 2007269)) (node (lf 3326211) (lf 5460866824533992112136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 1044909887320621064) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 1080987068958376032) (lf 972888583340376132) (lf 8486285992611741450374)) (node (lf 1695823) (lf 7822284274044454305838) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1099000915631702052) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154239499) (lf 3391869) (lf 9002758786880050085908) (lf 3154239499)) (node (lf 855780147877691534) (lf 1135023662652096536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771093) (lf 9298276011418640646208) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 1004413779524010034) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 1116982328255512604) (lf 1044925280483147812) (lf 963870385950048390)) (node (lf 16711606441) (lf 9298113862040845713436) (lf 16711606441) (lf 16711606441)) (node (lf 1827035) (lf 860278797419986952) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 118760813355082) (lf 974943) (lf 974943))) (node (node (lf 1826977) (lf 927841589735833654) (lf 891816085010481200) (lf 1826977)) (node (lf 96718788228421268288176160) (lf 9298239969427482083368) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040911015) (lf 1004392886789505044) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 7305577260705321746440) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 666609716033650700) (lf 13355901063)) (node (lf 128104447402149) (lf 1008892084880637976) (lf 7748542346939895201862) (lf 128104447402149)) (node (lf 6510223439) (lf 7822284278442500816950) (lf 6510223439) (lf 6510223439)) (node (lf 7852679219) (lf 118760074952742) (lf 7852679219) (lf 7852679219))) (node (node (lf 5436219401) (lf 107215269134371) (lf 7305757411287486660628) (lf 5436219401)) (node (lf 1466419) (lf 8264898035527627112476) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 8855446074954330406990) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018101) (lf 1004418178241675324) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550643867) (lf 1080956277062172707) (lf 1044953871812460580) (lf 12550643867)) (node (lf 103916399648939) (lf 837764099965665320) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 105012487913480) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 127556167467088) (lf 1827007) (lf 1827007))) (node (node (lf 270361) (lf 1080966176089964602) (lf 108857825738800) (lf 270361)) (node (lf 15369674949) (lf 963870387358842934) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404841) (lf 909808494965243924) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309861) (lf 747672308155727880) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 8560090965708674318344) (lf 1204359)) (node (lf 1315073083908046852) (lf 1116999922857476160) (lf 134148203970608) (lf 1315073083908046852)) (node (lf 5436399625) (lf 954876382243618894) (lf 5436399625) (lf 5436399625)) (node (lf 16846250155) (lf 1004393987374891044) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033287691) (lf 3490145) (lf 1098955282677366796) (lf 5033287691)) (node (lf 102816082649227) (lf 131952938975256) (lf 1098993765584617552) (lf 102816082649227)) (node (lf 133604958691475) (lf 8043744288718243676218) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724918087124272316500) (lf 1044940128319766570) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944596496389) (lf 131952334995480) (lf 1098959680724140052) (lf 15944596496389)) (node (lf 16443138197) (lf 8855220867485170778140) (lf 16443138197) (lf 16443138197)) (node (lf 67626072629275) (lf 9298167937122211463254) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846250203) (lf 107758515617860) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 131952938975267) (lf 882796791798988838) (lf 85837127663781805736280076)) (node (lf 12685107357) (lf 7084387486198430908456) (lf 12685107357) (lf 12685107357)) (node (lf 8929278100447367282850) (lf 765688908842614796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 127558315868264) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 7748524298456525225992) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 1135024764781297750) (lf 118759872921660) (lf 88859811120685952419553314)) (node (lf 15772278987) (lf 1080983768879988826) (lf 15772278987) (lf 15772278987)) (node (lf 2072749) (lf 122606553006116) (lf 2072749) (lf 2072749))) (node (node (lf 1946263557) (lf 3309941) (lf 1098955282677628940) (lf 1946263557)) (node (lf 1433647) (lf 1135012667535654936) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 9150539929242110165056) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147507) (lf 122609640030256) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 878307490923020316) (lf 8560036937906308562980) (lf 1237015)) (node (lf 65424633159703) (lf 9150449837458353291292) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057749) (lf 107764958093380) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050869) (lf 108858027245638) (lf 17249050869) (lf 17249050869))) (node (node (lf 270351) (lf 981880387217866798) (lf 6936777505910978658346) (lf 270351)) (node (lf 532543) (lf 9150539916047970631720) (lf 532543) (lf 532543)) (node (lf 15369543845) (lf 945832893937762316) (lf 15369543845) (lf 15369543845)) (node (lf 3375377) (lf 630578717843881992) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 8560235080896750436360) (lf 2617319431)) (node (lf 26940786663461) (lf 1135030264486920288) (lf 1044942872669454404) (lf 26940786663461)) (node (lf 43435743043599) (lf 9150449847353957941294) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 1004400584578973734) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3506557) (lf 846758097833033748) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 1117012562409111576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 8855392031758801862734) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926621122665) (lf 105015306584114) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1261025489527685140) (lf 94569275613224) (lf 972880884611383332) (lf 1261025489527685140)) (node (lf 16711688361) (lf 8265123215508996046876) (lf 16711688361) (lf 16711688361)) (node (lf 12987084341976450695248) (lf 105012487651336) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 1044946171204460618) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 1008913531129298998) (lf 103360267518000) (lf 1826971)) (node (lf 1153027620231151776) (lf 864786797510000686) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 105013292957716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 666607517815701512) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1677795335) (lf 3490135) (lf 8559955859918876213260) (lf 1677795335)) (node (lf 11342749833) (lf 94569274605592) (lf 1044943972181082182) (lf 11342749833)) (node (lf 7583965263) (lf 8265069186607118663734) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 1044957720237375526) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 92369915805720) (lf 972880883537641492) (lf 1204243)) (node (lf 11289920815357025861650) (lf 783720903631814684) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002144061571222) (lf 9298239990318203011150) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185305) (lf 1044957721713770556) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627467) (lf 1116985074618228776) (lf 6936741474914936373286) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 963864889532268584) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876611) (lf 1004418174752014344) (lf 876611) (lf 876611)) (node (lf 8658067569) (lf 134155384815696) (lf 8658067569) (lf 8658067569))) (node (node (lf 794657) (lf 1135014320964337722) (lf 118760812396592) (lf 794657)) (node (lf 1630279) (lf 1135007173199233078) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 122605479264276) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227943) (lf 747672311108517896) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 8560054936911655288840) (lf 286725)) (node (lf 123158188531868) (lf 963875884313002048) (lf 6174670896) (lf 123158188531868)) (node (lf 127007486173319) (lf 1080966176693944378) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621449384) (lf 118757188689940) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 2751668233) (lf 3473755) (lf 765688905688498188) (lf 2751668233)) (node (lf 1400875) (lf 1116985074618007576) (lf 1044953874094161990) (lf 1400875)) (node (lf 1728595) (lf 8855446061760190873654) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 882810541734133802) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 107214061027352) (lf 7748515297854340235284) (lf 5570453523)) (node (lf 16308920467) (lf 954857689472204828) (lf 16308920467) (lf 16308920467)) (node (lf 136904298930391) (lf 8855419056655101018196) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056315) (lf 909834883244310596) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025429) (lf 100067102187574) (lf 91264834207782) (lf 33537051025429)) (node (lf 1548349) (lf 1135001675372658728) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 122604674056200) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 115455097012306) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597579) (lf 3424567) (lf 846751502910849032) (lf 1597579)) (node (lf 11611218085) (lf 1008919577168183374) (lf 7305793462074738245692) (lf 11611218085)) (node (lf 7047094281) (lf 981901278542774356) (lf 7047094281) (lf 7047094281)) (node (lf 16980467885) (lf 1004400584444756004) (lf 16980467885) (lf 16980467885))) (node (node (lf 10403029131) (lf 3342691) (lf 8560136003903971360780) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 1116988373152940056) (lf 134148203970640) (lf 8633913990596238000266)) (node (lf 8043744303020015894674) (lf 9298140900131284402234) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664576213) (lf 103360468844592) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981044251920580612) (lf 138551552344088) (lf 118757188665364) (lf 10182981044251920580612)) (node (lf 2007205) (lf 9297978754052024352796) (lf 2007205) (lf 2007205)) (node (lf 1126021967331868874) (lf 9298239996915272777818) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732084829) (lf 1098986074036666436) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 88521223348365) (lf 136352529481848) (lf 1044926379995136038) (lf 88521223348365)) (node (lf 12953559197) (lf 8855301938875533361192) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 846753702135431180) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 127550328922204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 909801896888844296) (lf 10000343173)) (node (lf 127005338443943) (lf 1080983770423492698) (lf 1044938474623041596) (lf 127005338443943)) (node (lf 129206509461643) (lf 1135030262943416416) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960495) (lf 105014367060004) (lf 7449960495) (lf 7449960495))) (node (node (lf 11611119757) (lf 3424633) (lf 1098955282677727244) (lf 11611119757)) (node (lf 61026049810471) (lf 1080977167783411736) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704738771155) (lf 8265123235300205346880) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130803) (lf 14966030384) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175943) (lf 963859940924637212) (lf 882795691481890852) (lf 3691175943)) (node (lf 16577388711) (lf 8265069172313467502620) (lf 16577388711) (lf 16577388711)) (node (lf 12839366271999406669852) (lf 127558314950719) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056887) (lf 1098987168514957382) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 1116988376039227438) (lf 846774590507466800) (lf 188431)) (node (lf 1564859) (lf 9298122875837170237480) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 76972190040076) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 972854494452875272) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 1044909887320719368) (lf 9597689991)) (node (lf 57727112241161) (lf 1135043458626453624) (lf 9002956971651933814852) (lf 57727112241161)) (node (lf 113813078204559) (lf 8855401021365870575662) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323012656) (lf 1004411579695415334) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 927837190347636870) (lf 3441023) (lf 945837291111579668) (lf 927837190347636870)) (node (lf 62126769446959) (lf 1135039055815114776) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426780905495) (lf 8855401038958056620110) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693423836756607080) (lf 882808887433527356) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1946378259) (lf 878304193193394216) (lf 891802891542118436) (lf 1946378259)) (node (lf 67624059232283) (lf 9150593952646429409308) (lf 67624059232283) (lf 67624059232283)) (node (lf 141302345441441) (lf 882810539452432392) (lf 141302345441441) (lf 141302345441441)) (node (lf 2056415) (lf 115455096930384) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 864793393975787578) (lf 118760409694256) (lf 1826959)) (node (lf 680003) (lf 1008901985586118702) (lf 680003) (lf 680003)) (node (lf 8121032805) (lf 846758098034458644) (lf 8121032805) (lf 8121032805)) (node (lf 3408159) (lf 738665108900970504) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 891787497708060680) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1008911880586788928) (lf 115454895603760) (lf 352291)) (node (lf 1035941177349128326) (lf 954868685662224448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7181262891) (lf 122605479362580) (lf 7181262891) (lf 7181262891))) (node (node (lf 92368171745412) (lf 3244381) (lf 882782497342357516) (lf 92368171745412)) (node (lf 10994736874783047434250) (lf 102266124582936) (lf 111056849076298) (lf 10994736874783047434250)) (node (lf 102158438002440724053245970) (lf 8265006138411358617658) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 1004411579963850794) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 105564055535640) (lf 9002893894868871446548) (lf 14161191059)) (node (lf 1466533) (lf 1080958479038808092) (lf 1466533) (lf 1466533)) (node (lf 1117015867454570708) (lf 9298239993616737894484) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8255135803) (lf 122608700489796) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 113261241720910) (lf 1098969576328527910) (lf 33537050976269)) (node (lf 68723839311901) (lf 7822203205952626606120) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 1099000913752653832) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 1098993765584724050) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3440955) (lf 882780299124572168) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1135020366734786638) (lf 9002893916859104002108) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1135023665873649748) (lf 1663051) (lf 1663051)) (node (lf 16175112365) (lf 1004410480049553444) (lf 16175112365) (lf 16175112365))) (node (node (lf 13624270987) (lf 3441009) (lf 891789698207891468) (lf 13624270987)) (node (lf 103915460059277) (lf 1135009369000722456) (lf 1044950569250947154) (lf 103915460059277)) (node (lf 1744981) (lf 7822347334334842257472) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 108864469516336) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525670547) (lf 783715955829489692) (lf 1098959680724238356) (lf 117108525670547)) (node (lf 16443220117) (lf 8855274910680699322396) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956382669815962) (lf 9298276029010826690656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619388) (lf 108864469598278) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 720662262378037388) (lf 837765199141748782) (lf 909820588183650346) (lf 720662262378037388)) (node (lf 139101174472861) (lf 8043708250025619996712) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443580645) (lf 891817738975625228) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 1099005865245966440) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 945830694042075144) (lf 11074117765)) (node (lf 127005875298439) (lf 1135026963804553306) (lf 8560181070686570725444) (lf 127005875298439)) (node (lf 1663117) (lf 7084369475098456277038) (lf 1663117) (lf 1663117)) (node (lf 16175194343) (lf 1044957720103157796) (lf 16175194343) (lf 16175194343))) (node (node (lf 122887) (lf 3187075) (lf 738671708923527188) (lf 122887)) (node (lf 96218744414351) (lf 1008922871206674456) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319253) (lf 9298167925027583557696) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 882803389875388466) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 1008895937198424092) (lf 945846087204601892) (lf 12282159239)) (node (lf 2039991) (lf 8043735265026314502172) (lf 2039991) (lf 2039991)) (node (lf 778327) (lf 1004384089891045384) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 122609103142986) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 837769597188259894) (lf 945853783786012720) (lf 1319063)) (node (lf 11806208975238779502624) (lf 9150593959243499175976) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15638257863) (lf 1044957718492545036) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 666607514862911496) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 666609713886167052) (lf 11208351879)) (node (lf 57727649128457) (lf 864776894657298456) (lf 1044942872669552708) (lf 57727649128457)) (node (lf 1071978770998050958) (lf 9150666020136072118318) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541480) (lf 122606687223846) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5435924489) (lf 107214061027363) (lf 1098959680723877908) (lf 5435924489)) (node (lf 7583703081) (lf 7084306414808068325404) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748167) (lf 8855419053356566134862) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130777) (lf 105015977574460) (lf 16712130777) (lf 16712130777))) (node (node (lf 6107389979) (lf 981877088682983464) (lf 90166128148516) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 9298275991627431346204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564909216) (lf 1004411577682149384) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023615) (lf 12818546768) (lf 2023615) (lf 2023615))) (node (node (lf 270365) (lf 963877535123947578) (lf 108857020432432) (lf 270365)) (node (lf 1728707) (lf 837769597792239670) (lf 1728707) (lf 1728707)) (node (lf 8121032745) (lf 1004410478975811604) (lf 8121032745) (lf 8121032745)) (node (lf 3178789) (lf 972867688592605192) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 74772965097480) (lf 1335429)) (node (lf 1400995) (lf 1080969471201927232) (lf 127557845188656) (lf 1400995)) (node (lf 7047012421) (lf 1080969475228827712) (lf 7047012421) (lf 7047012421)) (node (lf 1925291) (lf 1098959680724262932) (lf 1925291) (lf 1925291))) (node (node (lf 2885787659) (lf 3408225) (lf 118756651433996) (lf 2885787659)) (node (lf 129204361732267) (lf 117659287601176) (lf 118761349333072) (lf 129204361732267)) (node (lf 133605092925651) (lf 8265069188806141919290) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 118758665084970) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 119859854393368) (lf 118757188567060) (lf 7748434236364146507923)) (node (lf 16443220147) (lf 7084333436405832597532) (lf 16443220147) (lf 16443220147)) (node (lf 1794139) (lf 9298140915524447191126) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 118760409915460) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 119859855065178) (lf 7305757421183091310630) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 9297942731852075089960) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 860277698176778252) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 14967046236) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8560172030501967134728) (lf 4630585349)) (node (lf 56628540203047) (lf 1008923975214694486) (lf 9002902924058358759484) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 1117010366875762774) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2072805) (lf 1004413778584485924) (lf 2072805) (lf 2072805))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 118756651696140) (lf 7453250302387237781643)) (node (lf 11611185293) (lf 1008911876090232856) (lf 134154915053660) (lf 11611185293)) (node (lf 64327135158341) (lf 9150512907644345892928) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443547861) (lf 6375997488) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295474325) (lf 837759151358033948) (lf 747687703466000420) (lf 14295474325)) (node (lf 30239992635415) (lf 7822284264148849655836) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 105014769737770) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020102025498824769596) (lf 118760544133190) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 846764701413179532) (lf 927848737299611694) (lf 93464662769706) (lf 846764701413179532)) (node (lf 139100905906333) (lf 8043735271623384268840) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876165) (lf 105012756348940) (lf 1876165) (lf 1876165)) (node (lf 3244301) (lf 6051162634893771505672) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 1098953083654373384) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 1117015863829921888) (lf 945863679390908484) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 7896071250339426730030) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 860280998456541222) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723147) (lf 3416479) (lf 765693303735009300) (lf 5301723147)) (node (lf 1071961176664260774) (lf 981902372551442456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 7896161339924160348238) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 118760075051058) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 1116999920441557020) (lf 1098968476816900132) (lf 13745439023113)) (node (lf 1581225) (lf 8043744272225569259548) (lf 1581225) (lf 1581225)) (node (lf 1827031) (lf 1004393985495842824) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 118760812568650) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 981884785264377910) (lf 909830483788398640) (lf 1269911)) (node (lf 11806492703664705503264) (lf 9298275998224501112872) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16577781959) (lf 860278798225293332) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 666607517010395144) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 7748299120674179547148) (lf 13356032135)) (node (lf 11342766217) (lf 1080949679992307736) (lf 945864778902536262) (lf 11342766217)) (node (lf 7583965263) (lf 8855301946572114755638) (lf 7583965263) (lf 7583965263)) (node (lf 7986896979) (lf 122610043371558) (lf 7986896979) (lf 7986896979))) (node (node (lf 10035389081661311385608) (lf 105564055560256) (lf 7453331363877431509012) (lf 10035389081661311385608)) (node (lf 32439284424723) (lf 8855193845887406506012) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116164807) (lf 9150593980134220103758) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238745) (lf 118760075132988) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698127515) (lf 1080956280485314600) (lf 1044925280483508260) (lf 14698127515)) (node (lf 103916399583387) (lf 864785697729937448) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 74773166686216) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 127550328922192) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346521) (lf 1116994973108994106) (lf 1044943972181000240) (lf 4362346521)) (node (lf 14295801989) (lf 1008906383632629814) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803301) (lf 1004413777510744084) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326245) (lf 6936723444023752441864) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 7231970428395444469768) (lf 1335431)) (node (lf 1315106069458231330) (lf 1135012670153392192) (lf 1099005860212703280) (lf 1315106069458231330)) (node (lf 7047012361) (lf 981897980007891022) (lf 7047012361) (lf 7047012361)) (node (lf 15772246187) (lf 860280998322323492) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885902347) (lf 3514795) (lf 8560090967907697573900) (lf 2885902347)) (node (lf 129205167055019) (lf 136350985551896) (lf 14496268368) (lf 129205167055019)) (node (lf 133605361377491) (lf 8265105217603160948794) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936101522781798484) (lf 1044928579018416170) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 131954482479128) (lf 972892978165727252) (lf 46731190542357)) (node (lf 1548453) (lf 9297942725255005323292) (lf 1548453) (lf 1548453)) (node (lf 104576584825608357357961242) (lf 8855446081551400173658) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 122608700588100) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 131952939393136) (lf 972885282792177702) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 8855274917277769089064) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 105012756086796) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 134154915668084) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 972886380290555912) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1135024766928781398) (lf 103360267681852) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 1117012565899018330) (lf 13893197963) (lf 13893197963)) (node (lf 1135039063198040236) (lf 945860936114782244) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1206980094170578948) (lf 3342709) (lf 945832893736435724) (lf 1206980094170578948)) (node (lf 26941189349415) (lf 954876376337989656) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995510293) (lf 9298113881832055013440) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147495) (lf 14497079344) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910035) (lf 927831143905607708) (lf 765702099828031524) (lf 1677910035)) (node (lf 11437512784544503578646) (lf 9298023790048298139676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555767837) (lf 122608834625599) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050813) (lf 122608834805830) (lf 17249050813) (lf 17249050813))) (node (node (lf 778273) (lf 1008901984982138926) (lf 882798990822244394) (lf 778273)) (node (lf 516155) (lf 9298113868637915480104) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 118760074739724) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 6936606350433440595976) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 9002956938666584981512) (lf 4764803079)) (node (lf 22542605918217) (lf 1117024659922944112) (lf 1098986069003206724) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 9298023799943902789678) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 860290894061338662) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3539325) (lf 882786895388868628) (lf 13892706443)) (node (lf 35737416622121) (lf 1135026961187029016) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098997070629994644) (lf 9150539936938691559502) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13872528070710259515496) (lf 1044932977064927282) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1261021641035644936) (lf 783718705078321192) (lf 7305793448880598712356) (lf 1261021641035644936)) (node (lf 136352328237224) (lf 8855419025868775440412) (lf 136352328237224) (lf 136352328237224)) (node (lf 12986944728738600452128) (lf 860285394489851912) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105567) (lf 1044957722653294666) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 1080963977066709046) (lf 1044938474622779440) (lf 1237135)) (node (lf 1597507) (lf 927837192293302318) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 81370236190740) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 8559955857719852957704) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666164743) (lf 3539287) (lf 9002677717688710758412) (lf 22541666164743)) (node (lf 15637749925) (lf 783718697226534936) (lf 1098987168514834502) (lf 15637749925)) (node (lf 7584096337) (lf 8855364996966898057270) (lf 7584096337) (lf 7584096337)) (node (lf 16846332147) (lf 1098983323579875366) (lf 16846332147) (lf 16846332147))) (node (node (lf 1543675923) (lf 107213658325016) (lf 846758099980615700) (lf 1543675923)) (node (lf 12550856883) (lf 819749700650844188) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061472918) (lf 9298276019115222040654) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018089) (lf 891820491177246788) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698111115) (lf 1116999921246863400) (lf 765703202292449318) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 981879288041783336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 118760074706952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 118761350226002) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092321) (lf 927847087293972544) (lf 1044946171204288560) (lf 6510092321)) (node (lf 5839118407) (lf 864793394579767354) (lf 5839118407) (lf 5839118407)) (node (lf 9150666052579048063144) (lf 945860935041040404) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260711) (lf 8560036922513145774088) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p35079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d563079354a66b1a3499a530787c24c1a9e9c20325d14c761df931ca64b155499252f187964bc29e8c5b125b1042e1e3810a85af0f2c16b42dd87960b72239c55908e50a8610b82a0854b085c15242a3842e0a8a293c5550a4d11261f6844888db1564236446b8ab211aa238c55908e10d261e48348894b0fbc2524385878e0e121bfc3c706fd0df61e3837c84af085412b4253842a094a12cc21504b10a9e10b82a6895b0fbc25644a787de129a128c21504a110461f584108a03155c28044ff8aae13fa27ec55709f94b261e392c88617086418542a9842e0aa2209c3eb0825103e1f5840e88170fac205440d87d61032255c3ef095513e62ab84f889f7155c27d452f8aaa14ba295c5550a5514a62aa85288a5b1554296456b8aa615aa2b4c5530ad115b62a9856ca77b0fac9de538d8b724e329bdc3ef26f54d8e10b9362875f08041d752ff8aae4bfa972c21525c94f3e329866ea79b05749e5c8990fa723243e942d984a2095c2ea82d8a7930b5407080888fcf1f9c0e553c7905221f644f887c904f232441353c585260df29e1c20107b94f063e588bca77f1884315859ca77b01dc2ed8412a777086438b871106154ee607080dd00594ede2a5878d0ac14ed687591dd031e426288fd11f097612dc884511fa23e130c93053b38e2a1d0a254c3ef09514ec62c0822ea75f084c2e893330022095a9d6c1f107124eae0b4819aa75312ec93153a7898612ec93253a58b5a180a3f1c8450fc54e8e38b837e8acb152c2b243fb80960fea9d0c5d10c054e7e327864d0b394e7644c88c79192231a9cdc54b03e614fc2b05397a72e3ed69cd8193032a3ed29cdcfdd031e3f229ccc5d10bfd4e5e7e88fbf0322409a9a8c5bd26a14ac6897927109724ac2254c68d09514e569c78b10818305cc06081aca72747b487784b9242512a608a84a8a7230fb430f859ca71f30641c48c08a71b013c15b822e87030f1c1c0538b80924e260358088901b20dc4065387821e12aa9c2c019004202229c1c01d01114e062ab85530a1d4dfe185802d053a05f41c1537d80d6095a9bdc5550aae12929bcc5d90baa1dda9bbc29306fd0bee10882fa98bb0ba462e537587de043c25453738e2e0e029b8c3ef09514dbe023808ea6db0fac2e7840ea6d708542e88252a6d303441664383878e0e0a9b3c3c70e2e0e0a9b2c17503654d8e30f80b5054d0b6e1e582daa6c30b5c9afc65b0cae16729aec20f012e0a429add35b24d6107c925535b884a106494353598efa1cc296ec3e50c1e4b749aa5357878e19fc341837ea6ab083c0518290909b224c42647cb91261f2a9a9c3e103224c1c98c884f0f9b20dc3e6535180ae08ba9a7d05b20d212dc81a534da69a130425a905ea69b416c25d9068a697162c2c68722a59b176c96653498f4215b29a3c4850f12191444d88b31162199a9a2c7a1040a0f72165c64507860ba406882ca875f0ebc3ca83dca6871e041e953418a961e242428562a67f200c3f7533d90321f1a99dc7130f1e1dda99cc3eb0ab2155c209456f8f4215ba37fc6ed0dfe1dda99bc0a3051d206646788188adf154c102856ea66b0454256433f87820cfa999c5b3045d4c7e1de931ea6630d0c966532f9072203e471880ea65b225c3eec8d70fb922b645688608e271c4c388859ca65745348c3825f202508be109822e84ab085412a52cd842a4b32994c5af0df217fa993c16b0a410b8e32282e30cd111be2ac80e508dd4c9638c849b0a554c8e420889d913e2272990c3c1263f07fc1eb531d8e1e05bc1b7531b878e1c7c3268776836f15541e387210eed06d60da81cd036d4c6626181010251088e2d28222a62f02c42c8858f0b160aa40bc802ca62b1c5c3bb531390ea238c3e7531184da0882987c26b04410896105803b04494c361058224a61706a406447af8f5e22ec34f485790ae233c42353098036004c04553078b4e010426183f2a60b19b43358776a60712ec0818128a60316a411252ff8dae054c27e52fd83e6072c2b087e511c6225297dc1290f931fcc378c8ab0f911ba637486f10eed4be60a286c125ef058497ac6e525e71f5c44f88caa5e3194c16d52ef8782050c36183410dca4bb641288e311854bae38a852a812702a406440918126004404852e98aa615ba973c6eb0dfa1dda972c5d104f20d14039825682171c7c1bf4109821604240f4446f8cba11ba971c3cb05b14b862ac865d08e54b7e2ac846e915b238c45648d1919e215a003c0070002171c11f48a9800e00144684803919e200a437c7af10dd1ea63d488a891a30d8c33a82fc903f1ebc40f481b90b2230443647fb8ff6234440d52dd886a1ecc405485d91a21fea16ac3cb05a91ece3d9885ca5b71fec4688804a5b3134c96b47f9919e1fe296bc3e907f54b5640e88079182201a969c89b0f8322cc3e0414f829a0544016414b829e052c01643dd878a0f72968c0d105ca03ea967c5ad0cdd4b3603b8256a597155421d846ea5930e5c10083dc91a720b447188d287ab0ef41ea52c7839e075c0d952c5842a00842c78258a58707440ec81b2a583105c212903e8443082c11052bf842a16341848258a0db1d843ac8175070127164e28a1905d226ca4e2c2f105ca27127e6c06f00e607a27dbcfb71f9a00c401a906c9f9b3edc7e6803b1f693ede0198039007e3eda95ec1ff07a5) (ReplayFast.packedGroup 6 0x4f7aa73c15309fd53961778b84a7bf4f549ef873098c7034c0688c62a9c712b426e54298efe50a2a70d3b905b5537e1f783ed0a51537607282daa9b71b1419f54d988de4d8c9f454d7888605fc296545b8876535a431d45b10c5535e3ac875d29ab14b4a69c1d925bd5346a16819ca85f05a4386942f0339533e3e987e4a99b50b439854cb809a0322a64c29525c5531e0ec852ca98b176c03b8410a8ef0e54a3b53e981ca4fa2a4ec3c72939530e02393c5005953069ef93d4a97f1f4c41e83d6a82b1c54a0a54a183e6047ca50939aa97b135c96b54bb82ee06caa01c1ff280552e682a8fed04c23fe2a5bc11f033152d64418896a9670f540ce94b18fc221029b4c64301a64da2a57c793284551dea3e829307ba07340e89476a95b1d94a1a54ab90ea52a644a8564a94f1a1c36c413f828204fc17d881f0f590dc60b4837082e705c40b9802c86e30e341b854a5828605829b0c5ed010a4d82a26d44d01f5528e2b294a1a796058aa4fc6cf0eed527638d838129371a1c3bb54998402525e3cf83dca92b1d7416d5493908222742b2547982ea51e2a48c7b30fd5523e01e80bea91b01b4045548b8e3e0e0aa44c7a50fde4c32a43c0d10c8a4da2a42c293286a07649b35483871e1e041ea548183de51fc1c6943ca8ff15043bf8562a8fb0a4c3ac875d07060764a1a547b913622c43e08895101e0bbc068864505c623ac13380faa68f0ba49a35479852651dea1a94758eca0e0aa39c16906e31c341b854718f3a15b2a37c617054551b62dd92d6a8d71e74a1154698f025192a33c79f0cdd51961ea94638e66518645d883aa8bf215444d545d914a516e43c84eca8b3020c07d5457a7f2199aa2ac1fd0106514e2b293cb02c14f863c493e1268150ce3c59432a8a301ec1188284a89f0b5416d8657054d51363e987bea8974b4c2b2544987a64fdc0b0544781b61182a22c7210a5d510e08f815ca8831b14a1fc14909d950f638685410efe4f82a1dc48505e2500aa1cc0d308c2107c334543787aa502407c543585264b8aa19d40d116e199aa18c7d302b950be399942d8fc6237aa15c44f25bd50a69f08562a84f174412a5425828a0582a11c2030ad950860bb852ca83f190c22f541d810a03eaa0dc4bb24ad50660b5853b282f1c2c2905415887614b2a09c43b28230604390852ca81f047c0cd540d83e2502e3c583d4a8131f0c42054078f1a0f52a02c19121d94cb6996819ca8071e341ea93230ac550062d78602a7ff22c433448458f1a21129fec64307fe118245bc843116d4fee17583cea7f34fb42b253f78fae21029fac3ff08554fce0b5870b27e3122428f53ef8ac64fb644e88b4a7d7194c97153e98cba4b8a9f3c64b05994f962d885cf0c054d8607d93610cd14f8e385851ea7c31ccc9efc8bb112d4f761339154a7b720343f653d9914622529ebc7b511294f16033806903d14dfe2d685fea6ef072c453536981f2199c9b0c7c5116d4d4e00d8088a69316b49cc48d58e1623529a1c0d301f54cde8a385a722ad4c9e3bf93218a824f5298cc4b721bd4c3e0a292fca617194c16b530184324dfa97ec54b25f90b6610a82d8a5bb0f2c9b045618f0a1582968c3c727894af605192dc91d70f0c9b448e987964dda473c553269123961de934291c701049a948d78c1e4cda46ac54d264d233e01f9300919316a498642238416088a460c78d264122ce022930a913f010498c48938b4a4c3a17cc21105f10876105821c87af0ef41eb428d841e0a32148c20f05210a3e107828e88730f9421c488983f64b422b1c54b0ac50d061e0834084830834120423d841a08f211fc20d047d08ee106823a859b0f0c166443587ca10d210fc20b043d0a2e107828a85fb084417e4845877a4af21e9c3bd07a50f461de83d0879f0ef41e743f387c20fca247c3e7091d122e1f3848a89270f9c249448d87ce1232290c54d0a41117e2a8845e8fd321143f44843908a210a419c845106520ae422882a8fb321143ec47c5908a1f120e5c89f03951f8644f87e090cf227c4334837913e22223e1c89f0f851f5e44f87d6801f20dc00747f7906e1fda3ddc8370f75208e41b88228f63224c3d847b991261ee2438c89310e122c645988b090cb22cc432485591662152408c8b3102121e6464887890a7232442948bb91ae2352441c8d71105228e47188a28f6b238c3da488191c6220243ac8e310e921864718860905b238c416482591c62092455c8ab117522464558890906b22ac41a488f9182223a42cc8c110b1205e46088168f6f23043db457f919e15fa3d2c8cf0f4921ae467886a8eaf23ac3ab48e191ca1d5a453c8e90ead22964738756914723843ab457f914615fa3f6c8a70afd1fae452857e83971fac0e547e98fda072a3f2c7e903951ed63f281ca801f1ed400747b18f62003a3d6c7ad001d1eae3d5800e8f4f1e9c00747a58f4a003a1b9c3bf06e50dbe1df836e86e30efc1b845238a9a148a28fc54d0a3d13ae2a784ea89d3153c27444ed8a9e13b2231c55108c511862a8846088670f94219443787ca10da248c3e709214f562a585608abb152c2ae455f8a96157a9dbc1ff276d4ebe13a93aea7470f1c9d143fb87d20fea975c55525d54e2e139938aa6fb08549be5391842e4e429b9c3c726e54e1e1f79386a663176c998534183fa4d0298fc78d263d)) (q (ReplayFast.packedGroup 6 0x3dd26b1c4511d5135666ac8d6304e235526b1d5c31c96355470d8e31083638e26afcd5d01e635d26acd5b32b86355470d95631ab2392c718841f1aa135666aa8d991abe0adc1e383cb1aaa0f24129858b04a2006c15495631ab2572c7414d5fab7e35546cc8e632ac6386c15a95cd1ada359c6af8d63089635c2ae6d5cb1cd6367aae5c0ed01ea36daadfcd55056e36626b8c3631aea35c422b92bcab67570c6aa8e1b2b7e56cc72584171c6156feadf8d5495470ba41788aa2ab931a049b855c78b5e134496b55c5878e0f2c9d855c39aaa0f241e5827926d556fe70d95bf1aaa386cae0c41908463cbaadfcd6d082a35d2adec6f70bf956ee08183c70792563418586831f1956e608081031c4a563471f55b7812e026474395911e094ec615d8617055136661e483cb04a200441e483cb2762094a150c3c707920f2c1518d99054156d61569584ab6709ccab155b1ab6216942d18e2aab633c842d58e4aab5f209c3f255ad87960f14ad5cb7105ca2ddaad4c1070f49569e979815cab4b0bc41748c54ab43212c33a88ab0d39398e1e383c907960944129801d1cc5565e05482a8ab230f1c1e5958f8c3e02d41545589806a088aac3c60f0869560e22b8f6f0a323d9273ccf6f032237e2735c0ed01de3ad2731c58d061539662a880db03951f2608087c890e321c43fa4e1b87920f2c6ebc5db00ee09626ccc58b003609626aace6b1aaa398c2288d9901e639626aace791aaa375c70d84bd2b0d386eac18e1b2acf010c2d58e7f87e6213c3fb930c9caf52c40cd4d55aace355473f84c11cf13556ab384af2b1e560c70d803f0ed21d840e981db1cae39e425f8e630b760fec6aa87f50f96048c0c8853f0a723664226852d0ada2b6273ac4ef1ce301b42084e5f8146183c21b4e579cae39d272dc099017d395e1918e5f0626396cab3811f095e560c70d83c9078a1bec1af825b2aae1fcc41a8e79097e12d47318e710b761a0435c872507220d8c72b863d2b09559e73c95831c36082cab38e7f119e559c73f95892b06386c2d4958f007e1fd43f987cb115604a4acb869eaacf563cac18e1b007e56846aa87f50f9656440944d559aaa560c70d95672aad5686ac18e1b007e568473185ab2b4a1fd498655a5ab06386c2d5803f2b4721341f955a18b760fec2688e74ab23064cac855978e4a565aacfc1850e4a0ee2acec8290fae0572acdc7f50f7202faaccc6db06bd565e0c283c7078a06440c98d991cbe0ae41dc559588a206baac9c6810d7156461918e5eab1319d4ac48e5aab1f040c0808e711cb656361e383c92b170454346830aab130f1c1e486710ce60c2c08a8e70a7a301549e85587865239fa001c003000a0a4496a82fcaafb0f1c1e5957c8b7b015c2de92d6ab0739641878e5b063e397cac183c707960f14ac28e5706c62f6c1728bfeab0b0f1c1e5946eab07089c9c68e59064a375c6cc83c703a6076c1e2831f061e397c0d68e5b031e560c5948363055a395aac1ce5f044e0f1c1e582ad1cae0d8c57682df1629560604b80bea97b0154a5e5571aae20882abfc5b125ad55f605482a08f93049c3e48222aaf700fc09387c904414dd62779374aaf313bc2e78410aaef19ec083848eaaeb16ec26883faa97b16eca5e5573a61a55c634e956f91561fcaab6c05525ad55ae2dd83faaad319d434e556784d239629e3d3c709d955963409386aac70f241e5806b04a155861df870d1145557e4128838a86f1e2c0fd82f1286d556e2c6840f2ab5557610b821505ad556e2518500a9371a2ca4d55598e1a1ccaa64c02d27725322aabc03f04390a5e97182db052e091c2ce55558eb613faaa9c79d25d155460e892deaa9f075c29754f183fa034ca7885648e93034c43d887510ca225423087492a7d55360c087210a554f7e3bf93deaa9707e40418481294555263c9856ca81350241eb436f82d21c341b748e7840a239aaa3c6d5069155163bf85330ac5550e3c6953eaa830eac1ee553f83fa12042b2553d8d8a05241a052c985b6513c3ae92c8aa77051436084ea905f209c417553985ea54de3488332aa6b2ba4a178aacaa6715045df542f871a50baa98c8991136231c45886e50ea61992a97c5652a5220ae41588a0aa5b131c280552b8a7614e4686532d83e605ac29a932d27a954a60a186c3068141e60c9819520f1549ea938c410a6a2c4aa93c5330a822c2aa92c1530a01548e2998a7aa8531c2ca14552183f20582a8fc6c10dc154760a1814517e954560a19514aa3717b421555198096023aa8bc49509f14d4e0099352aa2b1e14a29c1f928a5544e13c8602aa2305d41ce81acaa1f05d41c14cfb88f2120c67d550d8eb21c6c38f92cf0b39529604194a4aa17197407284709a5718c4a578483090234aaa6dc14929b5542605495078c2e0a92a03c1ff280d181e0fd82cb0f16203c41c83d68c0b18142c08606aa0b034c0f7847b28fe03e696980f8a6d31e240fe93688497038412582daaa0707f4a25d44b01f5540602280c8a7af125427e47db8a9605149eb856481d305a41df81ef0fb6065c07480ed0fca1f4c0ac47db8fbe1f6c3e987b501d60562a6ec65d29b953fe16a81df069153f60418160a9f7187415354f98e161ccaa7bc16129eb1f5c41454f3808e022aa78c45f29df219444d54ed818e0e849b254eb828a072aa74c53d03f2) (q (ReplayFast.packedGroup 6 0x21743d34e1f8f9a049a270c48f0d3a138436d85109c371b5ca924e15807600d47e04dd9853205f41be4db3820e0bf46d9930c852300fc1b1810105222024401881f0fde0bf42ba930c9b5f09741104d71808616ac1f9428d857e3afa04fc09b051a35c404f4da587a6368e65386e09ae312bcab3428d813e12bc04d8d5f1d9a36a46f5828d0202355415c83231e4e19d47258da4851b3b346aa8deb1b46040401f8ee51b5e4c342b985751ae23a1c1b1955705fa08cc40e8807051936be7728ecd1bd6040401f8dae9b473554725803f1b463b9410e81011b5f12bc3fa87cb0252064c78d4da3807e04046aa8da30479027e04f8dd91b5e37aa705c5a90cea088417d8db390321fba11ecdb30fde08842ba857105f61fec11e4db38ff2206470d4daf9b5e382c2608f1a9b47368c6d94daf9b5236bc6d482b907962f826d7cda31d0e36bc6aa4da5807e16a46d282209c170c8c7934dd9813e376404d4de3a9061ed441c4dd9aace376425f8de29bb3559c6ec8e0a9bc712f41918e149bb3130c1918faa9b8b07c4a594da5878e0f143fa87f30f9622ac094959f0d3d368e157957c831b041c0c64d918b562c66021930c831b19ec248409f8136027c772818d1b490eee72c88a6831b010c2d5818d0fde35c474288031aaa083475282bf11ae113c776418d9aaa088412e8ea4813f026c6af809f1b52368c6c880430b564c343fa87cb0202063409484bf1b8906360c98dc4813f026c6af809f1d9a37ac6aa83c703a6076c1e58d711d0e3c6c0d88363032636bc58a409f8666027c6f1818d077612fc76e43bb9bc635540e981db07963b740d8819316320afc750418d808616ac98687f5109a38941f9409f808616ac98687ef1032200cab3809f031a35c46ec418d86c60634146828b0af60be600582fc831b387c6aa409f808616ac98687f3106a1fbc40c88031aaa040425f8e2506c60be417e857b0ce20a3414882bf058a027c2da818d0df63afa0c6c6b90e4a0e4408f818d1a8a0eea712cd71097e3a6a70fc2bf1bb9374e0218e7e9b2f1e1c37083d7194f210c466409b9abe38ac6cb8f4101352cce6538ca90a6a2cca04dce251c3e374c71883291ca23c4433a85a71c5238d4002809b0e56391a71ac3630cea0bf440e880726aa113c71a4e1f9c4a074c0ed81190362387a7a5c2fd10461fb21ddcd55078e0eec1e28337039621045548aad1c7f1e1c1eb4c0b871e302a70fce291aaa0f1c1e58d711c3e0d8c71082bf1c7e2c527a0cd5f1c5638947a083c7078a0c841918dd31ca2040402086751eca3e3445e87cb025206147a583b89f1b169c02083c7078a1a7c39283b9030a3dd609486f110960fca7b2c2b91b2d3d2e72886750b4e0104392809b8d3e568c45e4061841a026c030800e9e830c841918dd309863942797c10f02753c4625e8e469e17164c35c4e8d8a32124270dc23d0af20bea6afcd5f061e386c1898e509c7f064c7234e1b9abe0c3c6cb8e1b1c6335c470f4e1b9abe0c3c7158d971c360f1c1e4830b01fa563471f84b70ce63a3270dd58d1c7e12dc33985931c36387c7188e8c9ddf1e943e34e8d889e391c71a80a30c1e1464248881b086d38c6adc83111ba50aae155957c9bff1fe411f4db78d3a4f040944d5f9b6e16ac2d48d5e9b6f38c41888db71aaa37fc7778f0b1d1a09747644e8d80863a32785c3131f5d3bbe77786db008656346aa8f0b09864c1c427884b0fee22ac110869d04ba19cc75d4f0b808656346aa8f0b07e6213c3fb8313044209747654f0b89723dfc37b8f8c9ddf563477784b909860c4c7c64df9808637e2777c3c9078a0d7c021825b1bf137feac68dff0626385425b8ddd0086355412e8df89d2303f4add4e8d84421fd442693069cf30a0c735c3c9078a398e381835e9c630c446db958d1aaa34f47888deb007e357c71882211c9709747544e318ce612ec08183e71aaa08341dd87ef0fea1fcc43587cb1156123c2489303024e1a7434f86c1028a1c2c29d816b03da1dec37292f91196017441b81cb0f4a02742904e1b878e0f2cacb4df99c3608826dbc3111b6e38c42108df89c6336dc0218d5504c2088cac68e3108423d92718c7f5109a12e41f94e1bab461fd26dbcd5504c2087c6d487ef0ff236dc6b380451ae23a1c7548d550b8e098415f823f00b6022a6dbc7ef0ff236a46aa85c704c2017411f8d711b673a1c6d7c2bf1d5135c61e383cb0c2e565a6afc3131e4d356604c8519086d355672584511c9635c4ae18d551c361dcc0f2876107960f1422584710cde35646d78db71b66367c3318457196a31861728c609ab30794725844b1c6235646b885a51aaa386c1e483cb258a08540ed8d5f2ac601ac025825b04b208842c587ef0fea23443dc8e6b016e00b474680972b02398c7978f4b1cf2183c08784372b0610d2731c0971aaa386c0798eaf1cc63aca746cd711aaa386c746841b1d2139ae7188d55078e0f2c15082b10552025405f8eef01e63b140ca8ea49abf39ac6af4eef9ede06547774eff81e63c2a725cd711aaa386c7258d711aaa386c21084171e5d398e3078457086938c66aa8d711ab2010c70d8e311c973bfc20d8f0a9c6335546b88d590076386c2288daf083636da6e5ceaf08363ad26b8cd552b86386c7a08d711b96114479084151ee935c6ae18d711d9136666e58d7181e6) (ReplayFast.packedGroup 6 0xc46a7c0611bfa106c6f995b9084e353a6bec5570aaa2c6626295ca844b005496b4031844a2c640188d7d1bc20c64ad9875f0eda1c142a985550ab23e0c28c8d2119e211d47b64de18062378403095632b723ce471bc41b1ed9378636d85530aae134c2854d7d9eb20c6626993c080632c6411280611bc2576401883e10b4600f47408d7d1ea63d8c258867307e6211c734857f0416084471b83191da939a62ab85590b8e171473493bd1e5935f603085a31dc210946be4ee1807a12c46ac885707e535f603095d91afa56e420b8f349d032c641128de1006200f403085a32bb23a047c884bd07e6212c4558ee09dc71f3c0b04ee1abb23e442bd95ce9d0308947708f631632378401880610af600f42d184b11d013b8658c82251bc200c401e80610b4612c41f9884710d6063477083111dc53b862bd82251632378401884b1007a01842d18e81aba20fca3f5c7cf10ea13b23d9c47b01a6540a018c0311e11003628c83e51ab2216c3d9886f0fd600342484e658aae15642e385c51c9f39949de8f0280633cacaec8f150966018404c80311e06107c6b58e271cca083403283111da2392401d83251c5d00c6aec8f150132155c2ac93bd081a399402d806d041a35ac0188e4906223b42724c3e5031a041c06b4de19e32089458c80610b4600f46f083f3109e1fdc72483251c8a09841114e4980c2390473b8e27083e360a720c5570ab239dc9de8f389c4f011c709c2772711378625e8fa29bab155c2ac8e81277a3d226a3c5570aaa549258ccb191a8e20326e7c06d26dd362e2a985570a25351e2698f96969f01543d6c5b725ad0cc62ab85590b8e171473d93bd1e7d0896112806106621eb44064b19a7823e5a56ac4b127823c62419c6170c7d203605c84528f5b16ecab64331aa4602e40ea81dd1c1e37dc0d78e030a32154c2aa8331184e2c2c29f8c3a8663146419881951bd20ad46ea85a50f590cc62a98555169e2d7429e863d16c5089603083311c1e08946fb47ad80760ac46ed880d1bc1089604c84af0f5a21ac1938dd50b4a00ec11287f50f72213405f83f3032a37bc6f484cb062e380c0c68de48f5b1fbc11283271ba908962d28224831b14640c64331899e135c25780610f5a0cc47178e491c8238dc2d1803d07e61464423886b031a0c7471347ad80c212bc26b84d51e3200ec2d283f30b4a213c3fb8b1880c30184a308f9d0aa6155c358851281b319cc788930280c30184792845100c23c9406c8f9d2b723d146e785530aae07540ee85550ab2143426284d31f523e2c70981af0322112c7af8519168a0ffc5ab40d99b16373c0778f7881af21bc3d640619f66018425780d880c3018402080431c260c9472740619f66169c1f9884b1156018433980d70d3906269ce86e481af154c2ab86db2b05018606b8fb30b4e0fcc42588ab108e20644278ad51a8e155c2a485551f160fbc99a8ee100c2384caec8f9c80c319d43e685a707c2227c080869f0d3a07b40b58f6505fa0bec29d851f071a050c442888b104e20cc3f4952900c251ca06bcfb30b4e0fcc42588ab109e1f34423881907c22b546a385570aaa574c7c583ef266a3b8410886751f523e74aec8e13113e040434e81ed03120bec06b85410d3d035e2a985570a9215542ac8d1119da0524a9d80d710f21f92aecc4c92965575e33a869eabab05140fc877f279a4f52ae9cfb30b4e0fcc423886b0ce612440818e13031a0c4477055d1909622acae7c5530aae573634e86db0a254ce6036933881b3130c25b80d91c25572e253937b2b8700542c292d6ab7f132ca9155bb8df64e02adcc5570ab25192ad9c4cd2965568e26283faab3f154c2aa8b551a1614d46864e1f8aaa1564272c0b50c3e112222ec0411c3e4c1a22dc4e509c6117422d9376ab33006c06454619f3a4f062a985570a190366a598f8a81af035c06c87a495ab2b547d485530aaa4f0457181d503ba518419481b0a8c30c8c56a4efda8c21cba56ad5991c263ecc7d485530aaa4f045718137064252cc77e8f8b0e5612cc56a55999f663ea42a9855527822b8c0c281d503ba046426081b1061a0c7c1d38ee11c9e040433a803f0b52048c3e386f10f9620643f988bd05f6088434e833504b65662acbc5570aaa36c29e0cfa90ece1d7c9e095970e854f06392830d0e820c8418f8ee11f66384c72781010cea13042d4803f024e3c469e0869e95c73c445718ad90a822b7a571c5350a762b8aacbc5530aae1ad4356850f1f39560e2898f9cab030ed43a14e1f9c3e213a9ffcdb109b94fb69ff83d68f6f4fb433447ab8f6e1eaaabec7710ebe19ba9ffd3ff107d558e7ce8d83084e3db2a92c10f095952ce2ab85552965548e340937aa967043c2534db187de4cd26cdcdb1277a366aa32c06d08194cf63bf8736a62b1b040a2878707ae20f43e98879118e0584276841f0dc94b165aa8fc18a662d3a7d7c72103020e0a554c38f071a2aa27c6c7810e1651927b2c6790e1a0bf22b0c54b0a7a1a5c2b0939d0dc13d061cf93729e2329cca918a749ddb1e4498a4edd820219d4093933d05f93a6e1b082a69d0b019411f4e7f8e06180a728c57b0921392e3b28526901b183c04b843710be20343fb828f05c20882723c7150a4d38d63958b549c63063c97d930c9c53145471487970eed38a628a86cb0a1938961a182568f4f)))) (q (q (ReplayFast.packedGroup 6 0x53bc230504385024cca81ec1770a5540ee101856aa06f012c045502d810e54827e3c76b0eca1a3c9cf4fb38b1e161c2fe4fa99f52109c20d903c9f534a0c20e905c9f3b3e74211841d24953e7681f841520653e5e0eb81cf035d3de600e814d2ab533d62408479090633d279ac6110b5a1672796c28301213c0e2e9840e9da701c40f4446381b6192c2314e6f9cde3ac675880ef01ea425a758cfc701e64052737d2051cd3414407690b69ccf3ac47338e6f083e39a2733ceb11cce40bc20d90369d633ac47694eeb84fa0242758ce6f1d6239a2769ce6720593ac6737842724913a6e8b8841d22d139a6734925c9cdf108c7374e8f882e10848b34e8d9d1a105c20a92a89d1b4a2c210927e9cf7171c11f4e6f884a106493e4e69884e10749274e679cce415420b903a9ccf108420a90429ccb0c4418681b09cc3355412f825d1ab939760fb815c9ca314d49ea4d1b8a96153c68d4e4f8c86034c420883f0f86219c458943901f538ce32a859c9c4b10ec70ed45b0ada07340e8852d0eca4b7a07cc2e901a2121407c93409c1f034c23e864308c1379605482a69bab07cc0cd4d9b8f0a547a6c5c67505f535be3c281f9295654ea198c3311c6e03626acc1031d19178e17780fa8b8700fc97d822086630cc42f185c29aaf4b145a84d3f90ea230a58cc5191ca235623e4c0d9083639ba36ec27d011d178610588cf267e235a2e1c0d908363c3a198c41701b30cc42f080d90b46379402b859f25ae03642d08dd50b462c646f240d98b86355c2ef83310bc22ccc01985570ab2362c25787c91b36375472084c51ade34fc9de8e7b01b20c7c36e4d3f9e7e036469f4d9b9f3a1f2258cc4d11c811f262e18d57084a37922f0c5570ab23872198cd8b1c4a35bc1988dd50ce6170c6ab803504da16942a98557095e390411087f311565732198c5df0662353c7078e408663366c2f08e251ade170c6ab803504da169418983310f9208840ab87ef103221ac58c4e259c4a3754a9184c71c8138962ab855507de4cd41988e251c6612bc26184a726f6570c6f24e338b86355c13695890fe622ac72086750b4a573a712c5df1a9e57647204de58aae15647274d9b895e362e9e08e40963319ec17d848f2a7a1b149e345e1820604042f08d6f0d1a0cc236ec5570ab239822e1d5b90b861b741938e328dbb56e458c8eeb0dba366c74084511e052c6619185c28dbb56e42e186dd0b1a177c2d280310bc200fc71884af2a4635bc25c8f9d1e0517862ab855501fa040c2568d6e8b871b742c78dd50bc256e42e145e18aae155433986751ade4cd419845c39e6a38cc1058e6700d637542d086dd0b22163c2c6858b0632177c2e18d8b0062353c2f08d9b008e351c6f28d6f1e5a0f9c2bf860f1d1e02a401680fd021a2c641984d8b9e6a38cc6ea803f1cce1684758826b04421fcc4558e410b82362c78186db09861a722e1ce670b421fbc45c85c3007e08842e08f03098617bc34e4e138092023a36ec6dd1c4a0cc269ac4bb0d392c6670f8f2d07ca0bd410880a916320abc40c82110afe0bf43048e9a963302a470f8f2d07ca1d9c0ee8381043e1fbc2bf860905660a9a36ed3391cce3de436e8f351c651b762e18e6704ee01ac2ab85550b4a00fc758826b04421fbc40c8ed30ce219ec6b784ad002a023a2f0c26b1d61170e73385df1c4e353a198c5570ab2397218cc5c50b8e16fc2ef8e410bc239947cb8e670b82355c19883191a9d17060258e12866317142e38fa91baa39042f08e651a6a170c2e085710af2155c2a4855500660cc473493110fde1fd43f9886b0f9622ac36e8b191add1b7608184bb091e049c248869d0d3e051436e870b28b90cc62e285c71f5237542df8e410bc239947cb8e671f6635bc25d83309f6709c42a985570aaa1314253801d04ae0d3c28743318b8e17142df8f971a7e3ea46ea8571066203660c9872b01b13ea62f08e650b8a171c7cece410bc71344add45e18b8a171c2f185e1095e130c25c8dd52a4635ba2f0c5c50b8e39042f08dd50df63e72769c33506863b4c08082fa9f3b17142e38d8b1c8117862f180410b8a171c2df85570ab2178473484250816355c79ad38b1ccd34fe18f8eea9a6b155c2ac8d3f277a34d22f1c5c50b8e39042ef8b331a9e39a4aec8e0f008635bc6ea84b70bc315c42bc85e10bc655c2739d56f04413896adc8e6704ee01ac7124e619dd64ef47304e5d9da64ef472e4d6f8aae156473993bd1e69355e2ab85591ade4ef46ab4f978aae15642054f8b84da56226cdc5570ab2366a7bcc27726f93d96130826d1aad3d7e3928f5e9cd3155c2ac8e689ec702a41524e0f8df6383a799ccd90a7a33ca707c4d5270137a603595189bcb15542ac80ab0891376e20b8f189b2b3ccc5b64b3380620c946ca8f63064e0c3c70c8ddb1c1e1d9c0ee8de5070a2ccc18f8de896671d9c3af855303aa07742aa83870e560d8c0d8874316653d8e15b804f0b723d8c30b80a9054e1dc43af839f1ebd3d8e0ea81dd0362024a7afc66f0c7d3d4e7408f0e9e93065405f4f458912336a799cd270a6a34b2018c0611d0200c42258ead00c200c42258e8101e63c3a792c03b11253c5608382fc9dc3171c02e8267047d3b5630b82a69d03109420b84211e6656e46bc4e698b8e171470ece1d277a38ca6f0c1ff0f1a0f5c99193b68063) (ReplayFast.packedGroup 6 0xcca43fc1cd0a55218e43184608fd712242754679828659ca1b6ce8f22e106f60de8c1726b616b42da859f05ca2fa454e865d1846305c03d875d0ed621fc2ad836d06aa1c142838bf92c0a30d4a5283ff0d8a1faa1b6c65d184619041a6836c8c1b0514b458401a62605821b6cc1718921e1c23c80d30aa207ec1de89a1133a2fe43618143294a1f3c412886111461ed419f846108be18341b681050cf210047a5487f88f2310caa188990fa621fc1aa94a517f121fe621887f189157462a0838f2bed21fea8a9620837b577417895ed0cba59749ad807b0b5a16d43ae876b10fe0d5438285072bfe5944b2381bd182121fe2c0935b2bda1974ac1965d0c6e197432084832be2579c3c185e90cca22bc45a88c710ce5934b06965326f6140cafd487b8f0657423ecc14d095506f60a183ff0d8a13b443d887f10ca1f649fe81bd02c159769ad807b2cf20b9cb2e847f17ce197423b8c20acbb0d6cb2e51619d1a497a747ce8f22c159769ad807b2cf21e2cb2e8a9f188a514c0a1966aacbb4d6c32085b50b5a01ecb3c85b70b7218dcb498c470bd245c492e965d255159e63208c1515221e2423f81f92cf217a460c83552d47584c5f8535ba6b65772b50c50325d15a2e0a2968aad3f0bfc7a0569d85fe5a6c7a05695ad2a09bc1358fecad37075c1a4569982864b12b4bc52d0a4e05ec9b85695a2e209a482a56938bd207fcb3c56918f0a54bab47c083028654a4b46c1f529ed5a2e1ff96898d8213b2b43c8bb118954be0fc952ead0b1e242b2568382860572b40c5e92cf159fe08c82f506654d6e2d685b72cfa16e414282450cba3c0c73352c1a6b64b02b2cc5e92cb159f6af695cbab96305ab3dcfed22c210948b8410982120552b3cc7892b9a1592b3bca952c462a82b3ac169299e0572b39c78d28a559c63ae856cacdf11dc23f8c20acdb1b0c0a192f6acd70d345fd56698f1211fca2956678a2a125428956658f0a598e0b09661a5e61b82b2fc357182d597634b9566acb73a148d256598f064bbab2bc043044137fe6ff87eeacab007404556538d2e1b9ab28c2f1181959361788c0d2c9a3042b27c4810f0a592ab26c3ff1c1d592e0fe85652c934b4c07b4e858b923a12b23c2f117e159160f89643871e2392b20c883107506e60b594d129f106863818604833f067c0dc81a0abeb57d4a1c563fa68a310a0ddc50327a5058e37388cb0fae057e0b181bb02bd58f60e0819aac770e9c9e155d9ac322de4aec8b7514fa2e145b981ef0aa2034c3be83bf02d21c34b0d56398986559ab0cc2ef15d55846b088b8305c22fa2aeed5dd2c3158de2c0956f0b06160432f9635881e038416a556fac5601dcab756338f0e5122b18c35b0a2958560539614ac5f01a428051638f0a06227f7cfef22da108c8b1562d83020e12b15c07704a93f8e7f182651fe544e67f7826322714bd636192f52949581e06e9606aabf1e1c0fb955eac5307dcb13d62707a5583e7f6960f22c1589e65386e4ac4b0d5c30256238d861582960d063258240cab10c34d17f1587e1c983a9074e0d2c6038c4b161e2fe41df81690e1a58763bd961b8d86050c9bb561997060bac60b55f383ee11d4af95083a10603b47f656178f0a07e42b2559980225662b0ac1a5019158461779610ac27050ca2952dba5b608fab08c2e916e1583e20c916690a30ffc9fa84ed10ea2142aafd5292abe0f4aa2fd45f0ac9583660c8bf12ba71e0cae9544983ee5122b05c1f72be558261778a7cac0f02a416a5605828a050c5fa850717ed580e9e68564ac030ffc27655ff85e22a42afec1ff2be557ee1788c0eabf317bc5c155f7a76e57d69918844abe71e34a498844abe30bc460c55ef80460322af6c2e905e22f720c4c1890ac957ae37d8514abd31b0c37255e785e2306aaf2c3110359578e036936cabc311ec61155df86b21812aeec2ef05e22ddaaedc175070157661778b86aba71b0cae8c6650dca573e46388aeab9b226c4588664ab970b945f455c385a2197aab2d565170556ee5bb8b8707162dd2724c0991c913bbe7778128ab130514a29558380da103aab8c7f91dc155be32e8f02aacb17a45c2555b861e0e02aa0c1290017002c05f552b8202362aa92d25f084a415aa8cc01b0549543605882a49c9f120c7274e49842239226d9c67b1b655326aae94c8852f4d7c14b54a383f2528aa84c7652a191f6e0fc87daa90f0ba4a4354f1812e3d22718c03b1c6115863bd8560a85314cca14474988f21d22a74c47b29e14da623e9368a9cf1dfca7454a583ea5292a2ac48128a93cd62e58f349ca307cc72840f983fa03e2a5dc03b044152ae01f82209ab312d46ac4eed878e3bb2a41c03d07e539661e18e58a8ff14d4a95460785e2181aa3cc3a128f14ff623b93fca87707f4a1d53f38a724fca9fdc1f527f551ce3c292ee9c2b010c70a436f871a0dba9bac4c926e951860f89482a8bb080ca5d543983e651fa46bc20f11ad233e10588cea08701248214e7d85665422267c4cf2ac91f263e48e7ca7c30d5c1dc53c7a78e4f844fd838912b14f861c5838f126d4f1e4f38a1f071a24ea9cec41b0842457a9c5c2e112b94e064c582df12b9374e2d584bf1ba54dee36b94e6a673172c2e68776a66b082c999c7a50fde0872988c54127c14bee1009540a58b1b0c19f528381520294971524f8ac6)) (q (ReplayFast.packedGroup 6 0x2dd63c281f90a824f5444c962116ea0e34a1e562185c258dc5ec543da87a2dd2481d38b13051936326876507020e0c10c8305054a009c9cf451d8f0a152c12180a1037a2a745458901120629aca74865103fa03449cf8351152611ec28e84972c422254a1c8631154158861e186410ed62184a2396eb07fa1ed409e8500ab031d74b1d8357014259ccb3596810f0a07cca748b7b0a7e4e6c08f94a12bce225c0e087dd01da06625bdcb7b17c153a6b3c8a7ca9cb075c97554a9893610ec293505583f21582719c11f2d61268e308863e934305d41ce899d85fe0e02470c6412c19218e3b2875d0e85205eb1e815c9003153c9f9870b110623823fec5cb0bf91a8e2f486e28d431964719424381421984b0883572bd9028632994e9037a41540508a9d0ca6267c4d1935f0cba308c32d875d0ed6090c62187fd1892142435186a10e0a30d41aa85df028a2fe43628479010621423fec6530486310c32e8c23133e268c9af87fd186a1ffe0fa96b68ffb197432d876b0e93140cb7242438ca607d44cf89a326be1974611865b0c82578412186a1186a051406983ff0e92118427688610e8e52a2350c76b2dd1090e329865d2bc207d44cf89a326be31243c296a91132090c61a834d0dce2fe2121c65d0ca6308caf080d30c8207d462496a9112a218423083fd133e5394b2340a18ca653a461580a10485117e1828380814302841b3c75d0ad10cfe587838f189504163bd86970dc1028632e865329d2308c06990550c822a740508507186a11e443196208143194ca748c4903ea197432994e91846034c2a889a1133a415412d82bd0c8211e404186a1069a2fe41e086c3028652943e787d5104a21843da87c106820cfc230845f014203dc7428065020a20043ff87fd0f6220d440b80bd05e61e1cb1988a306ce0e42350c77b0d2e0d345fc86c32cc25292121c65329d22a74a748653188630ac0de905504861974af0835517f253a432981fd0286020c9e58b0f037a267c4d1935f0eca1d74b268c4b0d4256029e5c53f023e157c9e5815aac9b020cb6342438ca6310c615899f13464d7c28a8a9d0cba194caf08c4903fa1e142b28899118e1dac1218d6f1869090e121964781065932a74d05506b653a2af8d2f31cb953a6a7495f109064154320834d2ba6591ab76c1751e81547e281856e8dcf231c37386912a3d090e121815325fe1a341a456eb8eca19040e1816502d6117c54c842f093e14bab74c5052dc95b9e3b2876b092e1aac347555b863e556a3fdc7fb05f95b9624b96e389fa13e40a8840eadc30fbc1f584f8adbf08641f7868d0b3953a61ab9054987f14bc61f451d8a961d943208a93151a2a5c1e081490d8607f4069856529d2226444a842f10f2228c3da84eb0a3a0594243852f15315b7648089030b395b6e4d289a70b39266e4cc899b0b39415632990552bb95b66022808e8dcf1b140a487650ed621e441386e6ac1307e4b5496371131579e0fc811f279a4e6a6b7c1451ade547c25d9602abb31c3c0b7851ea9cb386c1f7849726bd415632981bd0cb6180432e864120aa0d649a2960901065394afc80911b125394b0495d905de308c0fa95e6abb32e0c1d48393074e0d2caec50558ca658240418091037a196c300865d19ea4154afc835929c957e62f495f88dcf13aca6d848705ea1a3a371c6e70e8e1b8ab04d60915395396a728c48adaf0b945f556d587161c3434b8730ad035a045c056d385c22dd2b35d66b15d52dee1708b7a90f721ec5c347d989fe1f6427c56d1815a0a92b67d2a124b2105c93c502d828640b2b66c7dd1ba9218e0a48862a85b50b40cd56cb828a5122a60d4c12ab1218e1ff86c510c55af628996bd0a295b260a1834b17f55b1e0a196c484d709ac12e8ffead8b1dfca2956c3871e58ca384c709046e3d2ab60c1030b855afe2628500ad770e3c5864e8d9d1a49cc20d9250ad735ae4b5d442d8bde10b2b5ec4951c355aee8b8825d23495ae61358265226d44f6137826304d244f2a73c1f90ac21a5c3a694e697bf30341728bdead6f020c30656b597da0b9460d56b395160b9454847ab982a0b945f340bf8f5602fab43d6870dc15ac6ad386e0ad5f0dd415156adaa2a107caf456ab8d865582b54c7850ac956aead582eb05c22f72b53c15306915a961029548837b18b40de5693874e5262b40c2e117cd4cf60f6877b0a82530499e567985c22a2ab39cb8505c22faab35c2e115f921ee1708bec837b06f443d8a9c837b21ec0de83572c1159760a484eaac9b2fe4af09515189158de0a187d3118e058413795e8ac3f0204a8a4b7f8a6a2dfaa28d4512a2955be03d828490f706f41ab81bd2ade4d1443d86412c2219741ac8c49184607d42a895e781a6587aab7c1bd06ae21ec2dc85ad2c22024432e8cf52d2a2e0a43dc1bd0eba1904af3964d2ade081443d92e8aba717a4ae9487b8106120c43d835929c955beaf396110cba02440de85b70b7216b42c08cf51cce5a541fe96372ade103c169801b259258640f68b8116f21e242b294ef1c1d59467e290bb084a42a2ae7c6652b9e1b9ab26c34b03792fd6036846c97e710548b2487b8bd21e0c332887b115e1b0c36087d310a6231c0af842d0dce130c5f9850317e9583623f9680ac0b050c3c195152a42198cafdc7d7119657a2af3c357037b06f4aee535b85fe) (q (ReplayFast.packedGroup 6 0x28406380a10c7a5992ad2d5a518cb319465d5665acca5922638cc5f05ca31c2b32c0b906ae2a8c1a6966498cb0b946325665964a050c0fa8c51010652942f487d50f8203dc0688c5b163a5b0c638564986ae2a92a97c1ff0ac92a9e0508635154d51462078500954f0d5c5534c4f8c721672553c0a1018e2a9a592cc4f05e25992553c6410142319c553863d15460d340c5c55b044e2c9463180f5090a062a592cc4f05e22c92631c78528a254ba553c357154e0d340508357154a18cc32880b918c531e6b24856298c7318c0fc8481010603dc3e08c791136550a63cccd52d8e31e20c4c7850d820622b7bc11509555bd692f927f0832415a627cc4f18ed5bceaed8500abf72cec636c2e9162d317e66982e918bd30fe3eb8c3e98a3314463682e92bf5314617882e50f0e4bd462856f1808a022a627c2e9189d5bbe3bf924eadd707f43c2848103115ba60e6856caccb0b94628564b8ef6334aafdccd3199a31daa39c78501061204a2a81c72c9531b66368c5a999b52943bd95fa98db0bc43c192f5189d319e335963698bb319c17482e51989316662e82f118b1319e62b82f118cd2a9e55d82e5154d317666682e518d92a965528cd105ca31ba552c2f118b92a8e5518aa498b30ba462c4aa595720b945524f158d86589a758c10f09b139a67588e688cc7198ca394ccf844e0a123f2c6751e291c9e3bd8cce83175ad45928143031633345b296c31a59062e0a186c30782152c0fc95212cca1f3c3e9882511462264a9493d50e4e334c5b68c712c660b040c587e4a9831504a604dd987360bfc6ec55e582ea57941c0545f81625ada215d45f08555b960fc9664ab9f297c50d82e7138d323e3c383d296732ce4647838d199d321e2f487832b9d104e2e98412964b31dc6448b252ba2321ab5ac7850f0e3332b13c7872c4d0abe3b282af07025adab14c7872c5140feb5a96e5084e106c81f56e5a0c6107494356d783fe07cc0fc8a6eada749a4830841925095b366d884daad6f18641544f9d9f3a414492c841924f15ad682892a1083e49e2b56d05124b2109495056ab8b5e1ff2b40c5b10ff959d62e9840aace7334c59d838d1921598655b81ed167158de2d687fcac5b1e0469755a78ee61d943b8875d2b4d588693892bb082e4a22b0cc0a7014a07a2aedc071081d572e30c82a4ab4f4de412c551d88ea2802a7fd6ab107153be011813aa9d307641c2544f842e0864505962d13cd234e4699558a8871f3ca525161827a0d22746c53502d64bf261fc07b02c130de1f7954d14a130b6288856897d3006c070944e97c7569c3724be18ef607b408f8bdf8d2e59ca5bec1ed28852dee1ce8b75860a576a4d3c3050d1d2616354868e9207085c10a821929fd03aeb0c8b0e814302841ad80ea814303ac05083592b5509a67fc8269226d1d2623a83ff0e92159243dc5cb0c01157e29f811f03ea020c240855f2796225c0e096cc8e9353bca23464d9d1a458228ec49f0d1d13a60fe847b0ac9090e1348ffa81d703ac05082432d65118e0f8838f11ca329c082424381d602841ab94e881d7147405080eb0c9a56040508beb048631243288c25037a269c4d2939f0c9e1d943b58749186e21ec1ff814503da118c3e78161010e0d5c5c2446381b615441e1886110ea1ed423184e902ca05ac2178487187d193605080eb0c9a560243dd46b16211936075824318925a4c12180eb189230b40508beb0ca2309406d8551078606f458881ed023e0d2c3268bfb17be3022075c51d01d651ac12180a10dce572a40bc58d0b26197a373c3a7268903ae075887b102e02845ba8631014256ac0de96b50ef626140f6877b071e0f4c41e890301420d34172882717b2050c37392c52c422f8a4c2c1ed0ca22f744c5898d181a0f0c9cf80db130a19446068551069a58dc5f881430fc926160b2816b264a304a43dc87b01d618c440b49038142240c1728982920702840de939f05ca261243dc0a101d62dd405080eb03da56ac1a696b50ef621ec08f86970e1259cc5f8487b981e0b945f0481784860284ae54709823e07dc1c7854311ca20f442087d30fc2205a075c51d268a0ea45bd851d268a090c050864106ae0d2c1c987092cd621ec0f6877b17d20efc386816912062df4a8e854f0d82558445387cf039603ac0b049038c9e19443b585032dc21d244814be9ada62f6a384cbe918962e0c5fc877b046657e497741678d86050c1e1877b03da20943da88a32a524b140b3870896fb2df41708be296f71474b52851d2cc2193c9a280a106ae0d2c1918321063e094c5bd4bdf828659d25bdd66b16f621ec0f6811f0ef61a5c5ef8b732ce7050c36196b0920702840de8903273d598605083572c214c4e989953aac9b1ad43a1564782d21ed2a86c37f2a1a0e02b1ed5d115fd4356ae88b06a1a305f41524bdfa1a2097486a451d81421474ac08bdf2d655606b6b8c1897bf028428e87ab0f0a07e412186412b9619445ef80d308f65aa444c8895118e218423095812c7a0b94b568bf0ac7b07e4b5488990fa652945ec5637904e262c4c68bf1273e050c37392c51822588617a96e6ab0302841a695aa96eb2c0c1728afc8a3b028428e83572ce51476050851d06ae5a0228ec75d2c765604050851d06ae59ac1a581bd014258443268b750c6221ea326c75d07261934a1ec1cd07b9) (ReplayFast.packedGroup 6 0x5da62c695daa4ef49dc8f4921d098643aabb3c4bf23c95d962c0858b0c7d0236046806700da11c2a1bc47d286d5d8e2059761882201c496f51f18a3247c2bafd21123d612e4876575da3d2483c25c90eaaeb7184c31f5759818e06d2babc1ff292517e62fa85f90e255d561988060aea71e64974412b8bf604963cb866e800b04ac0028124aea3173c30053338416097c02e9332ae9f172cade574d87162bb2ba5c191032a4372a02d40521355d261d29344ae8b0facba25149a2aa453420d9148973b2bbc5d5838d1739510e1c58b6c9673510c59c4d2d9a3e34b429d8b64ab871864ae143678f0a0d9ab7fc7172dfd5ad63c196b4ae8f1c542964b758e362dd2a23c64b288d3de63678f7896f71c6c5bd562b8bb658aa22dc55108b53d2e1088f4aa6c3120c9b0413f828604fab17c06d2c5d1ede3db9684ae3319acb8c57458ba616729c1c01527055d0e024822ead73479c902841523e5469eb5c91a6a81f503c9af5741802e007c047573faace49aab9ec06d1e05197e2e5865eae770a5415d5739a6c6114ab9bc415084248d2b9ad21b083647d2b99c16127ee0f3ab98c5d308ca560ab8fc1d70a554fbe2a28849911e21229c9d2b3097244c298cd71f26324e4a117c5b9045d49de93b90ef097a437a93bc4c1097e47b28d3d14d241209848c34fa99f524a6c93b841f209d3ff618783489fc73ff47f1826d04be469a2eac5d504a54f6e30793db11ad46363c493ef0ccd09ae135918cae5f0bfc9d155cd8f1257342b1572dae2a2e9aae1c5d52b855cae1898348a9ef53dc60a5729916e502ab61cb772bfa2e0298ac1f72629574e35a86ad0a2922de45b96c2ab0f028cac3517786c62c0289ed5d3182d300e6078b070712300a6d9c3631b65417e25e84b120bd3ff67fe8ff104c2419a7f1d17704ce44ea135d13d04d63f8ab93c5a722f15c961a18332ae47175412a572189923cba99bd3370b5216ac8f65701ae023f4c7ec84b71fc15c06b8084c30972417ab80d039097640c29eed219098643a28c6d18d20325c047f3518da31a4f74899518d84da097c8c6571fa72612ec26191e4ae0309b41308ff4a3c319cc34f500fa01e478c8f0900ca01f5c048f08415201d5c06b809012a3c3107421191e0ae3b40548c4825f22a15c6e8f99015083e485ab8cc5cb2e2f16b43005715973e0e2457b570fae1e5c4e80992092e2310948f1570fae1e1084213900cae1f406421191eaae1b0d241af570b8d661aa49cf54b986be0c34b535137a26e52e28d2d10d08463f7a89bd1a504ce09b489b51a5a2e2097c8d25709ae1240a480f842120455c26b848427084a48a2b84d22d08464902b83d205202a109c90b570585a2572ab81d205202a108c8f3518580be01748c256f78d1a5bdab80c41923dd599625b9566a3ef5c04b3291eb082a47dab80d1e323de105c904566189de143253aca752cc11ede3c487b68457084c115802cadff0e7c1c156bf8a2a5afc2895661adae598250bc787142e0f5aae9d5d3161d5bf62f48668a243448425b910a9bab05ac29a8dd4adf70fac73349858eca1dac4c256f9a42e481421091e6ad8f1e2c1eb4e0b8202382ab61c78b0ccd4c6698c90e6accb106c21091e0a927524c98f5649821a04eaa2bc78928ad58de0ff878d0aca4c8ca0354f7a9ee2c32ae9c389180d53de1c48c04a8bf3cbc34750d1a74643449b94a75adae07dc0f88a74a887510c1c5838f1659510e654838916d1126628a84990a2550b6149817507420e0a977c70d02d24bbaa07c3b305260c149d153218e1605ac29d851ea5df50b43994cc986160cca656ccad07160e3c5984cad96de0e246564ca7aace4972638c7730ee21864154945f015a07a262fcc7105e2317a632c6970a7a4f7a631c5011411285e65386e291c3022c1424845842e084c15d472980ca0902082c0a10c6a028431e810482cf177caf4410582ce1ca410180a1020a089c1d88a168e5302840b381050762089c15d875d25f631645528aa311c2318cac7945f18e207d4394834d16491ca63c287650c82588c39493d50a6606d429681371a0d1ca636183c10f0a152c44c88951142231c451956110861b8464887291089318e05081670762041411382bb042e1d7497d8aa3154a07d44e2876502ea2dec4d083811e6a2c9417a814318c65a64553c0f529ed23860fa88e0942f0aec50b945f0365285e3b295e4942704dc0da48d38a86503a428c77b26411c9e04184830bd21b040a2885082cf0d340b345e78a9e1b049bb416786ae02840b38387154a2a8c592839b076607d439395fb18be179c6328c91288620944169529057e0dc22f3caa5154e2c920c5c8d306e1059e050863d020a062c9a28aa515462c940508227154e07d415d828718e2319417295fb05ca284c50b80d118e21dec36187650c823144a5285e70f9e1f5c412882d11965a641b886e105ea19d46488167070215340c08cc898cb316c58e838f0e4d2a9e2418aa68e4f1b0cb1385df0e4d2a9e32095d28e4f050cb19955f00f608c4667418b86ae58dc0508641154a3164551863d03150d9e3c38726820b028431a8357014218f45538c5901425924b328c671546120c638877b069a2c940a186c3044e03d40fa8c3f02c21f3c3eb8875119604141b38c650a06317420d84ec987f050c97795e90462232c61f8284accb))))) (q (q (q (ReplayFast.packedGroup 6 0x5fa442a84292fcd215696787d189063492214c8e70a9a332c2a88cf10dba384c6c681c5037e07243a583fd08063d1c2fe815d28d61f443ea8b610fba2154041979f085203cc25e94b6afd3181430185cf259d5f9e1a68c84afcb1b7475586dd1b1a5f8e20e8f4717c71d540df81c90e962f8a7a3c4c109763d1c79e57e18a0615346848f5115995f7e0ad97d90a0653bc36e8e131b1a15347ad8d092fb62b347a1cf8909de3aac20e8f42afbb3d0c20a8f22afb71b746c6848b10de112c227884b1e4637342d39482afb315342a594ef0dba5f5e56c854b0a9a3484bea8bc90e960d3497a8c82afab021c75557d3895e1452a77c15b0dba384c6c6854d0a9614142838d0525ef1c0c7ad4f958a9615347c7c4831a3d37c61fd93d11a9a380420e84ef1be13d6e7d384bd09823846791956d1c2112967d38d850bf602420adc6dd1b1a15442a68549037e07242a7854b19c634442418d1328d64b3c328879d16ae0ff42b681d315ae3d4468a85091a02020c08f815b0faa215421484b7097a3e1cbdc84a49ea3020c75547fd8ffa17f42e784709d571d540df81c90e964bda716c76b08ca14026fac6510ff936262118d889b8f4ce42ce4db5802653ba6d3c5cd0d9e16726a4ccf10d2e33ca36ecd490dba108420d84271e02394c6b44d73809e032236ecd491ae610846d58f071b9e217c3fb84271ad2106c78086dd1b69367620d8f009ae710846c68d491ae636746d5841b1e02369c6dec4271ad1369e78e854d0a96369c789848b10e621b43fb888f0a8e06540c88ee71bda0cac6daceab1c59369e03684ef1cea51942c6843b1f1e12b26cec4211e3a13042598ded1e26106c2138f011ad24dd42c68e749b27011ca464d739a92108478b4d499c2636342a6854b08a2112c6a48dc11f2a3d5c6e7885b10de22442138d8107f612bc2a3848b03223e042668e069a93384c6a484af07f636346b984c1084e36726b9c4271b0935267098d8d1b260fec6b984271a9135ce1fd8da71b9e109c6b94da787f6216c44884271b0a0fec2a6854b0a8e06446ced56d1a99364e2a6854b09a613146c9886d091636f47c38f511c02373c0c8885b1122151a6c9c5510a9a153c2a58859111e37d46e38db51b26151c2198439032602546ce8da70562541c76a846f282233b42818ce29beb223c42c854d0a96373c7ad8fad1be95f4602892d6af9f075c27e4fb18f3215a27d0c6150b3910e62a8854d0146183c21c4f8f802a022a36ec06d0093012436e4e138b6e384a7b0c40b2b0636042778d7a9e8f3e1c2778f949e53007409d4eab9e4a3aaa709ce131b19373e2a8854d1b9d122e2a6854f0ce6122a709c59f0b0215342a785ad1e52108c21084151b123e6c7a1806d1ce213bc7098f889e5316b42c0854d0a9e3c8c20d84271e0235a478b806d1ce213bc78986730122022c12d802f008e01246f68e2d0976122c43882229ca701b4b784e17897a3e52709c4b70ce6122c437884b07e600bc0454dd1814a02ac96f4dcf813210ca6c6cdcf1c2e374479480410846108420a8d8d1f623e847a385cf00da39c42778f8f09721234437884b07e616ac72982811c2537466e78e172f9e36347b0805101de3742be7cdcf1c2e012c7b04fad8322151a246c54d0a9e040c2464f618aa215342a585b708a24b5c6e8844b095e3eb47b081910132151c446c43311a222326e7d7cf1b9e3ca402a92d709a63e82be7cdcf0b6e3ca2be6c47119c55f2e3ce85689b9f373cbe58d8c9b9f10847d884151e8e0a0c6e757cb884e108c7d88f2927a23e8217dc67b05f55f261569506af8f12c4ab34daf8b5636baa1dc541071e50eabe2c7890ac54f6e10793da8d9b0f243668776af87194c095533f80ee4cfa2f9c5f70be61672967c79d0ca215b40e88470837b06f49674fcd9f9a096299fc5db081d3f2e7f9904d1f96401c2d4803b11ae4cfc98657c18da613faa7dc37929f55efe32992f12f6b5ed416b57bd8b16160c30155738b5255cabddc01b01ba095c97857b98d121a143bb57b78d9e1ddc3448500af6b037415357b3a6da173caed807725e15ec633f867d0eed5ebe13b8090af5b09e49d054a98e3252a2a0ec2eb03f611e4a0e57ab825a04cc9dc57a99a3a0e2c64f53e781b64f9a6eac38f1ba95e9e325823311d5524e2d685fc8d931e2c0ff847f29251b1e36486c70b395e961eb81c72f4720f4bd0c7d329f95e7e0fd979da97e5292627c627189d5e6e1fe84ec8ccf190c23e8666a81307eca0457998d821b92a04d40901f55e5e17896c6ad131e7433753f781020baca9093f7263d54ee0a286c10f0e0f5c41e87d310f2231c72e953b09761b829fcc1452d110b8e9fc82e2a9fb07d4a7e5669810e59a2bc8c7892f215e5605c81acaf271d4c334579183fa12142b2578f835e02e404f578d8d9613fa44fc5a7113e19d4788550f873a543abc5c0512afd031609980c503692e4ebbf8b9305ca2e9abc4c615089159d620596752f0f175c3bb5785a67217f2bc1c7a125f55e063d68452aeff0bc41748b8caefb531416d865d2ce94ace25884bd25655deeaae802d277201ac16d577997520bc45e95777842a0b72bbac1fb2e515bf63c196fc9e1716d4785863eaee716542c3863eaee3478c90384bf21c95dbe2c685fcaedb1914451576b981e0bc46155393a72649ca9eed3dd23cd) (ReplayFast.packedGroup 6 0x55b47034e1da8c60f4a708c4fd1c1b073c2b54e018eb615a26fad4b107a5332e3c98568885310a451ac15b1c2615442a6854f146a15a42b5875d0f321e740e78bc90bfa173cbe097cc9793056c36e8f9a946b056c366c1d10ad510a61f7815b1c2636342a8854d0a9e152c6888ced148210a42018a350d9a07942418d1f179231a6311859c979315342a4854b19965ee43cb8d208d9b15442a6854b19da28d496f854f1a2210a427b840314820fbc0ad86dd1c2636342a4843d0b3a1a247cd8f95199634843cb85fb0eee1b345e483cb1aaa320c1198c68999715342a5854f1a22125c68285490d2e348c6a187912f7128d62a6854b1c3910a62a5854d0aa233b41f784291c1a11c2214c54b0a9a29042a88ced0a9e34440ad8e1303be5f0427f876b0d9e11ac204c43d0b39056e2a8854d0a9e152c214815b146a3444676840909de383423544098852056c2a8854d0a9628d46768a410a9e344452184090dba384c6c685491be213cc2018e4b25be07640e881e50906347c7088ccb1bea1c4c9674ccb895e393466592d700a206ba665cccb1e26130c7004ccb896e332a726c54d0a9612bc9e88ad90a2a020c2fd80911af612dc6b44e11895e3e2425b84bb1c21392e2a58a3502b6153470ec55119da38363288f8e9beb15342a58b5d095e348c2a194ef1eb537c6235846d0ed635260ef8500999712ec6f64a358852056c2048ccb146933de235865109063462665c4af158a598464bc46b08da1d94a634ac58a4e14a43b294d2946b1024257815b08521b747098d8d0aa2153c2a58ce5144e28a451a8cf90d2e33dc3658f47158a149c294871903ae173c2804ac59b1a384c36e854f0a9615440ad8ce5081228d467c869719ee12bc7a38ac50852127c2a8854b2822325c5148a2719962d1ca10871d0be633d2665c543023e332a66dc1812889332e0df874b071a4bba51ac15b081210a436e8e131b1a1c54293852d03b612bc2a7854b0aa2339424f84f10e2a28a451385491e8e599c37e8f350eed10260ad84290aa2153c2a584091be228d46728cdb19f212547234a35999637c4204815b0852384c2a58a350a0a37d251aca33146a343470687151a9137d6214815b1be2599c6fa92df03b214a26facdf102b6599c2148e4a9be3056c36e854d0a9e152c6f88d108813056c36e854d0a96332c2048df19a0a1414beb4bb1abd24bb4b4c44099c2610a40ad8ccb0dba36342a8854b1be2289c66d8a290a0a12545628cf72faa1a545d885290a4e075c0bf817b0ec61c6428084090b9e00b41158f891c9a00bc2458871044137c62148ccb1be24b7c23581d909de14a26f8c42919961d946f884950a4d37c63b28e130852056c665854b146628d46a4c6a1093e149a665c54f0a96056c2418d190c6a30ca42ac54f0a9628dc2a88ce50a9a344451c87650d42126c293415b8aa2153c42a8ccb0a12056c6a48e2519ad352666585090dba384c97b8d8c82b721540ad4d258f263aaa665c85502b610a470e88550dba15442a78ce91ea22b0242ac4290dba384c6c685030a0e349442a8df51eb63b9c6a48df1199633ea6f8cd8d0a0e349470986dd0852140c42a8df51eb63b9c6a4855128d61e742b681cd0a52121c2778ccb15922d2c67f811f0a8637c478e84151e793b9e96f846b03a2100c2b6879d0bf937d66c68e130dba140c2838d2518ce3d6a6a4c5510a9a352242ac5492a923d6c0e888551dce37d496f4ee78aa215346788f5115853aaeb7497469c1b11ac96f84ef0806076429787198e321c742ce4d258a0e140c36e85512fc234947128cde9a4b1b7428185072fc215447128d2498fb194496f44a58b5212cc39591e088531b747098d8d0aa2153c2a58429087631f467284a51c1a33a42848f5b19ad383636e84a51f4e10a421d854f18fa15446c68e0d19ae5f6c7c48ac1098a3c8c2118eaa894b15442a78c7d085210ec36e8ee7094a33a45608eab0846112c78e44a58a9e15445608483010612946734ee78a9e152c2a88429087631f467286dd1c26363477385090f32335ca118b430906150c675cce70c6233aa773c54f0aa2152c67288e719621d542a481bf19d22154675872b2c4d38362a7855109822f8c5604c7d885210ec7098d8d0aa2152463e8f43296e140c283885519be33fc70684bd096613042a1872b1be22d2c773946b07625d94a494e0d98fa1544214843b296e141c516850319be3d0c2208e131b1a15246a28e0d1f0e371c3ce8cfaa96f3d0c63e8429087611047098d8d0aa215242a58a2719ee141437e8cdb296e35146e394ef9f0e383625b84bb1e3a4f447064dc787da371aa5bc5510a9610a421d8c7d19ee141466d8f430dfa289c22083ed1c2636342a484bd096613046f88d3d1e26371e292849f1b8d3d0e63e842908761b747098d8d296e3d1c2a885071eb6337a63ec42908761b747098d8d0aa231f4a5b8f5b157e5f6c7a154b78dba12bc24a97db1f113d1e2a8854b1eb6336a63ec4291e8e1b7463e52cf8f221dda63ec54b087615443a58ac52faa2ec41a692f518f93d1e214843b0dba15442818ccb1a4b3d4455f4ccb9c261b6c36e8d8d0d2e332cbf18eaa999715442a48acb10ab55243c9871503a618c4bc244298dba36342a6815b29de5f64bef97e108522b7434b8adf090618c456d44299c2615442a697e519e2)) (q (ReplayFast.packedGroup 6 0x3474348843b28262b1464f8681071a1ae429785bb101914bea68935885370234038854d0a96153c6888715095e10ecb4b8681158906de0c087210701025604680951a3601c42a7854b146e28e43488751037e1d2c35786ad0d4a0d6468e86a1198606dc39788df108623920dbc54f0a9628dc51c854d1a220e1cbd48c331f5e0a6c36381b6812b389404a44698e2a08d43bb4121871e048204ac08d0a9a153c2418d130c6a30c2046c4af012a07440ef81e508d214bc2b680710a9a15242a58a431482348436584831a3e1944bd88777011a1bdc2da86130b3a100c204844b08d50236365807109fa12ac00a946d0ca2127c51a85fb011914be23480950a5e12bc03885b503ca1524038854d0a96120c68f86512f621b6c31886b88a5f025427fc1d10ad913e6211841d1e01124e27c8d891e4511a6234809503b2505471281e50a9201c4bd884af09261ae428a852e892711a421d846b08060fac04a81e50a9201c4bd880e3095e1b2c3bb871d055e124c22996f11469124e21d84ef158911a604a81df095e01c43b586590caa11a427f850107de1a0424986f7055e1022249c76b012a077c234850100e21a040ec84af282a1ae406bc5bb0925025604a80d72fa6025437d807089f310846de40d79c4a035a144d663084e58a2090c543299a234a06bc15b012a12bc03880d702424b7c23686550ca20fac277840509f20a24157c5bb25ae005c2ce428980e2141cb558289055d13e632a80710a9a152c52085b52e8904861f680d702b6025425780710dba048425584ef005211c435084938b5e1022090c071095e035c0ad86dd024111962d786b882b7196420184708243025406b812102b601c432884652d561026bee84211b390abe1578f2282b711c4202815b051310842138f131ad23c7404584b5008e37b20adc09508e213cc25780d7024201c42a4815b1a7a3c8c144877682b7025423884f302b612bc06b812100e2152411a877705120abe7c484b11f4d0a262d787390d7108d60e9856c82b712bc04a80d70a2a04861f680710a9a152c2838a41024211c4201843d0d5e1672090ca4107da1abc35040d7812a01c40ad86a50a9a01c434086830ce215242a782af1492292c56e84f92f620f2c1e483c71aaa56446a08d3b1a6e10246358c85194a08d4083849302420a2406b44f98a9a152c69080710d0238b40e7856c88130ca469942af895e145415780710eaa1534a118a730d522b7c23188e715690abe03881e18d221d540e4874b0dc2232c3eb94fc82b7025423792df0ca201c42c2974f00e21a04341867102b6108421384091d9e078415744098d021614257957525ae35ec02a8d85096a3532157c54d0a9e3c1c7898dab020e124c40d8dce83c315342a78e7d08a23c1c7898e89020e124c40d843882b715342a78f5d1dbe3e24083849310da216421c8dcf1d3e39f46e6409580e215442a6854f02b607843b586550cba102433886830d0213e427e846503ae3d5c7c08ed9020e124c4368859087210cc6e78e97012a37041578f6288131dacb708655095e01c43ec8405081216ec96b80172e89102603888b909ee1a820f0c4af00e2152496f847103c2100c20286dd117213dc1f684089173005c0458a348dbb0fb42dd92d7002e1022214c3ed0b6a3e820adc15b25950786bd886810cfa078427e415b8dba01c421486810ed65b8432a865902b6167236ec0710a5f16ec27bc5af093f3c5c2108f9a88531dac29784f882b719442a58e250906294a038c15b00e215a436e815b085201c445c875b19ce13dc3ce8d8d0aa2127c66ec48319b91b760ad842900e222e43ad8ce709ee384c96b80110ad6073c27f86dd081d339e70693d69173056c03885510a9e13dc2b4879d0906339a27bc0711c4a10a20bdc17b0059127e70b8f1680e310a40ad8e130aa2153c2a5807119ca289c51484f7179233dc6a183fb092a1b4c38c849f117216726a1cf37083a360267bc15b0a96154403884f71792153c67284291c26545c96b83fb00a237040778d80893f127c6a144f78a961544038854f19ca056c36e84f719ee350e36796e28dbb056c36e85cf1f3533de2a5855100e228a4513854f19ca10a470987190b3a13dc45cc4410a4d13de20780110852056c7098487092a4b5c7b084231e2d01c645c842900e2127c24a83ef02b6384c27b8bc925ae10ec00b86a108d52f2678b84151e6d13de214843b00e2100c45c8429093e12541f78e1309ee4b5c00b88558d421c64a6a44f7979211bc0388403117213dc21483ef02b6384c2a48d431e2e108c6c0885519ee392c14186029c971e5c2fd87772e821c6267bc54b0bfa1804760835d18b12156328828310f501c6214815b087621540388bc90b9e39c451a4071885210ec42a815b0dba384c7cd85cf00e121562a7854b19ed01c6208801100e24b5c42a92de917310a421d88b8946b3c5c2118d8091732b14214452f8eca1194aa784fc88cf0764233852e89f313ec27c81df0ed611c2214c15b1b1a384c2148a350a9a152c72586dd11723484726815b0852136a726c54d0a9604645f18ad8917328d42a6854b0852056c2a78d110d9613f436d84af148215446768a431b1a3e04339848b10da21ac42c88b91c9a3c5c2d3869c9c9b15442a683f7029e025421f84331ead392e2a6854b1a0a3e0425b84bb1e2e) (q (ReplayFast.packedGroup 6 0x13e474383cb01e23c1446b8b71100a200c15a885d0fde38ac0038892851f0ac4ac240f1ab6e3aa46aa8f2104ca171c7728d3d078e0f241e583c52b223a1c27c8b7117162e2415a8e2b2b6200ec44987ef0fe2200c3d4828f0c162e345c9977f0c6603c42f88b970f0e53fc64745499dfe3aa214dce871aaa13e412e829a83cb1dcc0f292de89f3355415f8e8689ef1bdca0044f1ae9641bc0c9908c894318d467a449f855a08ba249c20f012e1e92234c5570ab214ba231c4631e3e11447b98dc901e63b1a231c5591ee63a0420a842300c23cfcaf18d86888316a473991e08813040c25d867309210abe04b829b853615cc2b892db051d0a6e11082890fde15dc401828e851337fc11041e181ca4cfa0e4c54103e64f7a0dfd79126465e5a090c177040606c206bc7470e8a1224275851f110621da046d39f0cdd01c624f82af0a9e1534046855101ae338c283807119e2078456140d7893e239c24982af011a01c434887550aa206fc0e4874b09f2141c0908ab1196e32bc06b8e331669035e24f82af09f2141c24980d700e1048624f82af09f2141c24980710242035ea57942302ee19fc3ac852b0d7213bc06b4121893e0abc27c85070926023403886910eaa1d442a881c5037e07243a584090512337c5a5812115910a2604680710d221d542a881bf03921d2c144829b14e10a2624f82af0a0e124c04680710d221d542a881bf03921d2c2208abf19c20e3c14444418d221d543a88551038a06fc0e4874b0242118c5654121824213da204c549093e1e4c15784f92a92073497584f108d234941f68493011a01c42a884410942102449f970b0dbb120c5a444a1811a01c42a88a232e163372220c08d00e21544489970b09062b1a204c49f055e13e42a487932a92073497584f108d218f405080710d661284249811f0dba0abc24f9549039a4bac27781d31a4a11043c98507011a15442a484090bbe371c5f18a2c8dbb119c6ef44f9893e239c24982af011a01c434887510aa207140df874b0a9e335c65885110f32508c5608b43090604846754493855e127c04680710d221d542a881bf03921d2c2a7850309a214246748ac12cc601ec27c84930a5f173c20544f799c238cc67f42af893e01c4157852f199616ec2b58569039a1e6427b86af8d02132c35c452f8aa202342a6849f0ade32cc03886910ea206fc3a5903b0ad22d143ce879319de33cc178838f1dfa0f5a27bc52b0eb215a20bdc17f02f5127e04685510a9633d431a8c2088cf015409d443d8756525a157c08d146a127caf18bc8812b21242a3408d812a516c0464095855e119c04a808d00e21a443a8854d03921d2c2a58f8f0f221e7c691843d198d119e03886910eaa1d2c370443d8eb2230c462882511761cbc1c3838f07162d74650906d13420bd49628c82812b02342a6854f0f3a02542418d12812b120c04687930f3a0abc36d80950eb601c421e86b90a06119c5e4849f080617f2233c5030996384221ec0710d221d542a681bf03921d2c2dd85af092601ecb318ada855f0abc04680710a9a152c37a8d20855f02343cc854d0f3a1f4204ac08d0a9a025415787990f3a1f4404682af0f261e64038843d0d221a0c04a87a108ce140c297879d0b1a16142fe87550a9a07243a586e111961f5c27b94fd156913de340854d0d5e349c27b8ade8d5f1d543a586910dc2233442181bf191e0e1c1eb86810a9a118c1c586af16ea4d5c5af8b0b05260b9c58d46af8a9a2aac65184f78bd22f8c7c484b51f4d119e3aa854d037e1d2c2a78d171982345427b8da4887b0234157879d0f32025421e846689ef15342a78387071e0e2c5ab906d1939119e2c2858d0a9e15346898d150bfa17a47cd443d811a0abc03886810eb63842157c09500e21a042cd85990b0a02343b0875d0eb615342a7854b1a220abc27e81d7039e077c0a68ad925be10fc04186ab0a9a15242a58d051f0236041fd94c31e2e12e470342af811a01c437980710d56145204ac0710d0202343ae8759087611ac23392de811b01c435786dd080613dc04a854b0a9a0abc520808d1a0a1aac521843d0d6e167236ec54d011a152c04a82af1a0a01c435580950d5e0abc2a6808d0a96341436e84f71482290c03886a108e2077c21e859d0da654b4be046dd81ae01c227bc0950a9615341578a4114861abc03886dd09ee37c423586810d4113de04a82af0a9a02342a58d0500e21aac27b46dd8b6a01c227bc54b055e02542a686af0806290452180710906347c2da8c68855f1abc04a808d00e2152c21d8ac5192e0fbc3408495080613bc51982af29aa16d438c42af80e21954ba282af09ed1abe04680950a96153c6818a371472153468880710d5e52a421d85b510a91abe2a6854b0a9e344421d854d0a96153c6888071158a325c26384cb0b9e127a297c54d0a0e342456680710d221d540df81c90e965f842139662812b02542b485070a06023403886910eaa15340df81c90e9638945668d090537020cb3140958ad2023403886910eaa15340df81c90e96153c7128ad71a02142404196631a29023604a808d05361b6c2578c2c8537025436d808d095e01c42a6854f0a96344414d852f16b21a9433fc67f0d0240f2297c54f0a96347425785490a86351429786512f621a962da86b88a5f153c2a5854d1a221d440e281bf1a32) (ReplayFast.packedGroup 6 0x2c72200c6c5028a1004a1f4a8b85d62ae2540ca8105e22a1253cc6810955111e06f844694e707449714a71aef20bbc1758cd0949730641788c4894932eec1758cba946b0bbc1788ba494670ba45ca4a2d85c20bac62a48b98c2e22e2489c2ef05c2244a511c1d105b5244e1758c5a918b194c08245ff8bfe2aca45ec75b0ed619ba45cced5054602b416d4447888e4b7a28dc14508024fe2209c651082513ae21786c5287e13ac1fe851b08e6190445148938c2e0acc6f2487788fe5a1444c885310ed0b8e2f6878908fe0b8a43bc47f2a3521760fe96a890b302140418a7c906b1b5cb5344cf8bee1b1a252c58d0b0a17f21c8c25726d601bc971423b857e08ea197c1432b5e5a620cec169071a06720dcc53b03710c6e328840508e10c5e0f985352f8a52d428f428f85064a82146c2ef05e22eaa11cc0c7036503c60788ed704720c44702423984723bdc7c980f11dae56347bf87690ec2074c0ed8119032612d40d8828d1c860c6c7cf874309b638d2146c0f11dae56347bf8f93096a08e477b8193020600fc09487cb117a12941898f9e847303c41868ed681e303c4721832501e2390c11c8ef703a6076c7028f930362064c14695b51d290a366aa83c707963afc1b182bf162903c61478f9303a61d8497482391dee0a3474a836304360bd46aa83c703b60f241e583c51c0a0ccc0d881930d222ca45908b2d162a03c419c81ff0f1a0afc1ad83d71b462cc2147c329051e00d408c8f9303a61d8497482391dee0a3474a83631aaa1da41e383cb078a3e7c3a1872b18a632546548aaf057e1e342bb428f9f26074c3b092e904723bdc1468e9506c61da41e383291f3e1d0c33a88c90b521cac3f98ca9115620d434f853f07210a36146828f00760acc6df428f87960f1cac78f5504723bdc6aa8e7d1b7e3afc12e821d0fea1ee47c980991e910a3614695851d290a3611c8ef71aaa0f1c1e58363051a2f6a11cc321062e001c11c83e5099d08e61978dbf063e390c1478e95012e0c5c0038e05007e35541918f9f119e16a43f782390c1e133e2258f54865f0c5c2288006862f0c5c18f88591dae133c702832f01720c5cada8e95078e074c0ed83cb1dee06b40c7836316022c5411380f090b30c3c18b44cf864a0c5a197c3171b7e4e3413f827d1f3210946bf4317899e390c18b8f931ba60cbc70244cf9dee133c18b83f10652027a267cf931c860c5c02185ab0ed2076c98697c71ba61fd47bf8e050f72133ca78852d2b223a5218bce431f3e0c5c2d5804311921fd44268f9310ab12f4a4143179c860fc46df809f062e0c8477b4317879639f474a83171dae010c46483630fde200c9aa844f1ea90c5eac68f7f062e59947cf4317ab1a3dfc1f88d5f0b561a4418e8e051d2212e418b8e311ded0aae155809e847320641068675020215fc3d282391b151f460f6961c8ea31f443a848498aae527a3e8c6310fa120fe1a58256903716342c286028fa31f4455d8a9f05e218d4572480d871e57d23e8cae90fa22b843bf8a9f28ee2ab440d88971176203453c8541071a556240dca9f28ee1f44570881b101a29e240dc1fd15d21dfc2a0943901e654d2406c43d15ca0d5c1778a86900b1254aa647d9a9360c2a3e8c7d115ca18d454f47d185e22aecba48a9e8f4f0bc423e97288eab18e4a07475195ca0bc41778abb06ae2a1a21ec20108791d2e3c1883d107e231c45897930dc91c761e081430fd11bd66aa8d5104c63882379c78102d614ec6e2460b81a650da2ffc5ff0c162a5233fc2670dc9182e1d2860b268a2b3a305c35715061b6c2ad80910a2a1204042905088bf1c6c22f45ff86b22b4a2bbc15f0ae707dca5f42fb820e0bea2b8c1f72a75152691692290836489a084c10903d113e6bc4845285f316442c485fc85ef168cb9342af8b2216242ff429b8b16160c2fe428b842e5dda11fc3cb0f3a194c3bb423d8f0e0514af8979884771e9c11f40f19aaa0f1c1e48aed04662c82003cea9078e074c0ed83cb078a001c1c380f12b0a3a1c27c8bdd17b60d8c1c48ecd15fa0c44bca8d5e81e3001c75480f1055a0adc74384f904760c3c766423b9b520e1c1e381d303b60f2c1b183251bd606b40c78b1481e3001c75480f109f20acc6d48e2b0076355412e821d0fea1ee411d81951e3508ee715803b07960f1c27c958f1cb63c12078cea91c56001c1e383cb01e23a1cac7861705663c141548da907ca026411d8387078e074c1e583c51bd603040c78b17162a0e2c58f82f10c662c7211dcda900763aa46aa825d06223b34145821d047a1fbc00487f904750a2e6d4803b1d52355412e821d0fde1fe440c829b05160ca433a8f268537355401d82f726664c246b3428b9b523aa46aa83c707962e2c17e80091cf63c8414180ed1acd03c67548d551c5609741c38287057602e46af809f1d9a0d8c1948f270b5219d410f87ef1006206417c828a800f3aa46aa80071ace098c02e8ee5051e13e4743831f1c5600d419082af013d001e7548ee5051e13e46aa83cb000e03c48218e2b04ba0a0c5b840079dca001c078c2b90a9236a2003c07b1dca03c418f8ea91dca0a3c27c83cb078a2f74adb80071aaa38ac01d829b00c60d6c545963317d503c618f8321013d001e7548d551e420994772828f09f20f2c0038da905722dc2003cea91aaa3c841328ee5051e)))) (q (q (ReplayFast.packedGroup 6 0x7cc2a093d5112a2274453956116e1036e01389b307d60fb4320864b08d62802015c7c509ce28443bf802b01b6283446d8a09004e26cc1e18e8d0fc7051448847c5804e03444d940db8056236c50484e7142215043bf802713660f0c1f583ed07de336c4f4852729be05a43b281d908e6280406d930f122100ae2738a110a8207cc3bf83ed07de28140158cdb13d205a41c693d5112e1f745c8402b940a139c508854103e6061401583e900320fac1f78a0d0f8a282470d89d3122204ec0a1811f2226442c20a841927951f162a081f30efe4fcca5a93d489cf2e2c50c886914121f1450285430fc6139c50647e3830a1f145028869141200ac00c83eb1c4a2804488813b023e0ffc88947c58a121f12273c16b0a9a07bc01389b301a219143be83c307d60fb41f793f30912200444388830fc61f9c4088865071a139c1658e0f257a49d258fc3eb07da2d62523c1ed1221158e218856312b5178e0fa80810bc5263617780d30c864d824bdc34704ad25ae1c9934491eb0fac1f78143028a2774405ce1b14710c5e7d98b74804f0c5c013880a91b71414616483f92f6291c52a85331fc5009e1ab80210b1e20fc46d80272592076410085952c760e9c732875d20da0a9c16b48db86ae031c97d875d075600842c792c3107e0b6a2b1c56314b9202e18b8b1f004e006406483570c6a161c1f4858f07d64e143008e668f8b0fa41f786b109b11c9e49a8e1b129119963ac83dc8ac714d452844e38f2a0e64a1e9372886310c429d8541148510c64a8853312990c5e5a183ed07de28045ab87650ca628643e2896b131a149c50684e3127a0c5c31e8a210efa1c2c29d8b8d0cca1cca18bcb570c821d9432987c509c624f418b8a1103de0fbc1f68527141a28644c680b90c7a28843be853b2ce20ae4159942f039a0e0c4f4431787de0fb42938a0d03de28644c68b43140211f406987890a6a493c58f80b918f2017c18b863d14410c5e50c87890a6a07bc5a18a0108fa034c63c816b0ac6225c3ee819900662254430941f086226344b588f5057a0f7c3858317033a27a408182930f621fd440582272aae235c8a044e387de0fb45ab87650a4e28343298a19131a2d0c500847d0c821dac06980c7285a18f44f48a21077e1c3c0b7877d0e4e28440fe84e28e4f2d5c3298a19131a031c31e8a210eba2d0c50093d311b61c9c50244e38aa20fac1f795450a665bbca148895070e220445192c70a3e138c63147e391161f8c5c84c2d8d965b825cbc3eb07de1b0c36089d31c3628225abcb9716ad2f8e09b84dc972f18d44c64b8ba8d6009c1f4801907da114c31a80c896af2e5c5c548db94321df45a18a0100420fa400c83ef11b624f459a808b12222834041870b0a6e4d3c33286910e59236e50c877d0f8a25ac5a18a0107da0fbc5c685430cca1ccca7c8b568ccb190c23e802107d2006446e88db10ce22c47078665082e107c04590348e4f14242818a1d12221c9c5044b97972e28644c6863d14421df458f80b916520acc15c893d25c607640e894df0ada2834a3e853b285e27a25c5ca1916862804321847d01a60fa41f68a1103fa1e245c5893d179228842a096ef2b9a114c0fe80b9083e31e25e4c63d13192e46469891096af1c1c5ab4b8d931a0e1c1c689e9044e0a4c15d4b8b931a031c58f48698d96141cb7047c59686280450c864301a60bbc3e28a210efa2e5c9b047c58f8a2e2c50647c5971a021450c82ef1686280423e80d31722507c43487c501f62e5e0fa89109723096c50c85870b1e0fbc30085ed20ce146482e4b8d84b64e125c5c3ed07de391a5a1c65d16852dc64f4870b19b628325abc52714192d0e1f583ed01ca11ca598c1d7039e06c24a2cb57128a2d0c5b8863116621664010858707d200641f583ef0a1a4aac94292692da612dc20b808f256e4ad42fd86b8966318c45b883eb07de2e3436596e10a02075c0e781b116621bdc5bac3eb07d2399c010801901152cc601083e907d60fbc5988b8b2512588420c85fb26de4d3a598cb750e062cc25c5c3eb07de12dc5c54b8d96e216642c383e907de1ae428a92ab24d212dc95b4b8ba502105494c4b7587de0fa4931802124e212ec885835b26dd2dc659a8b71148614dc3188a5c96e32cd429e85310c6229425a1cb4312892d66328846a968700ac00c813b11f600841f4801901162d0a5abc945005600841f4801928d6022c47d813b1687020c5a18b57206a12e47ee4b57896a12c47e94b4387d20fbc7ec905b097e40c259ac17729bd2cc61f483eb24de40d420f924c932348cc20c9026928b26444a24b29a8d6031cbb94b2181ca4b824c8c991163f0fa41f684529323031c4c84b1d82e204b40d8482b83f22144415969896374b34a6e4b1785d62c0a58ad4c529ba5192576c34f0c092b96a6e8f0305b52b86b9f917495bf5ee42554add8cde173c9d24ac5958a2f3256dc2ff06912b6627784dc95af496495184c3222d10ae2f7842a95a74f5c27c4acf8ca25cf2566d5d1174d2b261468bd4958b0ba45c84ac38c22184c3bb4ac18286548255fc96905ca257a53fc2e914fd288e51183dc95030bbc5404abb8c7618a42ce4ab9a6be167430b92e2956b0ec40da4a8b95162a12559c7590d1d2ac65c08b7715d657445c34aadace62ab4597838f19552ab61c49442955757846214a9585ca) (ReplayFast.packedGroup 6 0xfbc66d84dd29be149c08c816503ae1d8c0cd8501071a57544f7409d813a5744015409d879a009c22c811d02361504385877f03e64f5444a888102d6147c46a889910f2152c25783df08b60d2c06d81410196071c04e80d101a6033c47789ad136e003c41584eb10e655da0a0c1f30a821dfc9ea88a10a961c7408e811b1132231c25783df01b623c497e81450282055c1e9848f10e6593c04c800e88b70f3401389c9078603440f993d51142152c1f583ef25fa1c740a2855d13c111663bf954a81f3072421885410efe07cc9ea88970fba061c491845901f2245a22cc3e907da0fbc66d890d09ba0e340b48119033503e62a0877f03e64f5444b87dd0e1603e422c8dd500562264463834b06ae2424af485ef11fd11662a0877f03e64f5444b88bb031e1cca07cc5410efe07cc9ea88970fba05ac0c2932d03320e3c01380f9005510c60c383e907de10c45f188fa8863061c1f483ef08622f8c4ab443183f207243bf81870ab6152c1f483eb07da0fbc22d87cf0fa621d444c961727aa137409b87270862336ca6f8527192e24e40eb876312825584280845927f2252222dc18707d20fac1f7845b1c362f8c2ad8949028a548403d85130e51116e0fc83e907de137408c813702ba050c49a43d38cee1a4c37041c9924e0cb453381f9030e0fa41f784dd023204dc4ad93cd03910cb61f583ef028a050c27341c98f0a0fac1f68e5114a2325c1e9418787d20fb4348818714ce1e140e4832d08a6031cbb98b1f07a713a451841c9830e299c49386910392256a196c899118e0cb20e4c1c9004e27341e988cb06590f4e3c281f907d60fb41f7889d1ca22944a6f8527192e05940eb8763146239642808145147d0cb63c283eb07de0cb20e4c78503f20fac1f781c9065b1b846cd86c309cd072646588cd113a210c72883d3186e0e244fe41878d221dfc22d81871686009c0e495d10e4e250437088cb113a13a20e4c3ed07de255c1c7854103921c1c38585271499061e196845b0efe1a442ad83ed07de1cb42938563030e00acb6b93b71132225c45088c71176210c36f8957149a0e3c49e46dfac8624aa0c3c4af0d221b7c3bf80f903f24f5444c88c712621a4436f80f90efe061c1ab9385107e241c4b080d107864bf2483d385107e07e49ea88990fa602040b0483f87d2055c81a83272ace3fc207cc8fb120e063c07c472d8d22156c383883f29be158c0e4872d11f6241c1c7818f005603e61ab88ff05c2541407c8915163e247a396c7070efe1a440fc872c9263255c495c6e10e4f0fac1f786c10d861c9a41fc7650e0e1d8c3bf854b07d60fb41f7816503ae07642808473107e150447d8957126225244a081f90786051436083ba907f0fac3b183ef03ae14040e687070d22072441f802b276e0e3c44c89571292231c6cd483f870e00842c7832706960d5c12c9497270a4ca47f1897f11fe24ac4b081f910a220fc1c68966907f156c1f683ef19b64d1c41f43bb8c960eea36fc3ed07de0724383870b0a4e29344a6933d122d116e19686910232283422d81191409116e59a877f0b32161c2ca858f2dba28244cb432d895e116c59a813713f2283487f83b1065a1b7a506cb350a66265c502c0c7156927e659a89f9064e1b7a4fcc3872eb11b7e1f489970a662814885445b90021354191845a839307249ef81f911f5116e3bf855b07d60fb41f786df21ee43d46f390fb21fe150421888fb29be149c0fc816503ae07643b187070eca1404239894908b6250236fc77f0d22156c4fc85630dbe23ec4a68a0983f21c2c396d3d5112e22ec39646df87d6444c1f4910b0efe1a440f993d51132225c46388bb0e5a1d343858a4d082e1b7a502d567219d27e63bf83eb07da0fbc66d94df0a4e075c3b1850113f20e3447d8957140a25224fcc77f13f224344f78a058d8205140fc96b08f4f190c3d348878cf6221a500c3bd0786009c4e049e987fe511a4f2c6430c8a274e5148b431381271672b83d09367097c12e9008928b07c40b5819a927b1c2c3c08730922307743bb48db8b56595a443c10711070d8c17e92d526a921a631a860090cb05d41be480190022194434872907d610542108283250d21a639483eb24f2105c1474865a70a1ca2408d6cf082a1084943480187d20fac925872900420064047828324d6106c92c47e9841600ec04c94888fcf16ac6fc47e3874a0f72394c3e907d63e72121d13904ba090a2e4c5c90e511f1688f926d225612e4956455d9c3628ea273c9e51c3628fa06dc3c1078626b2015c02b17922882015c0db14221dfc015893d0fce1f1459a8a0d0a66139c3f1872c89cf139c502802b127a0fa41f7869117c5139e25780db142200ac49e8b35141a14cc3e284e714321dfc3f3855d112e22ec399838712891f8e46e889d0ab91f162738a1901b6284458f951c89cf036c508802b127a2cd45068533004e26cc3228661138a07f4242918c81b700ac49e872507d20fb459484528057291c3f1802b143a1dec3f380db004e26cc1e18b9709ce28443f4875702d21f123f4c54d0aa228347128a008fc7291c3f383ef07da27a466d8a0d02d600ac50e877b172e009c4d983c301b615343ab87c58f8a1fa440087e3141120061f583ef1c36274c0a189108fcf0fb41f7870d16e1139e06d802b143a1dec5cb802713660f0c1f683ef0a96)) (q (ReplayFast.packedGroup 6 0xbc44974337866e0d344c3492f8432085c8e683632361247e48f95fd0716267c31e8a608517036c321828b0432085410b955d26160b543b294e913e924ae4778215042e4c2c515428b8f1a07f4477821905e20a2ca01940711b227ac2cc8a250a6a14cc49f96ed145d23661788e4e851723bc1c3828b13d6262442280b926d1190e46c80db11de289c48b8973123e294c32185510432085410b955d05aa11f43b5876501960764481838513b627cc4938357141d249e1e08219042a085c178878b03f647348d8918706d2248e1b5833706724dda48fc215042e4c2a48bc0db042a085c985891692371aec1a4491781b623bc48b891b08fa11ec515491b8b12164412d8213042a18048d3491781b6096c46c8213042a085c00b8a5305de11f49e4932a88fb236406d88ef090a11f45134915890a2662489c38b1311023e0fd878b011d24364968389131124264c7899f131624b44d4878b03f6393ca304907906a1442482c78b2f3d23fe7e5906a8517086410b837d06fe07643b2828a91f711f44ff48f58a1215a23d3c1fb0f4d23c61c583d091df039432e828a91bf0744b3848d981b655743ae8217042a13fc16a48d58902500a06dc0db130521961098217057602e40dc415f8102057a06dc63501b50ef63ee883b079d036e31e80da82b3086410b83a32745036e4e5815913622194497838f03e20ef410c82132c8621043f080db0666046446a89af0b3226f429d894491ab05644d8838f03e205a40cb80b91089036e4e58865125e270c1cd89af120a05644d881f12c8620f4463878b0432085446a89ab106a0d3c1a689bb138e036c4af48d582b226c40f896430e1a20ec45d838f0f16050c46a873302b226c41c785410a7606444df89bd1c4a182c4da48d582b226c40f89643286220f2432c865139521ce063884490cb1f7c4d7870d02b226c41c583bd13861e2c10c821307620ccc09b8905137207dc472883b11761ccc29e8537137e26f441fc0c728b90ef60ac89b10c7a272c1de838f071624bc3ef89ae877b270c31e89cb0d2205644d8878b077a24bc3ef89af0e1a1cbc46f884303f623921dec63d13961a440ac89b1077a26f441f880a877b05644d889c30c7a272c348878b0b3226bc38683bd0e6220fe46f88432c890ef62cc89af0e1a05644d881f10f160ef42a08543137e26e471286b1136a271c2a88643107e26ac36188a31072590a41fc15913620ef410c8215106a26ec36088a310725912405c53b12791f7e10c8217074221920acc98302b218f44e5415982b2260c41f892f07560804a4b89c30efa1f7c40589af0e1a1cbc46c87d3120a0d2ca5289aa907f260c1d2880b135e1c344c18159268a26fc9888635138520beb4c882f06dd05661c3821904260d641ab834b120a26ac43989cb107e24bc0ac8119023e0ccc35a89b8907f20fc439c35712be24141ac89c7070e202c4d78219003e085c00b838d125e0804a4b808913860abc04085eb200e0d8c80e47df86ae1f7c1c386910432084c1998359069604644d58159920a050c4e3895f101626bc00f8213042e005c044808102b21f3c41296992a520d8c7f2825d200105660fa808102b11f7e3ef892f0d2208641098359074e271c199813713721a5c41fc3af13951f7e348821904261f7c4e5890507520ccc1ab834b023226ac0a1895f120a202c4d7801f002e02240408d6501d2402a3efc3590d2224143ef854111ce26fa3efc9c70fbe0e944c147df83da1dec40589af0432084c199834b023226ac0a0872d0fbd202e10c8217072619961be81cd0cca0dfa400c50909b516660c085988e8b086410b839f27451cde3c394088e6b1cdc3a287348eab00643aa475387fe218443a84610ea658023a4c017003e022a28fc51f2a851cb636181430fa6209c463815d2d321b8408c953884f7174413d937c8e5313bca624727af3234fc9fc471f8b56168c8aa46df80321c6c38f85f28d2714e42a1853f1a4519de27893b48bcf428c91f819121f1166610c82170e420e122cac41108d5163e4898b928b0f28d452445638f164fb22aeca811515055e7fb919708324652047ce4f2f2d009e0fe8485290d0066013835b00310086a1a81d925a100660108019011e1ca4013870302ad147e969888889d70ef40b58de281f30e7c3a1402781f2009a273c6432c19116e361905488b31b0c37044318ec61d0a1f7c41920550fb60ff87851add0fae3c185e925e90fa60a194cf2949009e013851510010f7e3c69756862f17bcb754027862e18c401343d387521d0a1cbc1f92c050cb61cb88648393192c3a4418788ea4fd204ec2ef26c1009e04e80f9004e25442cc85870b2a0fa42c783ed08a6031c4cd415787d25bea015c7bd01ed009e04e802714ba249c0f689271716298c19688e700565e8cbcb4027813a03e448d8a5911ea055c0c389e514aa2c7c514864b1382009c1c780832c65061e3bd81ed11ea28041f583ed07de061c52194df0a4e05940eb87630e0e14042f38a38830f1dec0f688f514020fac1f7854d0e1605ac0e5961b114e2774360880a82af034c06889d281f32e2c18b40db8bd65e6204ec0f9039210c40c3809d2ba200ac06d8a4d0a821dfc0f993d51132231c41387d306962764a948ac12bd2099c1ab897082830e349d540db8a821dfc0f993d5112e1f741f483eb07da) (q (ReplayFast.packedGroup 6 0xd0610c821700064e8c4c4833d8c7a000a19dc93b0a82283a148c33b0a820a4219dc94b0a66253a148c53b148108e6383870b0e1a513a11bc839101e21041e180d103f623ac0e2c33d0395065e3c083d082cb036c1e1834d06b6261c48089a50d86557c16388a2800708e410c8217000605944d4819711520e3c1be81751259065e0b289a900060a442cd85890b2e1644b6e834d130e0d6c4d28781042607dc0cf88e482cb0a440018217108a08e406d83c304320d341ad8197038a1e041c781fb10e64f1c47c8955126616641bf837d02861b0c227894b0e0e1d940b281d90a9a0eec96f893e838b036c4f1892514ca07dc3c382e52f39065e109819713c6249453281f70f0e323c0cfc72d1079065e3c081fb11ca20f441d819f1176065c397419f8432084c10b87070e1a0dfc48589cf0e5a27da0cbc1fb032e067c4398932833f239441e87d30432084c3488333023221cc47c81431cb9065e3c08213042e211405c80db078608640f8964510ca210441c883b0fc222ec0cf8541046e1cbc34883330232065c0e2816502d20df44e789f70c6a1b0cbb689f4846f02e410c82170e0e1c341bf89f313e218d471289f50c1627aa0cfc2190426067c321873480070a4411c8a1f1316000c11b89e70b321f7c505893b06b6243c50d81ed0ef6219211bc239143e08dc3bd82df86b6286a11bc239143e08dc5058873127607bc4324237846e08e4161c34d13a108de1ad82368583036c10c8215042e46f48e382bf232108de11c8a1b0472243c0fa81430a2e08e450f80db01a208dc43980db078624ec0b481cb055f01c477842378d861dec3868213108a036c10c8209105220c446e83410e5e08dc34886970d2a0ccc501813712760dc422782bf1182475a001c2391316211416f88090472262c50f829104b6036c1e18219042e0d842cc837f06fa0abc3ef844f14161c1c0b289d11276153429d800305860b041ad890f0fa2286a001c2190426085410b91a1227645fc307935510061fbc10f821d0aea000c8c942df8472262c11c8a1f1012085c42282190b320dfc1be87df089e282c3b281d9127618d429d92df142a23ec90342918472036c00f8213042e005c14882df12d2279c19d82e1103e222c1b1913f04be0224800488b8432007c1098017228602244d9481f8432085410b917b06c6460219dc23912d2036c170823908fa25a216fc0db06760b7c1488239103e26a44c488a90f0207ec1e88ea71115207e06d82df0472211423e80c7278d0cee148823901b60f0c15e8219042a085c4c08965103e1e0455f91831d4e46b48e380d103f623c41638369108220e40e59561027a0cec35d834912c523061f2870d06de0dc439786750c1e524472f48a99226262a445c8411072036c1e18219042a085c8c191ad238e08cc16382c506d2261cab081cb110b1aec8b0481f93020e2c4b2480990e64f1a321c1192a6d153e2a794ea852308e406d8219042e16641bf837d055e1c1c3ac8165039a05d43218a1f1302278c527895905be07c411982911012148429a856d14b52026442888b104e210ca9e931f07ae5b1c51e8a5b0f0e2984aa9850714c90a463218981055e278c1b080db046608e450f82df0432084c10a82170522460a321c219042e0df40ba81cd02ca0dfc3ac82af06c208e406d8213042a190c48189170466247c49d82df11820a46899917b23024d5430780a30522202440190d3103e1fbc19488a9231d230606d82df0b32252c2b6894f0a662304b209416915322a4464491f81b608e410c821706fa05d43218903055e245c1198599071e282c29d80db042a0b848c5491793a20e3c499490392d20e3c49446438472036c48b86430466240c4ae49178432085c1be817506fe1c1c157859901b627444eb896312660b7c0f887498a7651a2321c219042e0df40ba85990472190c3a489038432085c1be81750b3225a44b789290f0207c4432474984720d842cc8219042e0dfc1be8175042a45f40e681650eb2036c3a4893b12960b7c3c083d1107a210441c8827106e203ca9e93e7128e240c95e9416920714cc29b894f2d42250a3a4c2152336086410b837d039a0dfc3ac85990a8214ec2b68a408c87036c9c0832d93162654496853b03e23e32157c219042a085c1bf837d0ec65a6a11cc3570e925d0411c8635042608541ac82af04d508e63a48635268a190c06d897713020ba40fe8645090a0cb44b288ef125208048c6853312de05dc11c48ef8e1a0e34988432d890a036c10c8217065a4d1ca1c89288e931d2446cc08512b91d269a2864313521dfc06d938b01b603440fe84812895190e4b989190102266431a8a5b06b2295c4b9801f002e294c3be8089123207d4157821501b608642f592f91ffe28dc119883513b511f600f8213042a005c8a291830112097c805428b8426085413540db81b6190c145847d08f624aa145c28b122e036c10a82172aba0b543ae81d10e9225a41ee83a512b91d2606d828b2aba1dac4818217042a1d943b8875d26160f2c109858911b227441ae87492f0a0a1246cc0db0c860a2c10b821526160d5c50a8789042608541ad890f14365454b0b807b1132059e14288c702cd0a2e32181fd0a96036c4778215042e1e34145891f05e224bca0388d92aba0b543b586410196240c49389d4925f036c321828b123e) (ReplayFast.packedGroup 6 0x1b0c52b85fb05090d5600183872c6e0d54001432f8006036c19782e506ab0ec44c5433781b60f0c10c8215106a0d545038a1b0d824f6442e428b846e000c1458953066e0b041d5899e866f000c19b83a714290cde52982cd80060e1cb1b428b846e294c001838705160b3453083372c6e285219bc003075a267a166c003070e1504a01865485170cdc0014237800626cc1458a2b059a08dc19bc337058108de5308953000611f4522859913ea1c340b482370cab0cdc50a423792a607bc06d864b0aa2000c1c383c3043208543c08197108220e472c88a3027a1aec11b834913bd11f64a981ef00060e1c385853b08fa51a450a447d80060cde1d2899e859b0b34145c63105150be623e88fc85170a2c06d833705ca0be219bc9b30caa0a2c31a80030772166406d80d1043208544649187239a265449689a913160cdc0f784ea936b040499a4655851618d432a497181b60af41708abe8cab5d0432a8213042a4cac4ae428b80060e941ac83572e8225c4145895c9367000c1d8946b133d26c623c8a2a935f076c0e9978e933b16b431f407580ea3b4a0c0c1810e420e6c4ce43d38f2a1ad41e949ad82e606ba30fc0b50c3e0a924d5c6ad0a21265e11893790ba25d524c1c0e3005925fe0fe8c6492ef1254a7293d6801358ac237933e8003000400481268923040c24849718b221624301496da3463fec211919e8057034c0a280830ea600aa4b3c50325d2073c9eb45d38ba65e1a00cc0191571258e00c8aba92c30064627495f80325382267c019099d1c6600c871892b700646d3417b803205ea046c0190119255e00c977a82e700640b945f9803217e2363c0190d8d255600c97aa8be700642f9422b803208aa350c0190d41254600c8fc6929b0064a64429780320a5a4a4c01926bd251e00c9508928b00649df494380324c024a0c01925b924fe00c933a8e270064389414b8032052a0a7c019029d00b600c802c8b3b00642ce493d800605641db8936927300fc49ac6752ae524c61d489a88a9f000c1c380db0786086410a83b307620e944f189fb12b207d450f883502d203441e78a3d0a9e2102497c00312560ecc492492b8b3616242cb85912db9249e74d8ff29243040433a8f4a923f07dcb99491d906a0d7a48cc52b09f1245e3b2866e9223076c488472f83e61cba405c7852c11067e0fd819e85cf096c173408f85e2023a379c38f10150c5e361831687470e8ca4242e3871e1bca0ffc1f905c506fe0ff81be922b010c6d7491381a65072486c2e12f4d240e2d7974e91f70bbcbbf48f58f3223d247cc78d2a5d1bd673086f48637038c18d48558b4e215217bc5ab05ed23c60fd9796847f154c11f48e1873e5cba46ed38b01b519569c080da888f195422348d380e237ea464c0711d6d23060388f0c916f01c46bb48a980e23dda452c0711ee1222e0388e6c910b01c4749487380e238ea432c0711b7121460388f4c908b01c47b3481f80e23dea404c0711e611f7e0388f6a8fa3006415e80db27711cd61e0961a8e5f1dfca60413f842204fa396c1ed11a51a561ce95e48c871e04b6a460ba73a3a3a1b5c77b2ca50d060f68850867b1e1caf4432f874e000a014c323000500961d3898a80070cbc0128003075e00a2160c0db05ca0ba450a4029867a00a4160834101b60f0c10c8215042e267c4c580d10c8a0ba40fd878b281646b48c18ea710720da41b587b51246228c09e891b130d15d64c988a1106a1c744c3447d843208540a1814512c620d44b642f98c6a262a014c0030c6200a2164c219042a20d451b81451231067e17283d68053009400183af0051009e3c48026805300a40cf82c9003e084c10a801711c10b261738968833f009400180db057a067c164835b1242573c6958a5f03ea191445b96c6859300a400182e70c7a25720cfc0290432085c00193a301b60af40cf858f05ce25dc164896485cf007c1098215002e0be2164c025059217ac439895c833f067c001847d05ce18f448a447d804a52bc00142e781b603441738213042a55bc39b419f804a000c06d82e5295e067a1ddd6170e5a226217cc08904d5067e529891d03fe1e34109835b069a4c7c52f819f13bd0b2610c821723a60d8c8dc4029804a086400180db057a166c014801f0426005c17c878f0d5a4ecc199813706b61c0c25580890b1e08641098217202a45448da91d1241a486401a85a91b650096012833d12590096012934505910d9610c821506ca261c41a8993028a24021b2c14312010b26164832f8c62000a164c0db065e0b9416483650c8a120ca19436580060b3631e899e85930b241668389065f0cf44c542cd8432085c00193a30592279c19e890c85934d1401242c7a65e0b32162c9e702d224ea012c33d004a086410b80032746036c10a83bb131224b44cc816903e60b24160918306d60b1c162832f130e15d44c5835108fa2572197c0db058a0b1c2a583c30466248c4ae878d06e10b262a5892d03e6086410b8003274626240b480db0786084c486836306ca262c1ac8901134a1e141a589870d861cb419782c9114915d62a580db0786086410a878d280e210441c81cb110a228a1ddc0db05ca4e2c1b8c3571315009606d8025002e0dc419e80c907760d5c9c543bb925a085c8d69087032a46da1b8c219042e000c9d180db067a262c48682e52359)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f40318003076a24b2031c00307661d140f7806302d22622031c72500060ecc07f8017001e096c46e801f0426018c4958081027b02247f3406380060ecc39280631072203c06d807111d61914318899e80e3036c06887c30786086410a823304be24ac4c380fb106a01c4a75899281ff003c420806380060e1c03193fb125d003e00780ff000604f41d483b500c6051c0a0838702b221041e741598fae24041b294fc828f07ec0f7893a827b03fc00789a881ff003c0a080db01a20a2c04e8003070e0f0c1d8839b076603fc4fd895903f605a409e8a610ca223240958a650f0e0f4442081cb028e050c492414780060e6c2a7892e827b05a40fd80db01a2000c1c383c304320854322878b281a210441c880f105a23ac1658147149e153498e870f0396248c451813d1236278a0a3c003070e389452d84852c6d050606d82e500c603fe00183a50766287a031c0031262262a007c28b01b6003c172806306e1009600183b1004a000a031c003074a18d4160400f82ca18d41488165013a000c1c383b10736003c50a895313ea07ec3c083d5108222740318a451c4a294c2a093b680c71c343a4400f8006059404e829107360ec422a838701b6003c49b89e7281a50ec420883913e620dc4078e25059627c495e9418801f1df406d86450006059404e828b05220e6c1d880d108aa0e1c1e18219042a1c340ac800f03f6502c42088391086203c4758063129615340b781cb1146071409e86bb069224ca031c0db0c8a000c1c381fb281620e440788eb10862104386877d01a205a403188c901b60f0c10c82150396228c0e2813d0d760d244eb406380060e1ca05883b11761c343be853b0e65003e3be80db01a2000c1c383c30432084c104821511ee24ec1628a0b03de153429d81c90fc220dc0e5819d028250649f180ff017602f40c5885f10461fdc007821d00c6051c17d91348317561c0c541c98e1a1df406d86450786204c41888a711d60dbc19c82c282b31df406d8645000602741d883871c4a07240ac88131062210416588eb2816283c242823882b3000c04e83b11c4a072406d864501a20e1c44e8237281605641634237941e0cec9a04159800602741d88e2503921c343be80db0c8a03441c383c32816210c11b894f02d2056403881cb038a0b244ed4159813a38940ac4291865e059614583570e4a02740018165065a0d5417c83b90b320a4217cc0030ca20e1c2cd85890b2e16441ca81fb0f020f5442082f913350e5600f8591141e14cc29e8a0b140610ec0bb8529092a16521aac165065a000c1c3859b0b12165c2c8898b11aa266a196c09d00060e1ca358e2506590cde29d8f8c82cb0a2c464809d00060e1c2cd85890b2e16444cf898b03f6502c0b282371335059606d8003070e07eca058839101e0b2c3be8e25132a1c2c0b242398a96036c06883c300060ec41d2839b127608e44f382c5066e0dbc49189d085f32274a9f428b92ba000c1cd8965076224a41d98981074a25c44b49461107205a40f780db01a20f0c145807105f21ed2145c003076224a41d98981074a25c44b49461108222740f7809d287225cc712828b12dd0b7e2088e66838b07143ab42cd8f0e5b2a0acca5302b2283a0e4c1fd03de253a04ec2cd039226c404e42cd813a11e431a898e851714ec00183871f190726241809d813a07f40e480db05d21914a2b423790822274bc8409d846e036c0e482e9013a1914001838705165dd449d428b80060ec411b81c900060e1c145898e846f027411b80030756072400f8017011619842c48591059a1804173895c859b084c2c482150b220a141ae85fc846f000c1d2892c813b072404e8237131607bc06d80d105d2263c4cc856f059a03ec0418900859b036c322859b0b12165c2c887bd0f86218445a93fd2dfa264c28396da846f000c1c387a7131d027600183b30139056606d82e90c8a000c1c39774813b000c1d281ef01b603440e48159030a191411b89e7143e27fc162877d059a02744b442cd8efa1c340f7890f0aa2036c0688645069a274439a82de846f000c0e4838701b60ba4322977482b307240018387046e0b341ca8159143e1e9c51742cd839208dc0018387131e26a41cc828b8f4e262a11bc72503920d5406d82e9030a198400183931211072600182370516072416683a1076e0e6c4f943b780060edc23e83a500060e6c4f3447d80060e1c06d82e52806150429a847d0c6627ea23ec59902b2293a1dbc003070e036c49b893d0b320e544ac893b05220eda1d0c2cd039208dc1d08999125a0eb4001838701b614d44c583b785ca500a1d0c2cd07410eb64c4859913290e86001839313110d561cd8002859b0b3431a828a865f0e9400142cd839208dc16688dd01b60f0c10c821501a20b94496898f1332262c0f781690aa20d744d289010f0a585c3ed8574859b072411b82cd1332520449642cd846e26641668003070e58dc4c542cd9262000a0e4c003074e0cbc1458237000607241aa82cd14b60edc4cc43558006287c1db898a8393036c10c821506aa0e840fe877f059a27fc4e888350392281a1d0c003070e036c10c8215141e289c4ed8781106a0f4451b884110ce27a21aac003070e036c1aa8a0f144e1e042a8864b07a2210441c87c3101e2224486807b12e60eb44f983a113310eb610982152ac2) (ReplayFast.packedGroup 6 0x13447b684270836051a0b7c00b066209842a9855702de065e37d851282df169409e84af1bf23c620a3c1971b0504fe20a841d1ad5002e0a3813f001600c40accd83083a3db20a3cf2d001504fe005846900623ce206dc5a92bad00c62a985570e06144a005d57d0f9201840a0800b0aa6156467a8f528017114403080db027a12bc2ab85550016388c6d08261006206442e18101020604fc751400baafa018406d8265033a002c2a9855919ea38f2005c061027a12bc018803b03223c943fa85c30f72002a0a0c14704fe09f43e4820d064e05bc0e4814100c210940ac41d5863e1d0a0a0c14704fe09f4193816f064a04f426e87710ebe19bc0ea831f02810756027855703aa07742aa85b9056e0c7c31f81b10b26032401184ac83930c9409e84dd2b2e018418c8b33095e1dc43af8d8f1ad635842d083e10392238c33a88471096352c2bf88ab0c121a7c2dc82b71ebd05beabe816f0aa6156467a8d7882df11442a9855919ea36ec0768eb882b33ab40768dac828f0c9c18f814702b20c3c0b741cb8bd217b457c416f8ece07743af874303aa0c940d8876d03c60d2459987c900c2154c2aa8ae302de1d9c0ee838103963bcc2108ee883971d9c3af87430aa6156459c81931d02072c79584750e562d320e5c7670ebe1d0c2a98ee91e562ce40c9872b15f62c9c59f82670cf107262d1804107e505be9a8877103ce154c2ac816e82b3051c09e877103ce154c2ac8325064e056438184df003e05be31a82db0b1e33d475c41598eda078c187834906be051e3af81d5063e0f7209ec159027a05bc2a985570d5a142a09ec13d2ac604f403081471bb6065eadc8f38827b04f40cb825b02b205bc3568604838b1be430241978c6205ba0c5c0111e51051e0ac816f0b764f040e2813d04b6051c6c186f9064e391412f8e770c624e620a3c0612eaa0c9c0cb413d83164f040ac814702de04f40ee831306463d041ab8ef90c7a300a0e2d56b02b1062e0a3813d0aa615540c5419784623d941338d5283172bcc5dc8535176d051e0ac952302de154c2ac8631028e33d47b4414782de1894318863d02b21d0409e81970ece077425a84b10316071400a8023028e04341c082a703923ba47848ed1110e3a2a0e4c451033a00c423495c71eb23db422b8f38838b12d4258818b02de18c409e819715aa11440ce803108d2119c6fe8df708ae37ca0cec5530ab233d46dd418b82de18f40ac8741027a1d9c0ee8e1f089e112c1c18e8b1dd237bc6d6831d032a45dc768416f827a062c0b7959e8317154c2aa8693031614c429b8b68831715542a9869316c614f45ae4159827a154c2aa818b02b206740cb81c503921a4c29f86311a3d07262a9855508ea2d720e2c5310a6e14e45b4863116c9065e0cb85390aa615542ac8b450a7e33b20cec18b02b2154c2aa8559033a14e429f847719d906760c58159027a11dc0cbc5530aaa15645a38531168905660cb8f6929663df42608158832f12cc7be418b827a05bcacf863d160e04f40b7959f0c7a15540c58535184d062e09e816f2b3e154c31e8c2882df04f42a9855502de3f045a8416f8aa615542a0853b1a0905660ac8e08828f353c25984b11c323824ae38dee827b04f41918146827b4f0409e41599c3212cc25e8e031afa37ba09ec147063e0c340b78159027a1b6c0c28fa31c8a3b6c26085a9007e040433a8db682df051c186831f074e05640c28fa31c12391476d84c10b5200fc08081290b861f1c12d881906be0cd46c541598642051e0ea81dd0aaa06cc063814702b205946178533184d059629e8531188105660ee81d50366031c0ac85530aae15546198c3b091230a20acc15903aa07740d894b31ed105660a381d503ba06c4a59855302b2059477a819702de062c68641978aa61554691818b8e560ca47c8416f8aa6156429b847919f105960a381590aa6155c2aa855908f233b47a28ce482b315640ac85310a6611ec67041598aaa156423d8f32828f07540ee81b1296606cc06385530ab2113c318845119ea15547a78f0f1ed214642588c2682831d9c3af964c827f36c475e413d9a9e1c0c70440ff89be351c26c40db8b42169472a402b83ea00aa05ec6c529b601c4276867b0ff63a1205dc1f72abe3c540a182310bbe55bcb19409d8efe5152044caa914da0e2c53740718d8a5972031c6230c5a1672014c1f70f0e59b2012c3c50f3e5ee200fc27f26a1003e00780db05c2018c00182190426085400f8025074a0e6c1d889fb11e6279c49b878128c220e44078071139e08cc0148321230244cc475918f21a616a43248647124101c600183870432085441a89ed121605140409448804b007c00780db05c20344031809d08aa000c1c38219042e23b44d48989075a0e741c9854d125a051c4c582e30a7605ac3c0819709d602ec05e89c5108220ec41b88bb28324f8c37992bd097619cc8d5813f1db9007e007825b01fe236406d800f05c2005c12d801f042a00941198088804b009407f81850006018c1b083b90696261a012c0ff00e200944964071801e03fc0388081125501c600780db05c2096c00f8215002e01c4044c0891fe901c600780db05c2096c00f8213002e04f400780db03f603fc170825b00060e1c10c801f042e005c1e7884101124004804836900e103fe007825b0b12164443482e680c7)) (q (ReplayFast.packedGroup 6 0x1b1e36985dc8673194419c43718d8e0dc246cc53116c523562c0858d0d7122d62138fea914f106c20e8ff29147106c7e1489da006108c8e048898c3a0a8a27ac07509ea051a434ca6915de2bd4af98af090cf006c9b6485daf760a8a41cc08914f520c60038d5d084a3b22411d1df08364752409c4692195119e1bd82c082a31e44315808c81b7110406d91ce829b075c0ef814d02a20fdc233480fadc6077c96f47fb82865674a9447dba4be506c88247d98e064e92005c3c5001608ec26e47c983be4b9416d47c7898a16f23e1c52d06911176261845c8d6f08ec35b478b80224db23bec49509f11dde2d687568dcb1e0c37243858daa0e1239fc5ad29265d9439f873b05151dd66ca85410a662d7a368c5cf2f8105be1e3815902de1b423b8c0630daa21223b6c13100591d9e38d83848ebf126408b4757858e18fa1bcc61d06f11d26ac584dc880331dc6628b3b196a0ffc0f684008c170d5cb3e436d8c160db45f991688e6b18c4b084733a8ce56aa1bcc379054510fe21f92de8e1f0ee4186838485431d6448b423785420744b68858b046d1c361e582d725c601bc12b4575803615d237fc30d069116ae02a92d884af078c12b44eb8b5613aa374c4bf05f51b7e17d84c325611b5630986d18e3616722bac0110ae91b1642486d30b3915860fe897f0e9a1582251c4c12171127624e84a30a1d1ade13284dc8a3b1c6428e46b197d2022a33cc4c3098249a2296c6d50da216720bdc17b0a59198e45c82d68caf185c2ce4655822e1f421bbc37701623b52325c6632d21192639d873f02b1191e377870102b1142e28586472042105480f4647883a108c9134645a7420d3c9d7461b80ba3922300c65712922dec15340ad815a039a2e9c5d32145176656c85128a931524b9b9241082e48c22e0cf11025116662cc90290b82408a2ccc599246a107492045998b8216622e9d23f247243e4030923a8b83106c21390208b33107c9184553a5be154a2cbc1d1292916562ca90a2814f029c064459581e603b4811459183b207444aa81ac8b1316e4419457f8bb225ea2bac01d12ad15660a181fd154e54a22abc1d903a206c22aad67b0aaa3fa421391648aab10842118ff28aa74cfc733454f83a22c72293c76512061d0a28cc23b04120cca285d2312046106491441c98d8e072227dc73d047513d627a840c89db012ca4644898cd61222275c4bf1bf1135e98495008913000c2fa85ad0cda07a42ce447d80ce2fd21d0c719074111d61e3830304f600b2234d14b22a6453c03090808073064401c87f488cf02dc01644638bea018a224c7190a4d110e00e96f0807300e43e587b92a81055608881548857566c10e43f5890211e461043e18df2180c1af85cd2e550f463b4852c8677140c19d43cf8b5252aa1e1c14f09f50b8e30b82e2876f4c9422443ad807639221d0c61b08910e5638c852c86e30f1c36f815880c3040c0c8803900c21f1c094436f888614a21b4c17d06cb05e401643558ca221ea19dc56b0ad2073caaa4339a3ee5cf4b87433189020f7a197cfaf2ded02163c281fd010a10aa196c29d02fa51d497140198b6e006218ec5ad2ea101ce039806f028d0c660d1814685f70bec18c9125097a441a18cc4b10966443a17dd121225d0be632892df08de5b42173c7852bd24bcc56042e385625aba165c2d12d6d0096bb786b88017002c0124075801601d2164c00b0ba50b1e0058ac2858b002c56f410980160422161c00b25cd0b0600587d88523002cbdb428b80165e1213dc00b2c31099600597b88477002cbd84239801659d211bc00b1f9908ce0059338842b002c776420d801638a2104c00b293507a6005949c83cf002c9e241e380164de20eec00b0dfd0726005893e833b002c374419780164c120b7c00b263505660058776828f002c0f4413f83e20e246fa93ac827b002c10a87390e7a18949bc859c81ff0f9410680a30475036638197ac8017002c23140bf80460a9a030c8d110d62c62018c0c72cf9002e005823100623904018800b027a02fc06c83f52f5a38dc03040d9827a002c06c80310aae15649de84df01fe389c2c297ad2581036611887750ece1d7c4cb97550d6e544a05fc00b00621d7c09e86b10eda1c141a7827b027e002c018875f027a1ac43b687050ba20d6c10a876707ea180405f83112b661a3c03140bf827a1ac406c80be8283174430040d986b604f419080310646137c1fb800b02de3db205fc0bf043600c409e85570aaa5b3419940bf82b202fc0a3800b0282036409e83f704e200c41188e4102df10749c48d8282b300c47b64147806239120a0c0bf006204f41f884df064a391205fc00b04621dd43b3875f017d0366018813d1c5e0c9426f40bf932e5d542d786f92a2500c6005813d0aa6155c2aa80bf006209dc2e0806b1c4e144c9c184dd095a16341a782568063002c118803100c2036420f800b0462036420d8d78817f08c43ba87670ebe265cbaa827909ed002e2a985570016065c0a08e45017e051c03080311cee3c642d5813d095e05bc6fc413f827e3c3c20c8d78817f002c0a38061041604f426884d72b7e11a473b8e091f063ce4032803f07ce040c0ac8f591c3e113474c8dc3012e064405f415988d23ce428c816f033a0a0c0ac419d8aae15542ac8baf07fe2f020b7c25d1d85051e005813d02de) (q (ReplayFast.packedGroup 6 0x1c0c239c31d1f3907fe4c08aad01122ce436481fe84a358ac12885d500de11ca4dfc483137d260e06f898294bb01bc2384a5baa4a4aa252cc4c906221a3a52bd3ff0665295620186c694a7497494d84b725511f6eb8082c1084e10943ed4907920e0d7a48ec311123929464c28948949f08cc9bf4a4da53e4a8c25e925894931c4c3a14a4796a62cdc3d38b40948b120c5a94a43a25a063c86242f785ee16a42d29272944b17a43bd8ad119765e7c6404905944a33545748d31120a322a512c5e91912334c5128ae694832ab42f48704947f32fc68787a719c128f6136902294774acc93284b324e528e695d926f096e4aba51bd05f206212cc81c414b82962ee2519c75b146528d694c92a7096e496a4cdcb690a6e2d7216ec0030e360df44a482dc8bd717ac4cd4a338ec61dac3624887a37e4884929888724ad263e19984dd131e1d224a7c7630ed61dbc362432f865e562a30ed6f7129e12aa160d393274e448c25b910c817f18741bd80bf058128c685480ed205d28be2a18af48e43562c39096f6945b407c07690a08b2b165407980f51f7d28ae84691d901de402a514c53f1bc1289e00a95ee921b289c4868fe8944f10542118fea944b1e1cbcf4a21882a3f5250fcb8107be2dda50ec4152089286e7dc82bf1f7528660fc83ba942b020c5468a9f1e2a2a42508c481170102de0ef80b6941f1d8c2ee46d18a76348227ec6d10b3a256c27e4a0d8b624e82505c5b12ad920e6bb0852e8113022441c8abd07122aba382ccad0e0928262f68c48940f4e440f49362940719446e894ca94031044bbe951893ff08cc2ce49fd8b624e624fdd6ad13f6418c210903293f7109c211926a872317441c848ad82b20b2436c41838036060c03942dd83b20b72333c667115a383a3b6c1390ed927e638b815886cb1a84235429d86fe0e0414e836491b31a4c29e88d88e0b1c14649838d19a926f66ec836506f9164e2c989bc93e7064c83e49c193e6270465f838d191906a60d4841083ff59a40ff814518ad27de9dd874293eb1dfc3d949f393820e3c1c48c9a93e30e6c9ad49ef985e27b6607838f160d1c166568b3c83534d2c16441a58ede1d843824113835206940a34111805a044408946e980c6193e32785dc8dbf577497895aa85f71b7c17d84c10dd127ae1d581b493cf16d416387390c7d158e0fb856293cb266cb0b49e383ba18124f0ca7f150924c63ca8930926b24d48e649df8f364bea4e8c46d08d6542c0e881df18e124e699b89388087010c4e849dda47e42e40c7911893b736444e8821c93b32c6ca8549d7a186063c89349d5a7d24d8c59049d3a4d644a426192b893a300ec01f9072927324e4ab383f322ae56848a149cf904647624e6d0e50982482a4e5c7630eb21c124e4cc2921aa30ba4e1c76b1385271e3b587650d1e1a8224dc49b0891271627791f693871d943474115842e0454ac58299005927065958b5507162cda4dec5850c7d072e0e58b6b0bde2bda4ddc9bd137510a6355842885d30ba45c449bf95ee2f545e6872f173d26f617782e118dd26ee5198bd29373445c85b928d253e018494b49b78d4211c24d9c94905b50a26032828888631d6c21844298852114a4d8cad90a2926a608087e8934b02648fe49a193422ac24bfd15123ce4f74ab3473381421cca3bac55b0ee900660078018827b18dc09e402b88f200aa3aac77b17bd08de1678236810b12040424463801e118a22cc78708b11d163a2875492bf55744af489f8986227a14bc00f052d250600789408e371c6c4bf458983e64c9a1b7c2ad0b1105fe0bf836e865b03741964063801e018a1bbc2b106ed267e3158621001e16720f1c23103c51fa61f287e893371e0ca98499987ca4f6a4cbc2eb07bd26561d08918926f24dc60c4923924630424c9d26924da1304884498f9f5e36c24c5ca2d1315147e240851e9317262c5d24939a3da47248a3893921bd262e1728b8e92a71f9c92c46838d06254a374c4b50dd2499a4c4d02723ba09bc92344fd84ca13f24c3d4492c6658b2089c113028d26064c08b9d071e0e245d1498195f65d34577497f860a0dfa4bdc1f10f0238723a4c749066525ce1328448855302c415446dfa5621b7c9d482fa928b18ac3c889450e2621224b8d52929ea2b02362c6c502b125beb488bfc924b2494aaf496592ca2a6a4b4c0bb182924ae4958a908e5f0e34397496595222a84ae88a6a92bb2fc4b1e8bfc92b324a405d425fa332456c12f902292a71a0408b4929925230524a7c68106650ede1db859c8487090cb8e494ba2ba559c915493fa3ce559c8a84909920657dc4844917922e2a4249ed14d2ace478a49dc38d17fd24de588838f189924ce1c48c0a92631c540ac492f87be3112495caa107162a3a494d6bb188d24961c58c0492472c241c78c38924304b4099802c9237106c822491795420e3c535490fa04a4914213923c921b10748af490b8a261b5cb5f42538462094c0f1cd5503c524266238a9b18521c245864903982a30645488c1b29ce303a480c537187523f60e493a4914709b44518fc491ef107c7f648f38a5a2b6a1e8c1db07a1018625a8060829754cc57940b783ae02dc0a548ed867219ba408c811243523ae29f853d15f5238e5eb8a8917562efc2b88bc691bb08ec35c4811a02e107c8fa46d3ad9e2044925841b24d5) (ReplayFast.packedGroup 6 0x9dc12d80490c7a0d341ab86991362140c4e9931913222ad44ef8a450cee0c3449c9405144a24124efd1530fce47a24e9c2fb2b4926468f1897f8fce45324b0c5130a2251947388e250b1a538a4a9c7650ed60c44a2f494b86425cec3b6493fa4521f9c8ad491d92a645b221fc02d130610fa461c5d7294d19f6060809106b619f23edc1f50a3519f6060809104ee09f4036863d00f60d341ab93092de2022c00a804711861a442da8323123a4ec433e84af0fb519f635c88d52b2619f422f97cf082124760368b1515ca53740ef95db0bae2b4c46a48c38d32137c4bf8aa518be569434b8ad713a61084936469995ca5374bb48698906b0d6c04847db927e1b965518aa5164a07d436181432cc61dec62f46c995c229044a5469985a20a4c1588cc88bab0acc295c04501225bc413b801d0fa113662d28e30882b4cfc66743ef85a2375a0abc705155a022459c85e913c903060ab80c1201e5c0c2e78703292503060ab85d506b6055c51581570182319c2d685fd0b9a173c1f7864905620a242ea82a9954a177c1a68c5115450a5625e87e6828309e40a042898b5a319cbd682d682af03041588e6705a25c3c0ab80c10562399c16882f682af0e942c740c1818217541ad863d0182175413f85ad0bbe17f42e7900f082a4d140ab834d02c61a441444157818216b42fe858d0c7a0a6c2ea827f082a0aa49a285cf201e3e742df8c6704f2177ca6e82d705b60acc14a81d903a203841a6856d09f21d642958157098e119220ac0c11456030420a85ad0bfa173c80785d518b2120426c44158b5a17f42e78f9d0b9a319c2ea827929ba0b5c3e482b3052a144c280966709f10fbe00383ef082a108c6b645d58baa181226ccaa52d6a09fc1a68ae287df001cae08d74859f136457484ac85132a945518b250dc6232c3eb94a482c72a945518b250d8607d40a186e51196230c3eb882502ba59fcb4c415785760a4cac582bd001e25841998f2f023200bc0ab89c10bfe2a2c51f81f5028605743e9883d11ca32ec1f58cbc82af096c0b18157059e0fbc55e86990d92456414492268d9312f44c843ef8d2e28b453284bd0106409a167d22f07de48da0b1c089155a1c143c181630f064bd2060c0c1268a0b3cb878e6705ee163a313c7992845164652d86c90842108c83542f794d2333a167ce67059e0b469f48a6c859f03049a2970f1cce5c244fd82d101ca140c2c3863d0a0e0d7c27782b3052629ec167933f123a20d418987da859f197420282ce85a303942818507268a089c1a68ccf0462091499f93e905660a4c17b82d104032ab44e0808904021c14b2c811f05e22c8a17bc7930c4d0396bbe80e101ca1032100caad0e0a270404487830bd259640b1cab90d2e020c0b140c1ae1e030458d8aa7055a27ec06086fb0aaa0bdc1598e15057a28c44ef8e672e1e003c1ad834f0b224c3496689d92efa2b943f7826b19ea13bc282805b0ff259442c380ed14a639ec7fc40c1964e27ec733970f146229a4667858f25f608043ac8515026e03045948b1f056e284a594c2ad05661a549d84b2794622a9c15989fb14261452518c9fb1cce5c3c5188aa71636145428984ef163e0c9c19284dc963f29a46678b1b13760aec13580b913c251cc5624b1b86b60d642c74ad1a20a446c2128fd6954f4fa47338a6d94da4cfc2c0963494632a9c518835906b62c6a553ca31055a2a9c1ab970f1cce29a41358ad109022b12553ca31055a2a9c58dc58f2e1d2a9e1428a691ccd28c6149863d14620d641ad8b1a94630acc15689fb154e0d5c1a58515095e5c3c2aa89d92ace33d45184aa793f60a4c31e800f0f462a9c58dd70f14f65c22553c293052a0f2c15682852c62091412382cb154d2b4653482850b1e26ec562834b0f0a2b42154c0c704060aec961829705511b96af486e5067a592a58cc50329c52bee13f860494570d64b1242638b2a28aa12ec26304ba3fb2579c323061a143c28e84f8845b0ab47fe822d016d2bc60c9819520e90a2e39c873d05152ba675884de95cf419425b905895c731645528aa314322c92561c191032a4402475c8eb02951f463e882d484cf461c904826720251b463688d2e94872b0c875498993124e5c33b826f14852b7e18293b095b72f5c5e7854115f12b663a4941114ad2b56536962a87b70f6c0ac4ad193760ba44f081f507762b12174c2e917312b2e90390b901da414a564c2d905a92b0e7ee80ed20f52afeaaf82f1191117fe56882f10bfd2af669882f119a92aee10194ec836f0c440db4aaf8d2e2b22554c203055306cc9b282a885a30acc16882ce92c30a4c14a876d0e911d168f291ed096647a21d1c745074518e625a97668c4f0f2c00186270c720a1415d8245048e0a5455782d10e26258455486c50a212ae66398c7b07122c9a557c217048e0b440e44aa98eda1462553c76d0a32258a167c2cf03692a2e63a82f119010b3e0968133129904461188d55042e0b3c1228295022129a6534962a9513531497f8dd6950311b423580e32e4529fe27784a894f72ab4177898094db4fa499f89412ed20b52534c34d1bad299e24b89628cab0b540ec81df0ca929965658abd0f4e2b9a531ccd919721e9c6834a61ad2a4534904826d2025297e3e892e28e971e1c50b83d70e561d2c5b6408f96da2cfc0478b4c8d9340e421392728bab)))) (q (q (ReplayFast.packedGroup 6 0x9c4032804308a209dc7db827904b618f4225834d140a0c341f7805f0a521b2440884c10402055cb8d84c50d0e11a410e87ef11a20a6430780a32b0e10dc22b91f08533404421391fe849311ac236806f2b4d055ebc080112b4e11ac0ab8cfa84030fbc31e8451001e542c1238cfb19ea258c08a8201098a40fa100d50b02af28fc4e98a46822302b4158838704f209dc118806500860d34186811115462a94b478b2482230fbc50282310c7a114400785b72a16091c122896302220fdc81f84c5022a144cb738f79129904560ab868f0eb21d9408a41578eb61dac08aca730ad90446a85800f207e1444367851d0a9233ec08881150bfe2a2cb2c955f1975045628c83c30a861752088ca470a320f0c2ea853708f22d12056c0650086112c31e97590222114433b82f704e20aec13c82770c5216dc1a683330b32080412483f7022a136c05685031be233d41db40ad822a08c46aa800f0a26055c2ce83650159092633b97590a521b2440884c11c69080611882930e0a0224556881103ea596424185e90e962c8a088c0650086112c17b845104e20aecbac827904ee08c4314863d001e16dc1a683330b3208041fb811509b604445518aa5164a5964556830305320c1401682490b39044602185b70c52114413882bb069a019419981152eb2112c0078111048e055c4b142018462166415d97590c7a5e0400a82010526504433e8c5f154a56940b1861d084e1a5c2cb42f784f209dc99f846f05ed017e80991ef00be05522b3c0a307c626d2294d21f23f2107c80d4155a412439490591fb212645348e685a1135102b612480ad262e055429481470ace078c1bd934a8a93060c28c8a3f148e298c29d8aca8a330f0c34b87510a92150c08f8a428307415c07690bc82af08c46aa858d060e0c1422489d12b8614640ab856703051b267e790ed083e4382363d151242e4054136921921d2454470591d0822b045412496de8d0f435c8d79087236601848db45e795e2179a088c22700ca2ad4103833302220aea31dc597253212ec88c4611a51e45bc8e292a70bc24462306d01701de42622ead069084e4aea2cbd11d253a12d49534549967a2dac3d38b4a87872af453281f5157e2cfc63d811f0ff5019602183c309a60194048852b88a239ba200ca7b0b310f0e5a78042875b09144a64297a67e11bc5444157929a0962032c0430b6e0c941ad831102ae4f4413c829708a2282c2fe844b099a173c032429782ae09e42ef8321069a0d6c192804300aa282c633863d0262257c0b1415786220c940218055052e11443d6844b09a613340ab827729e601b40324157864a003c142815715125c6a032d21923a246248f99151242a483484b91fd00ca12cc1d643b7a02647bc20f92088573482c90384b324050a5e1888321069a0d6c192804300aa003c2db84510f5a112c31e84d3026e04c426682b900f64c24a79806d0786019c23e829715462a940b18c5d03ea18342f48c6108010a5e4ab89c3052d0ae6192800f050a055c544903e82af0c94122894a818315a42cb856a8087030479680c100860242024c29314f5010e1ab815706520c8cbac815706460d3419480c1106a1a4413b827d04b6012431e807b23ee1b942ea82bd0a920db415d8043052608743828aad0fde17a424187f92cb649f20c5d2491d0a46720abc0c1009220d40ab8687031618ec15882b902ae18443ae876b018220d413b8049001e196c32e894905aa4c240ec81d108a615b41db8af30da5062e0ab875d018220d4024818b018e284ca1185150da50b0600a96548317055c06088350092062c159852b0d0d062e0ab861106ae0d34060883504fa012431e863b03161a1c19982bb0cb60a4cb6f87490a921c1455689c10bd20b020c5c357106a09f4023818b0d0f04148fb418b8622000c3b2876b1292254c2578a590eca23a436441578c7a01240608277106a0d341ab818b02ae0ac416b807b001e1a1c26e848712322582343c67d23ed055e314863b03160d34060883504ee09f40248003066624140ab96f1089e26c436396df12c61a1cb174157818209f415d890503160ccc0018357069a20d413b804900f64c243ed815712c61b1c28884dd090e25864b091f68fb74c2431d82db2a160a4c0ec958b0fb5274e512940493632b642884995964a2a8c55281432d1a5a624b0caa3154a31740fa93132849062e1ab834d018220d413e825b009218f419089050c52011c04585750316031c50982bb155214520c5c18b095e15248fb836d0c9a317c0b187e70e56493420d925a92331b1c533490580921b4a3edc4531232283c4ca4699930611c233ecaa518be569434b877b1209012602480c12e6201b431cd6f108a5055e1868ade80930304048835b02ae1a64348863b018201b433e808b008e5bc4984809104ee096c024863d00f60d341ab83232b8a1f6c277850311aa2374207877929ba5d64482867712722914bae975f0c72108486f49399322481c31c90e4920b2a945518b2503ea201636181432cc51f6e1fe851101ca12bc50987db132219dc2418a7716b62cec98a8b6a8fb7317455287db1545055e060867d0a2a12bc34c851300da022c02396f12612003c048827704b6012431e8357064610a455a8a5519ea13e449f880502ad1a6633e80c100da022c00a804712c213bc01796f10122) (ReplayFast.packedGroup 6 0x1042451c8a30a7e14f458948ad889e218c96f48a3988e150c5864869981a2c141c48c00905f093c280471ba48228f48ad410b82161c6a3edc41922211e9e80188d720910ad615a88328ea35594afc8a088e971d8c3ac89e68e371c6c2ce44d9aa4e13620fec1f503f91c7e0ef8117130509be137898883fb07ec0fe8ab6871b2c34623838d18091bfe60982e517c91b966218c49153a54545fc46dd8e3e451c2d291ea8da31e5c20946cf814259f41e581588d8f02ec54e40bf817e1cec35b88ac817f1ad419988c3017e263a343cbf1152230643aa8c1a8cfb12f425892128827104c337465797da2bf45ed872f17cd039e05280e682e305c426e46558b6a237230cc1fb14dd028e84991fb21ca028c903460d91d628bc5e84601a0ae42f4076920a89e318d4021426f84de13c22ffcacb05ab0b5430645f7a41e12dc90e45e78c6a00822eaca3b147105560aa923c86e317dc1b84519842e14622cbc90d2c1d092659082488b2b031c4f545878f261d0a2b3c00f1365157632c8a548a930f14498423783b208da128c61904a114ce1a680908293085c32b40bd829202f2293d71911f90f862d783e086e31e5c1b8400b8f3e002a28ec75d0a4d146630095ca88eb086423a44db9aae23644cd429d860a0a721ddcaeb07762e1226ccc47187614ec5864467949a247222bc09906890bde17b8b6716de14cc5b0442b985e2c1c6138c0f13da14ec4bd4401acde2aaa137d39704de2b0c4f990a687772dcc5c08a7d03de1e141dd43df965e121459643c390c6268a1e0d07b218e12ec85f43b785b6198c0ec9372868b00ec215413597ba0f7c5f3412f826a04bc01642f78da2150429a8d2885b3179c4ee4171836205c40bb84ac85ab03d40798fc8837f2c0c58681bf161d0b4e05086632cf90ad630b90d128dd0aa654883df15350a665f883df17ed02fe05f8158851b30746078c2b18061e9a144c0a105ae59f2133cc4305e2305212bc7932765094616996d0849f1d6c4a7422d946e4d3a0ffd0af218a107c7e441a994a24b8a0c1c483155905560aa911682af11ac46f846c82ab4a5c081916d216e136495040b78b1a0f444b9408fa5be11b432c841080cb165c26084b32229016e1788c6c804300e436d8065008616dc1ad834f106a112c228863d140a060c38187010042016c15a82b107360c347db808f02ae1424283856d25ae07440e9801105b209ac05b840d10221b2429484c109062eea05bce25035211b2047d14d2416017c49a405b804200e40c187010e06010c0328a050c7a11442258835069e0d6c2db867700b614242b692d702aa16f40e98011002a0ccc15d808f04d6120c57b408f816e570c233825680b70084021845100ca19dc01c81830e06281431e844b106a0d3c1ad800f0b6e023c116826b00ae0ab418787c70b7a045432a850504ce33d402d81fe845b2bd457b81bf15dd05560aa91d8804300e40c187010e06010c0328a050c7a114441a834f06b616dc2c783cb13b200841c382b5056208b4284856d25ae07440088ac8845b157467a969510d2020c56582019fae06447e2402186b6163c41a800f0041060e021803908a220d4737408fa59a02dc67a89cf0222023a010c02114f616520b1c2f12e29055e67a80ad04d626fa02dc71b06fa05e402d4115a11a43748eb91dd00c2476a010c2930e360aec4a4830f004102de9668b2104a1017e4e692068073019400780430b6e112c2288629007202441af83350a5a055c15a82b1061a3edc02f86ff2972077c05b82d507ee163c30285110d8d017e01c809100ca010c2288157056a3edc18682b1070e0d7c19a8a05089627f41a280ad0012045402f85290d92204426086c702c6131423488cf0fde2064a9591cf211601848e54163948e452423c94050322228c5d641158896002405689fd0c7a1144007858f14e20af41268963207e242c08a84c50b0e058c0c182010a861a5c2ea4201851a334c1758bd48307072c04788ff0d2e10749454163ad2a2abc0c14157808616dc314800f00720d7c2968065140a024431e8451089618140ab822d13e209ac4c0826282af00e4302804300ca28141af80910c5218f4228844b001e16dc00483432e4a02b402b82ad02ae100410041578e3626f4127859c82ab43949059207022213045aa40ad88de58ac54040a380c2480a02dc9830d424b7a01cc0a304b618f40218451089601942db834d140a089c056807b00960a0c160808b07f6016c23e806d095e055c100830d02aa33ec8a4973502c6169420d821f212200e487042018cee023c4e7811108f21b720abc22702ae0e1c158839b0fa2317c5518aa5164a1dec0fa83c1028630fc05d81610bd232d46488b3b0f9e1544069964682af12bc11382bb06660bd44ca82932b16055c2e98cfb08f2120c64c8b4919fa2b1c4178c7e82af1c1455684830bd24a6c88d92a52176018494840ad844e010c0328a05069a028c12d863d08a2112c2db82851f6e177c2fe8c670b9e11ac05682b1061a0a24154815719f6058e23c848319fa2b1c6668c7e82af439480991ef23f645348e691b1230a159a056c5fd0b9e11ac0568677011e098c08881570e5618320abd1f9083a406a088d20b0e56481a056c5df02c60aec2fe85cf08d60a4c1318089155a120c5658af1011e1cac04190568147044405682b1070e)) (q (ReplayFast.packedGroup 6 0xdb4b35402980522c242188b0701a22c442b883708aa70d64581446186a62bfa068c02916120dac57e814503ea03442a98461161e020ca7e8483289911862308799051e19ba230c70306d6154c1ad8aeb0102024480a443186d62bf40148b09028a07d4068808308622c4428484610aa603ecbd087be8aa72bf4172966b06ba2c0a218c36b15fa10c41728370886300a4584931506e10dae0148b0906d6239c5818145051e53f43e787d310ea20f44788b0f01ca04aca858b112d162c121b5c8e7160607dc0148b09028a2bac4a694fd0f9e1f543e988750f8220f448983d7160a1d1cbcd950a805300a458883518a0e3ec2014c36b00522c3c1a882f116050d4658780eb07d60d4457f4429842a5efa014c0830f3a0dac147866f0bbe239c581894d00520d3457f436b886210a4589836b160e140c230c4832f962c3a214c63108510dae4738b030f0e07dc1eb883d118e0a3c34b836b0d46177cb448b0e88630ce41b8c8e716050ce60fa80830f0e5e94a04428f81420ce45888431051e2c3c3288b0501a629ac04181f526861efc3e994a515fe1cdc1a58b02851f0ce458885e9086202843208a6b06e210c4050833916221904b7e88af118e17a43c195e9051d0ce619c843188f22c14328842989062c3a1b8c56316050dbe06993430ea61ef219cca6b06722c3c050864106b60d645758b030bda158a19cc339161a028432086510ca62c1457e80d314d6020c0fa93430f7a21844f4846116120ff4283978d039e5d4a19cc55b14d62c34050833901062c3c3288631160a27d4589436d86ae2c0a19cc789014219042429791112a226c43087c1116219a419c8afd0cba2c143d9841f1c1d0ce624281f901a25162147c34b15fd09be1ab80ea847f001c3f3809a804b16bc0124109840e04220a5c60d029507262d681c9292507860508a5f2b5506de24a896725d21d8c43f418b855a185c0c5822f00263b540db85b9064a4e349a89743061e08bc0f086530022519c4a5866f054218c411f906d2e1e25341378ab083c3194c00183710cda180cbd68a230f92551c1af41b7855a062c11780131daa0c3cba193510b720f2c4198717036e21ec4f141b79daa20cc27195dd2e1d062e15685b9036e062c41941b784e209fc30b82ad25e25efc0ec82a12ab5062e13885b9064e0c3c1e183b6816b0284733855303c2375a017c4f1005e062cb878357001e02840db967d1cce0b4405a8285063e0c3c1b740b586b627ec28a8e67267e01dc2ed846f085202d43b6890c836f22f4150835b069a003c4fd8e670a2a144c27781b7050a0c94193890c836f375c99f85db29b2018c21489a6831700bcb8784f1005e062c1ab835b2cfa028452589fb1cce0394279850309de5dac0db933f050a0c9419382fa836f53640db879313f106de78585910baa1a5c2f48c4a83170ce4b444135864206da05fcdd714ba0962017c4f106ae09dc01780bf026a5374b3e91f700da53cc1ab94dd2cfa10c48fb41359dd60d5c1ad834d19ea0db403d825b14961b942f4828f24ba45c428a84af0fcd02fe017827700f613c41ab835b069a02fc03694f3026a53740c5843186b6003cb7c85150a2613bc2ae842909b9062e0c58366826b0d341ad8357017e01b4567866f0ef253cc31882771dd601ec09a836d86b6096cb7c8515095e0fd44c8413587ea0d9c33192f103a254444b2813506da57f4b51436d97ee30540a18986826b0e1c49b88eb12ba24a205fc631054209dc98482c11dd601ec00780bf0ca2537423886992a0e07640e88047035e1c3c09a91f7031712043d540bf917a47dc36980a10a2a144c1fa85dd06ce018c97884971a9100be13b82c11dd613c41ab834d106202fc017879311be114c8fb806d2e6253cc32481590e7225ca017c2771dd60d5c1ad825b2eca00bca6e967d23ee5be40368e711cea53cc2818f0b263230ac2418938805f3bacbb2958304ee4c24160835706b6096c8fb836d2cfa028415e857505ae255ca798833005e276c2cf85b50fde1fd432687f9109a12bc1f9818b08f2120c61140bf869a0d6c1ab84f1106209dc775800f0eb61dac36c9549199618dc31281d1049e0b6c288967d0d6a10c419080bf23ed1b663ad834d06b613c441885932eca1b644b484f30ad125a641884f12eca0d6c1a685930db20d5c70085031e1619368fb864d14965dac34b8c1b05e2312a46fc2d30e2e1b3a418c4f1054222f43ce81590673028419c451facfa20c209ac1b506ce0a6433b81351252147c5814367ab021eac4bd95152d650a661b382a90532237ca8a896886cf56043d596b306ce584c4bdcbd90a3e2fc24b9c9f706652586a528953a9ea5a6238fc1d90e3d0dbe1db836e929f29ac5868aff1622020ca8a494d962e2baa4a5c7630afe0b6c33181d9070124ee3c28a18926b21643a89018926301cc2bf492f8eb62aca484c7851211247620c927a9237246c83c89d6923743f48528191248524263c48c48920714544fd48a39212240c45189c8923316dc021490d8bb2399a485c90b084e246a485d28b083a41aa31dd0572552107c93f406580ca18ea2ecc35b0bb258c2482c41f215923fe809841f23dd23f628196f691d7259450c892891bf24bc60c433f867e305a46ccc3b0a76311a467d7472eca0e52134c93b183503fe02e80fe84bb097413448c38592) (q (ReplayFast.packedGroup 6 0x56a214ac9c71ba108fe6da94ca846b030c016409b846a02e42178007065210ec192809b047e3b2c14a8ec4847f0c8419484291f560c9405c842f0876001c11f84af096e03c47c285150a1a13bc38183d088530f141e58429085e001c21d80b9064a026c3b083290ed21d0c62c8c5f0a7a1f9a013c7610ed21d0c1e383cb1d963a847628e831d4a1cac1b18ca91956009c629443b864a10c612d80910de910be21483cb078a10bc2c783f11ac510be11a835b01e2134c28a42358ec208d2214c7730ec219bc214842d9cd60522214c5fb06521da43b081d30ede02e407884511abe15b428a84c90d1e118a1e8cf3b082e3e920b2c1651202311a0bbc32109a60244b1884d307f6161404882c1008e04ec0458069291a080c0bb938706b61444214850082ef05dca2e81e7089a0f42214c75b284501060808193097e01047ba428b8b6a085414543ed89a25e2a1cbc5ad2eca0e5c2fe43d78ee61d743b5866b0eed0eee3ce93ce87330394a85425188d6094423643978dfa1bac3bb42d785ae4a921bbd4ad11d108763398d3482930754141821d02910dce1d4835e83ab024410e81d51f3909d633685ad001e065c11984cf0c05090e31a9350843b3cb429541d581e2173c2d686030dda1be4336866b001e077416382750d120754225814883ab173c41c880f09f905261cb832501e23e742e7866d0cd616b400783770292099411d8209043a0754072829710921b5431a9362843b3fbc7ce8e7d1512090c4b68373043a108c57387e6843b38549309223206649b4855821d020e01742d487ef0fd2206492a87e506c2563a1bbcfef2e063e741688377048625b41b9889d057e5c0c73780f52066236c3f78803089e1e9a1cbd7031f3a0e5c7f7839905a20ddc121896d06e603d48198fdb0fce12fc83043999f3a03c42e7866d0cd616b400781491cde39f444980e5128e21221cbc27f072e127c18f8346872f09fc2e785ad0c0603c4336866b001e0b4437c86ed03ba0b1c13a84df04ca1f141ac898a86ef16b413c8ad486e73fbcb81925911b61fbc4018e6f1cfa470c15f88d7089e4a321b8c5bb09a25f421b6c5af2b790dae33981030de222ac8f081270d3a1dec3934353808e5c821a3c013067b062cbe443398b6609fc2e78e7e860f1b1446142d7a4b610948294205878a02843ca83af00520b5c102839909c61c5c9a283dd04120d0c0f18b81039a094c4cf936703162e0c242835907750b5e3ca80a105ae22e41cc8a230e690b5e05082d70e69081631880a12b5a0c1cb08820517024b8c30b8de5054e006c9a9857f0a922dfc2ff43078f2a07640e883dd12621922102c795268a081439d864912620d1c1bb870c83f707ec1eb42ed8d6a26aa16ed46b2cf90a763a2867d0bed0a3ea7d825102b109d62f989ca84e719dc014426f835e0c840d9425d836a246c01442158f2216bc39c86210cd613ec4ff41d5a9ba5eca0e1c25d265505ce010975a822f05ac9f840fb81d616e4138818b2e864d449f4933f1cce09c432240eb8b72003c07586630eba1d944a480fb0d520752075c31f0b720c3c0c582dc815316e4007938d009e045c07588930c2e02a438b839f02e635cc28c821482e70914123829d0b39045e027938d0b72003c07d9283038611446b9946b2f8608541398275048a091c0b9802d00c604b41838b7b11264b8c0ef8117093a27ea10ac66312be0b6c1ce854e838716e49c68593106609c44a040fb8ca6268a075c451271a16e400780eb014225243548863076a35ccb03827304ea5c3a075c04f25064b8c52f8d7303a20ed458e40d184625372014ca6b01a22c3c01482f104de2c0a014c029161a0344587847f01d62c4c04181c281a300a458680eb16261dfc1b580d1162203ec57580810386584c230894c83871dfc04e81c72a0503ee0688b11051e04aa068c02906d62c340758b1301f62c243bf81f90aca034444c41bf8286027207dc029161a1b6c07d8b0309020ce44a7834d129903ee0148b0d0902070c0148b0d01d62c4c3bf81f90aca225444080812c3e5b1457f81c10db603ac5898029161a02141fe8e1b26f6121cb338b0b2a4e4f8a075c029161a07e4147872501d62bac240808705da265c581833d1622253c3c280850bde06fc8b1961728a6528c1fe8b090d761d3435f86bd1132225444d81c70382386c2a4821510a6231c41688810f8203ec2438b0b160210b437182e10a46227c2d3899906e50cf60148b0d090203ac57589970aa50bb60758aeb00522c3424081f9161e1e24b42889911421f4c421902d05da2bfc581833d06a62c4219ec029161a07e40758aeb090217acb4241bf81d62bac0148b0d0f0a0dc4040958881d70db40148b0d09020d6c5888029161a1e3407584af0e4a23e444c8827118e0d3457f8143067a545422c9699072e00cc2d0819f8cea04042e040eb80522c341b880eb1606265c57581bf033e0d6c588419f86e200a45868b0701d62c0c47c88a110862264463878d051e24b41f6819f16122bf41e586210c5625145198247085103ae07581c386ae2baa075c371160e18c4040825b00522c340fc8b0f01d61e24bc8887728f626342f6889511360ff457e8b050f6e22043e08b210e9e178c217843b03862c2c298852086e300a41b5c48116190bb617683d681a31f4c0a294fc80530dac57e802905ca) (ReplayFast.packedGroup 6 0x72a05bcfc5120a42ea057c00b005e02ae3b087730cdd008e0da8272801705242fd85ad0cd619b400781e90016004c00d80230c6a18c4231843f26da02bc9e88451089602dc09583f500520f44055412b8036004c4d68f9703a60a442894109836a0fd4059c2d9005102be0a4800b0036003c01180130cd610fc9b684630c62188c31a81e90bf616b4336825b04fe0424132817f2fa6145412f86b708a602cc05785130522073c09581b307ea0a5449f412b829219b433585fb03d2002c231825b04fe042428a83210d6d042600780230036004c335843f0c6218d43b4800729ae0fd40558e3902ca1f9a005c1e90bf6052428a8463025e18d40f485fb0bea042413f86310c4616b4335866d0292003c005809302de114c289978912b604aa005c6ab0cd619b400586b709ba0f241e39585092e0ee44c7416f801e08243b64109801e05241fb86230c6a07a42fd8513029e05bc18d8108825f17d423181eb0cda19ac31a8137047a112c097810983d20fd408442098636144a0d7c1d903a206ba097c66b0cda05240078b5903ca4b7c41c84ef080a08ec0ec81d1025e565426e416f801e17d42d6859d03d217ec335866d029205bc05c845104fe0824a65809f0d6e1452104c4510172003c2ce851504be04bc04f416f83d217ec0a4851502de003c2fa85ad0b3a19ac336812f0412125c417840f045a08f613f89af0d6d08b61fb844b2aa226b2104c1e90bf6144c0a4416f841207a42fd81490a26003c2fa85ad0cd619b44ad816f0c624f82104c00f0bea16b42ce81eb0d5607ac2fa81e90bf616b4336800f0b3a19ac0a4822d27a213141fb844b00520b641fa81e525be082438f422d801e167428984970eda13720f5c1e90bf614540a441e98bf617d42d6866b0cda0524007856d28d6239c0e681cf03a2074c0f48511128a195411e863503d61854503859d0d8a4fac13282910e0e1c64225844f04c60c6c14c842b053a0bec023822d01065aca14cc029011610ac2ff829d0a721bfa131c867074107aea35866d0ada073c0e881d30bf605240f485110c6a17d433592df03d65664231840f052107ae335866d0ada074496f800f0b5a07342fa8395039e074c2fd814903d214444a281eb0b5a184c36a872305221e2cbc0423d8cda15b40e981e90bf617d4473946b0c6a19ac336800f029214444a285ad0ee20ee20f5c6230d8907a623181e90c6a02ac0a4866d0ada074c335825f03d5080620e901683d73cb416a41e9801e17ec336856d03a608043b181eb0532052428181d1039a239ca3585f50b5a19ac2ef863508c608240f4826327a2024c2298a071e5a5eb49f5823c85330a2c2c341eb8bea18d40f581490a0619b42b681d303a20734473946b0b5a19ac00786150b3a4c94104863107721d9c30f84e51402542a0f5c635070e080435d81490cda15b40e9866b08c607ac12fc45101261ada0f5c66b0cda15b40e892df03d6239c2fd85df08a6042423c8c252c4e3032100c66d0ada074c473946b0bea16b4335800f058e05bc0ac859d0bf2097c100866d0ada074c335868b04c708ec13f833284bf003c336856d03a619ac0ac85f90b5a17d40b788e728d608042d6866d0ada003c0a481d30cd605642fc85f502de140c0e888e728d617ec2ef8f2d2f5a4bc431a823d8232024c45c802904c64e3c0448923032a020c11e8fbd14362f72100c635077104ae38c8911264904261a68357015605249e8845102123cb4131827f0cd604ac2d697ad0bbe0804014946b076a0e74331829901065acc154420183de28541004109870e2bc40da802881573cb405584510bfd02ae0a487031e5a414c335866d24b602ac56e891c81573dbc335866d04fe118c0558265047628d2055c25f22dd024e04980ab026e532c98495991406140c206810909a60c842854093821204dc26994cb015618b43188a03009a026c264817f014a566404980a709aa003c9848321062225441be850b040f103c27a85d726960f6c1034109826e134ca6580ab0c5a188c3188a03009a289c04d84c902fe0294acc8093014e0c94084829589a612bc984800f07ea0a543cf82d726da3c0c150830685af165cab3902f06ae216214ac3f5040e24a427a95270b2e097eab3925a82130e1c284850311ce10349848e6727d6403c0f09581122e248c24487ff10d102ae09b84d3299601340528093014e135426484af064a003c16b96ff052a097c1c388630156239c434913d25c611dcaf6893c815704dca6584d509a602ac12f930905ae003c2648295009a029c04996ff021212bc1928cf506220bdc1ab86050aaa559c44342f794ea4e5443494f709ce44f212fc00f0992135409b94cb0136134c05582d7052a01340538109014a56642578325071a4c2412f42958c6e029445683150529097e67a82f7075224fc12d871b2692097a17bc20709ea0bda1c6c503011e4c2420682f79cce1cfc28542d7826e134ca6580ab014a026cacc976505ae140c047840f261210ba16bc09b072e04240268137144e1324a65817f2b32024c05384d3095e0c94984843b071a0b5c21482f70aaa17a4653438d870e003c67a843f0eca0e0c240838c887704dca65930909a60c84b84442f872e399a084c1372b32532c28280a50136142402680a7021110a63ba8d2c87a3549c46c410986b20d3c08442118422))))) (q (q (q (ReplayFast.packedGroup 6 0xbac0b1405783e238fa013c9930cf212fc95b401f804e007c13e9742803f009c02b801f063e0c9422881b5272e00a202bc0270b720c7c1878327064a084c02b835704e209fc058807d2e1e028473389fb2d12176203ec1e905a65c3a02bc027063e03ec075831f271a007c1929397004e0c7c07d805703aa0ce4807966b2d2656aa02bc7332e1d009e1568227003e015c18f830f064e13c4152824306b20244225860500fa41348039029203a093c835401f803e13c401340a5824a01e63818148804f007c013807b063e0c9c1928557014a4e3405480c306ae0d6c138827f166203d426f84dd01fe176424c8079045503fe26f946b0a06080ca57859302e103d603d890305ba5c3a013c01f004e13c4052c0a510b103aeb0880a7ae1e0c7480740a5803e01ec1ab827104fe03ac01780af0a3d013e0c78ea4804f007c03d831f061e0c9c10980b9056e4e34027844f01520d5c13f80b11ae6029cacc80a506fa009c07a82a118fa18c40bd970f01425a244fd82071ccd03d603d967d2e1d009e3b781d30ec21da4055856d0d9e009a00fc451003e0c7c19281b5044e09cc01480f505b1007e00f807b00fb4d449c6831f064e0c94152824306b21654174401f803e03fc228807d016309fc11385b9063e0c3c19e818b01620ad4a3782a1070101f613f807c81ff007c18f938d045e079403ed08901da46e200fc01f03ca01f4187832701fe048c076909e824719d407690c881ff487c33a91d2803f015c019807d0af20c9c15b938d0246113c00f825b04e2040433a91a9252a03fc90f407d863e01f409482b7003e477c07a924082530c7c0f290a701da477a03ec30f00fa048c0f2909f01da474a091c30f056e007c8e980f5244901f602b8033064e04041b182fd104220743e5880726aa01f409181290326114486281e5864e09fc12195df0549048e228844b21621304859407d8f96083c019818f012e4d74091857d00fa1ec202bc05706b6024414e832503ca015c1ad8359064e0a961529350845f0ab411741e9a7465d9408540579dd60a7418f832500ae089c0f485bd08a2284c17680b3084e3f447da802885db41f48968ac3005107a614e832503cb2b440f291a480af3bac02b84f103d10796568842703c907a614e831f01f607a4b874057a71a3bac14e8327064a0c7c187805726a216f4121849f14260084473866505d2440483e90f121b244b488d836315860f7a174c1cb272e0b8e21382d8854b090c010429d853a0a940a48afa854b0a740a4827f064e0d6404882a5029211ca152c021003d0a7614e83390e063cb413f83250c0a0a94171841d04863f4a171c24322050a961219104853b0ce47968325053a108c3ed429d94423f5a01ac035219a00cc7f642998026571214ac0ad19e90036048800d04fa432a006c17f001a3cb4876400daaea04bc2d495a321ce0fec87584af08a241bc01d822108821fbc395886b21ba112cbd790e3001a063486d400da1a6171c2d486730096112c871800d0c1e435c1ba82e305621ac2131d5a30b0239d212fc2c70b39093e0808675110508461f38210822f14e408b42398b1a08e2054c2b7015106de28181b6849b18bc48c40c9809a03240d3809b063102f605e953c8353003c0d442398b0a126a10dc5cf1071085e005866e81f3086c07c95850c2e18dc10b824f0f261ce40ac82630a061aa44a482a4843703e41768262839323f46d840f983921e4c131824d0e860a743c9826303920934aa481d111ce18dc30b8217052a1dac127852d0a2212bc3a1958501f2224c9b1825f25be134c26282390e4a3ea414c821b1f6e0d7c12d844105af242c31d4299863e249c14c88a711690a6647b9166852b1e4c13181c9049a1d0c14a8298854b185c73e82a50523187c14842958f26098c0e4824d2b0a05643a1839f0c6e185c10b82a304be2524262830d1309093647386370c2e085c3b187650e2e1c4c15193631daa0a54237801b11ea140c20685dd048e09341af42d587820b5409784b521810b5625984c120ed0aa62598fd88393098cac281c90e7e0a762848299873e0a5644993631daa0a460099780839355240e887930c6e561430b82170a3a07242c685cf0ba208cc4db87170cc60a42131cccb04c50a46ac28617042e51bc32f871704660722131c617133a20cc2db89fa845f0d1c117425f91265ce211ec617042e16b4319800b0cd6561429382750ba21c5c331888882cb173c0058164845b18dc38986c48413114402141e59fbe10847e94035806a00fc7eb40df83ca196406f846b0b9e5c1a0f5d0f3084244020f2c65908d6101c81b863881bf196423585cf08de07ac06f860b03d1037e237865908d6173c0f581e925be037c0ef81d90806101c0f286d108261e741048325063e155c0148d7304560c3c3af891a8413173c0f485db050a5bc4045804b005d07ae32c92df03a211ac2378209012207ac31a85db0b9e0244135858f06b2163c3f189bb0b1e1de43d083d9158a12042c7834b05d228644f042098c6a196423584070b9e176c667808b0096010a0f5c65925be07442358403032a18d49c6858f074a163c9a283dd0f36144c73441e98e6658420cad4dd0bb6542a0bfc25b012105be2e881658fb20522097c12f20fe43bc079911c825f04bc228910e825f447421184211fc23cb4898412b832a) (ReplayFast.packedGroup 6 0x577497182db048a40dc07c400d833e114431e80232d4a023c10387930ad2112c2288d25033e1c94a5786370c6215b401d862503a218f4007839f0e760c341b9825b001a03e414281e30b3a19c402e84c50e520924146405d9f6e096c39288130352169411182750fe61ebc294400d801a568c984846901463b542d2803f04421fcc45580db213a46ec02e9200833f1e4c2b486370b5500ee8aa921f2436426c8ff85a9007616ac84d90ed280a01840cf92110392474a103c6310f26081c143429989fe26da143c4511e5a1e4c31b85fd0c7a5a9412180f90ad215b49e881d1050e59f4011408f811e0d3c318863d2d4a0d34147d5dd0517024449a408f8c620d34576407f8c6e4b5c00886312d4a1e4c31e844b2ed615a42b6850703a2023c07a807f24150a1e32d92e2825f4d3409782a91fb909ee0f7802884eb29a4142422d92a65482003c0070459097e003825e84e3001c1cb426b800e0a2a10ac007042909a60038274805f001c0174265800e293a131c0070ead0986003874a8227001c0894251800e1922127c00711b9090e003873e8477001c3234073800e01ca119c007059108be00382c68457001c1624229800e0b0a10ec00704f5086e003823a8427001c119420d800e08320f3c00703cd0676003819c82b3001c0ac4147800e051a108c6f7098e0092107c0070f221c54119420ba7ae1254b8f42078e0615a203ac007034624840d3807483d7206c23241e989b651fc3498d0b0a8234120f2c2f50d22046409140ff897e03fa0eec007102e09920edc4d128d907560ef96f283a707d4a2c41b38902120c5e641b1af6a159a09ec007027906b6a9e882910fa1f5ca20841f28490696014893304d1065e00381dc831707b4b41417bad32116417a8691024505e61d6895e82e3001c3cf865325e2288c06e828e82db07d41f44163a97a0c8c12e412984b6024400f826a8247007c1994109aa16187c12840ff897a04ba07dc4a1021103ce07d90dd21f21144079907081f743e4879842303d63cb47e8405d80ba1fbc46884792b0d03d623c8cdc8137194410d8b58800b424c87292070b520014427948323c6112c051807f098a481203fc5bd229a439434885b708a21eb41fd9093089600440098015240e017c80991fb0146064404c800510be01fc2bd8671086e145c255407f917e0f942d48691007e082c34f869d02221b6c8ec809b0c12183c8d882b1054e0d841ba91cd02023b742e1807f1ddd026e003885f07ca1fb421a84370b7e115428b840f0956026c3448685032e1292002c1910f9a1fdc0028081079d03c633984bb0206138206ac0912e1d02ae149837d03b20dda054c00305260cb41c182bb02f208a401682450fa1027e37c96aa813748242e291ee812f15cc72e405d8b4a52ea027c1ef03ea1862003c04f078a0f2c3b980970ec2085cb3e805d000e03c42688020812f0f141e5804f2b5618d42c7405d809e0f2c1e2805d0b1e1d840e980f10ada58c202ec0ab01ea001c2d8801f009e0f1c1e583c525ae5f44009967d27620c8c010404f803e3554710804f04c2026c764404f813e3b2c003804f2aea03c2027c05d009e1b6c6aa823107920f14142835e809f03c404f8ecb000e571c1f680130646367c04b83c703a6076c1e581b12762013a02ec097013e3b2c00383c703a6076c1e2805d0df20c8c75281b1272a03c4ae383ed053101760788d551d92171c71085a5012e377404f8ecb06263a8401f82230fe21ea42f887ef0ff204040038231078a55d41b886fb1aba0a146cf805d1dc225f45d484930c0d027e71080971bba00fc6aa85a9013e3b2413082230fe622ac0548ebb2b1a3a8433a80d50d3a130476240d58db603c400380a91d76355404f8ec904620f241e2835f050a098c6e540a99aaa388404f8ec904c2025c6ee803f04461fd43e587ef10d619cc25d844109224c0c29d8ec4813f388404b8ddd0b5200fc6aa85df01360f3c3f787f30ff221ac455809f1d42563475d8673020612ec220821d091e55ec3bd836b1762172204fce21012e377404d83cf0fe622ac3fa87cb0fde21ac40c87f91aaa03c473c8d5d00ba177c2d4803f1a72040433a952b013e3aec25d844104221244abb9303043a55ec3bd816d06d607b405480d51d09027e6aa80f11cf2357402e8e21012e377404d83cf0fde001c2d885a9007e0f1c1e584c52f164b5c6cf80110fd255e47598eaf2b1e0f8c2498e8281373cb437a40978136025c07880071aaa08c41e483c506be05dc142409b812e001ca5e81a509a62d3a04bc00727a203c2003c0ff000e025c2108eb4812f025c04f80fb1d3a026c6cc40fb824603ea04dc0b901360aaa091c0f5008503ee1e583c5024656aa04fc097078e0f2c74184f128dd013e0278028812f007c04b828701f635541e381d303b60f2c1e2809f017206b415d8029009e0afcad58bdb17ba0e2477d8123801659f204bc28701f6001c1e383c50136007c21882bb02463b247528e211b3e03d446d80970fea1ee4a478185227a120c75a4123813635541e381d303b60f2c1e282bf17b62f740918389036600a2091c3cb078a3bec07a967c809f013c6ee40fb81f603fe27887730ec20f2c1e295ab042e59f207dc3211bba001c00f8e211ba63b1207ac00b085903ae27795c8816318f41d795dc81531c7446695e880fb)) (q (ReplayFast.packedGroup 6 0x1faa0ffc14503ea020c23c836e83cf1c3c01141e180160a12073c3050ecd01be03780e683bb56ecb6141d390ba0a9a0e4c39d142503fe98480ff29e6019c06441c7a4be494420e9038807f00fc1e787f50f961fbc4358441081214ec98141b7812608fa0d8c79d042d067eb1796f082db003c02293092c2a22cc0f38443005905460f1825482671d440589208804f04cc31e8027001e0ebc35486ad02da0544147416d8e721cf410a82648267067c099816d004e16d439e863d075e52bc35481b100fe574c05892048363003c005808c833f009c3a083290aad04ce0138741026505b6013819f112500f601e816c81d300f407441a9807a1ed20cfc3132dd904ce19481b482131aa435986a0818b1e443298216816312042418c42804f0ed401380c50369009e3188451004e02c41a683b5003e04cc06283af295e155c4318039033e1d2426f87172a1e176473e8109089e0b6c67a827704f202d4b89419f80725dac28a970305065be2013c0c5026652bc25784510a2a009a099c35b016103fe03494f2818b04dc1da86310266007c07f80b104b652bc06288ad19ea58c423340c58c6e18c4099801f01fe02c412d94af06b600bcb1887fd018904ce09b8b4e81ff03fc0e881d908a209ba07fc0b104b6003ca57801f06b604b409b81330a2a260c31880c599ea119a058c0ff025a04dc099863d018a02c431880911416029a058c3af016208f40f040c58c7a0ebc06286312bb9031631e8091003e0ebca57819f0c620ed443180c5258618f4a57840125be112c06a419fa29a404c904826d143d03fe06283b50369031606283af012218f4228835f012a577405340c581fe003c06280c31241031607f83b502460c04062800f046903fe1da83af295e004400e8863049639f4299834f0c7a0784228812f0c6233d43029712804f264c01380ff224d0646050814928cd025622880948227044c1dc412f81c650aa04ac0790f2e18d409280a111d901461a18252807b00f404a8051025e1f7c1f688c0825f1f7c452819100a206c42e7803d09ee096c2d786f70bfa232409787e70f2212bc25881a8832301440d8803d0b9e13dc13f887280a322a40c887df00a2109446040eb898e03aa028c051012906460db81c7116e00f40c881b10fbe211437d84c709de14420c8c19f1012025401e806d10e65b64194827711a62324445819110e224520e3c03d0fbe071caba88c0838f1f7c04a803d06e235a20dbc327007906c60cf8808833b036c39c819c833f1f7c04a819f00a301440ed803c833f230420b819f1e5a22a20cfc419116d064625c848c813306dc3ad819e812b025446983290079025604a88a9007a16d40e388450362036cac984c70fbd025604c88650a9a152c2d188a5097e064404a9482838f219404c84b9091a21b4447854d0a963eb445240999182112c04c41b18df200f20d4d59310890266460886510a200f4a5e88d3007a232404c956b0361026625780991149067e3ac820a82c3017428a4099813215442a6888d03a500f60e388c10392234c2a8854d0352058404c843310be1eec40f85a7033e12dc01e87df108a23240768e5b116e06141a9416182c221920d4c1a910a107260e381a902c2072440f41d38a9a152c7d641c990ca214446085a70986067a0e3c1a902c2207c2db886510a222942a6854b1b9e216c4378891038e234c2608fac838f55b426684af091621120d4c1a902c2207c43281c7089623020e3c1c9115222942a6854b10aa12f40e3884f10961cac3fb8891055e151c0c888d3065621cc79288c8839318542a6854b039226740a4800b114a09a442a84bd108e212c43588910916151c42281910a4a234c2648c2683931c9445281c78a9a152c42a84bd27dd06a60b0881f119213c4432844b10a206a40d8c0ed116d06a62db854d0a960fec2578dcf114a216c43788910916151c4228191099a234a0cfcdcf10ae520a0b1c00b04d1058640f81610a9a152c2278451110a214446088a5087212f442d88d11122211c2a293071ae21cac469887306560aba0b0ce7d056615442a6844f08de307ca08889282af020c0fa889911361f4c3e08161038e074a097c8c5042d03be00f828481b71d04001826a814718f40b1408fa266453c840914b2286186c7f3405d8c7a18c4665800d09a21bec0ed8511002a1aa402e406580fe008a02ec00d09a218dc00787930ada07340e7805d0c4a112c41788cf14f10176279825f04c208ca006c00d095e18dcab6845100ba0034257863707f604bc03280ef05a901fe05092e32cf9017602e87930896349400684af011e15a425384ef0c7a18dcab683fb08a208ac2838c6701421b2416b84c103fd01763c9844b1a4a0034257808f0ad2129c277822b0a0e319c31b956d0c7a02841fd805d0d92130416b405d8f2618c42258d25001a12bc04784ab0ad2129c277815703ba0af431e86372ada0feca57845101f216f403f805d1fba03bc88c405d80ba03bc834904b0bc2401203fc7930ad2112c692800d095e023c253822b0a0e319c27786372ada16f431e80a107f63f9c03f90ce811f00342578637044901fe00684af0c6e0fec03f9179083e45aa03fc4c11021017602e84a32179017601481910c2100ee12381b0801b003447a86372ada01fa006c01f0f2615b40e886310c7a5a9400680a12cfa) (q (ReplayFast.packedGroup 6 0x4048e68037010e13bc25484c523c6481c99881c309d5021e01c901323de107c90485b1201d021600f87f3006e00e4809914d010a482c263868100da16ec7c592090dee571c30286b9002a01dc1078a78810b45343f98039006e0f3c53081c30e062834394900e806f007c01c8087006e482c26884af010a29841024085810e00dc90584d1010a040a01bc087007200dc00f914d01b2134c87283cf04b629840e187031419036600f803700725c4c01c914d23c6236c06c81c2806f480c33980870fde21ac01b84d321ca481c6ac817e806f1fd44268087095e00e480991e3006e169c1f94087a4060584905801f229a16a40bb90e5010e1fbc3f9886b115603c2043c17721ca007c8a68161241600e41e7825b14c2070c3818a0d010d05de01c9013003e45340bb92091f1605dc904803920261fbcb88886b2406058418891cd240e0ae40c6817f889647ea0bbc01f02c2480c90593d123c612dc49e40d98b5a03620b0c16124060ca487284b5240d058601c8161003e070c0c38a6082c3058487294bd00d9058690186fb02ee478c0bf920900ee058446a417f82ee478c2de914d0626473433d803920263e2c2d287ef2d8221ac0c9844d240e35648fd417787e201b601c9713010a403a01cc17f0072081401c91e300da439425784c324161bec288806d21ca3cb401c91e309722714901403980da55d402f80390b6e568a01cc17f00da024413e95750072481a036c047011605dc048806d042608548a68047003a04ec013920704b6478c3f391f7096212f400592030422482a10ac2810b7a47da109c06d012212bc26991e304260a048fb42138122096c4bf4205a3c6007c4bf419d84461fcc4559569061a47320c9d093031e0c8c8ec41039e5a403a043d2032416007c8f18f2d010e478c25c8990810f040c809808708b9042639e87390c6e1894007950b021259f4354859d06ca084c22591f682131d0439e800f07ba0744084847082831bec26886a48247010c00f85ad0282074c79685cb0b9a5d942e78251033a3e742858597024606842d4825b06ae009c807967d051200a410f94dd076e03e43fa8cf5062258c442684af1ae2496c0c9910483bb11f4b7841d3ae2e0d6ca4941c782520a5453041bd8b5a008a0d4c47d206d061e2e880768267018c09941318b16160c0114123838e5bd2051c1f90f0a159444c887927f21f4c3609425083e458a000c00b00020094268909680034274000909704b64f44262906f212a426401f827f210100062d885bd14160fec840906f1f7a020c0004025804a017428a80a2800342742d4825b079e04c43f787f521161fe43e5884d024655ec0008103212a06a42d881870046174484241a99ae2423a0c3c00b04b616c401185bf04820cd4ac5800d0736090a098c5a9020255ec091c4c1213100ee02284748073480c905914d007e4392011c603001617f2006c0230c6a0032011c00d00721812006c4510b62008c30285fd00765d941fb8055001a145412e402388a2002c0a4806327a2008a01dc4511e5a00ec9e88e6e8077002cb4085b10bfa1744228829b094a173c01d895f001e1a6496b8a130262239c0914131a5ae284c67a80b280774b5c01c803b0262284c1ab8123acfa09ca01cc357007100ee01d895f02620c0c091412586aa11aa04ec70302920272069c859201502763298124810b173c03bc36d001613da031c06306b201dc1778a7d00ee2e14031834b07d62dca03bc06311ce01dc53e80d316e6050c5c08085013a2e1a042c077040a018a03bc063010a0e4c031808500ee4d1462183591892034c18b8bf881a70d2c031407780c625ac031835900ee2a7c54d834b062e2a3203bc0630f3e0d64050807705c20e4c5f58a230cde17449d2407780c61e7c05082e1010201dc5f3834b17b20b9c2ef866e80ef018c1ac80d300c61e7c050866f00ee4e92069c06301221e7c1ac80a1037a19bc00f97ad03850216031808500525a4c03180850052034c1ac8c49069658ec54e8bf90f42020436181432dca310a069c02718960d6462486910d2e30ac09b834b2c760e9c54e8bf90f42048c040814318860bd4116408580c60d6410b80d3153e2a3c54d96790f0a06a454984e911322254429888115362a7c42c8085062e17bc0c383fd151a2a5c9bd8e1b2d7a121c54c85352bb106a610a89d481a7077410b80d3030a0b84a6c86310cad034e0ee821701a60b84031879f014219bc1a5806306b202841fa97bd03525efc5f3880b17b106a62e881d30721034e03181ef06b23024612808101a605a41df96c90351085e473806283bb077454e421587fa02120eec1ef180e05a403196110102536461180d3180e0efc0ee81a983523b8a0eec143032b0d2c5fc40a5812227ea03bc19507e9018ead58063032a07741fa80630b161604aee95ab001e0284b44879d02921744109930b0cc61f241bd87c31cc5018e05281dd2bba56ac00780a1274a0eec33783f50122542c4ec94d929ba11bc1cc80770896113c0a9806313f60c24277892f003e0ca402c843f06d21a0a052d5dd014202920eec1dd042a57720eed5ab2bba18c4050812507760a84048835f003e5a544d081dc842b028405295ab0c4616b405093a504d24e842e686df2616198c0ef837b2e1905c60b8930a8417239c67a41c7838e108c50e4207828a) (ReplayFast.packedGroup 6 0x3c207bc899112e1f4c3ee815d03820662075cbcf01d65f2c2818a8700ee2f140a28083123d03c66f08bce81d72ef457c8a8711ce2ea4318870917ad033e03b80cd97a629c42418004807b03ac0788091074e00f419083a500c6020c7e7403d81d603c404881cb0696007c19183a50726018c08e811b023e00f40418bd320363f9c24185e5033900f603180910bd225d44bc80e117322e7c6ad8fe702d2088c01e87ef019e03343d240f1950a17a454340eb812218140759019074a018a075c3a510b103860418a8481bb51841c794b10e5903661d88a12819705d417f92d0818b1b2c4bb406daeca20cc085406b8c2e543415140558142005c4af810d076d014e9a39340808f33d40024017802e015427840178272005a01cc0392cf9005e0438063002e004c0088119069a24841ad8029008e177c0058a4b01b201ac05995e925e6062a023c06306b6004400b801312420c8404380a100a6011c0268119050a08c4062866f00da1e443ce88a2818b018c1ad834d010e0314525406d84f600a4031835b069a028433787910f3a24dc4f7892900da1a1cae88bfc818b01ac04380170026004408c892101b209ec3fd408786ae018a03bc63500c5016624081572a7d00ee062803b153e31140318c4d069a06fc5fd403b80c601dc0058661057a02841ab834d003e19bc0fe877900760e1c0438059153657f4548408797ee57f45f8405980c6096c05d8c3f182a0bcc07596912ae2205201dc07700c60d3401d92f1046201640438bf68137113c237405980c60d3403b803b25e208c413b8247048a0284971800b0cde1e443ac801f06ae003c06e809b01965a4414f8bf1101a00a45bd906d0b3a0c0c4a180e107f20cb4490805881c302e4a3940dd80c609dc118807700160d34546806d08a2113c05a403b80ee0284031800b0cde1e443ac835703fa0d3400780e101ba00ec0ec8231046e0e0c0658a9b15222a345509677101a1db42ab80288197026c0658bf7124a3052065d69117e22fbc1c5960a813725bc623403b80ee0284031800b0cde1e4400f834d03c201ec04d803b17fa5454550403b80ee026c031801f03c201ec07081df03a2032c050800b0cde1e443ac835703fa0d34078803b2c2e545444d8bf10f820e3c1c580f700522fbc05c869480771d6448b892b0d2a00ec83640f180ee026c031801f03c2096c0198561127d03aea8a960b17e1026e031834d17ee026c54d40c580c6031403bc06306ae00e603180390166099c031834d003e07f406c806b00ee0e1c05d8c17090a5a143259605113208c403d816680ef01dc49d823129ba100206cd5ff153902ce3c38783182d026e03183570142000c00f800b0cde1e743c887ab25e2026c4aa8556813730544ac806280db0d6c462800b0cde1e740368087ad1e2a6a036c35b118a002c33787910f3a007c1ab806d12ca01de2ac893a80db0d5c1ad88c5001619bc3c8879d03fa284c036807b12e259da036c35b118a002c337879d0eb20834734406b97e20bc45fc403986b6292a01bc77b2d0e1cc2019c033089606a2019c0370c6a114402580031e5a00cc01c8cf50ad615a481b809109da4c2416081cd0eb61d7403585dd02f2258c113845f276100e691e8033806612bc228844b09a613142e980372aea18d41058020806f11442db80330072134c0368f2d00ee00dc67a88e70a060174a328833206e01ac144882280ef01b47968451006600e42698077006e5a2407d407781425cf4411803680db00e4aba85b700da19441e1406d889613b42354039889606a403680391e5a16dc4738ccb10665ebc2768289139d01b601c8cf52479017e0318004807300e4228825c807348f4be5844b1b262d641fa4037836a02ca019c04b0f59008e2d78022800b00149024025a7a2403a002c01f000a482c036800524161bec01b84c7006601dc005978b0049001601b809b098a026c8a680d9010e481c02f90e5098200e4002901281b3026c903805f21ca13048a68033006e00e48098729050a0016bc580048137017c8729207098200cc12d899080bf017c01b84c900ee16f404d4077806600dc01c82850e52021a02fd3d1006e132401c87030a2213bc8074033806e00cc25780d901e201dc07593d100bd03ae01b8033095e03640758039201d01de37b807703d629e4107860481e300dc01984af01b20054087957f2ee103ae2e784ef2af2102c00e93710b0a1a2440d83550451036601980d9010e017c01c803701d600540ed971281b300e406c80552e1d0366194920b241203648a685a50072298401b810f006612bc8098321062204ec8ec91cd004e3e2c33a87f31156021c27780f102221a6a078c4af0db61a5c287934511c5036601b80390f8e5c3a043d209007223fa019c037010e026c3e380870072298401990e5010e026c02a80370992043c1948321027647640138111177d026e01c9712810f00e401990e527a200dc381900f10364dd2042c5cf037900ce01c9013010600e48098033006e021437881270202473404392092e26107c2628a7f23dd021e04380370072404c01980850de2007c0938101239a1a3410c80fd01360364541868d0432070c2e88343061a1674185936b053e0cba06cc03700721314807409b8b9e13bcba8859d095a14bc222809a810f00e48098033010a1bc400f914d024e)))) (q (q (ReplayFast.packedGroup 6 0x140c5e5903b0a762bda039ca8511ea1ffc029406b8b1e016e0c28063074601f2015c05b00e62bdc015806a80e7016c031806f818e0362015c0630c7a00aa035c8e70b1e016e04880e1202d00ae4738ba717aa0e3c3c081ef00562f2c0dc80b900b500ae04c8e2517862ecc01580e507fe47d40768091208100ae7128bb301322f0c0158a8480b702442ff405986b2014c5f0834b1731011631e8b82805300a4afd402d89060132014c05b152900968fb8e67106a00a40128043014100960128e672612024400782c1005a01140174029804a542c0078e670da60244bd788c5117a0eec32792f105824c2401685150a260754022877c804b1b4c7338091020a00940d885130a2a22f4bd7802f033e125c37440259cce0244021860a8047018c04880d2801b0524381808500163cb4031800d08a2403a006c703010a002c0318f2d001a00a442c900b1f7a063c0128fce801b002c0318149000a51ac1fa8f2d0e065264011801f0a2a0d7c2898859026e054c18d8fe71f9e509c1f0800d203658e48064023813a002c031800500464f94506950b25e20fd40e894708047027479680850016018c80740018002008c37c80850205008e1918313003e00041948022808304c406d899c8047486c8f591df23a643b436e80408003016400080230df6485a011c45100b20004a5e9405004618f401380288047112c8ff94bd21da114484d85b50d5e018490840018b6a1be4796832700465eb406d844b297a11442c688d50d5e0c4c7db8141064612bc0a48677011e071412d8001134a0d1202cd21b0df202148fa80051e5a080202bc4ed2d7d000e0018a4880ab17340de404d80aa2a740268c4303f2015c61a80590146109c20d851a80b3013462180550f0a015c61a8a9d03f21c9c97c841d031101566248359182e015c61a8a9d009a310c0a293f706b62e0a026c057186a2a740a2805500b200a402696a5182e07fc98a8c231892389447a8c3d185605ac08f853901ae025a02cca9d00ae30d402a862718924c543738c16809b312c54e8057186a015401488e7182e0cfc98a8c49009a30f47128058809b1e0402a8a9d03da0f5441d88bb108220dc3f0883d10f2015c61a816b0a761bcc026932103361a4461584870232200202cc1ff1845015e54e80571886016402b8c43016201ac5c1899700e501ae02b8c4300aa0cc41ae8c1680af015c03587a1037652bc03785071856312c62486970ef607d40418805032901be2b7806b80ae01ac281903a80d7305c0fb8057295e312c02a8c2b00d6312434b8a171b2e1b0c5fc834d0ea1015e01481ed00ae312c0378c17067e01d43848c2a80eb02cc621808100e902ce2a080bc8103015419b4075813230f2037c06f00ae312c014834b06b22fe46248be12a3e30aa037c057189600a4621877f06b231241a088990fa6209c463834b06ae2fe45c195290d8619fc56040578052015c037807386b2305a037c06b188601cc615806f187a14d405e407380aa28a2035c50706b620d45c180550102405202bc0591886015c61585031995015e02c8c43189200a402a811f00d62fe40c587d3107a015cb528c1680d701646218793189201ac01481ed00aa01d41a58c17016644f41ea883d0fa601ca03ac7172d3e5a74470815902fa5c12039c029023e057c1a68b8280b3242402a805880d700a402a86d70d962fe4624806b182e015c41e87d3294901ae36b8bf90d961d8c01483a92c7e050c48495e707a630aa02ac055069a018a02ac06306b601d46218073295e00a40619345182e07c45fc8c4901761c5c54e8143018a30ac08f8b7d0ff61f3c3eb8231104a232cb4c817b05ea0154035837e818b1ad42c340bb80ea310c03994af01864d1460b913d0175030e031965f070e02ee5fc806306b6007c3638c4880e702ec0438c1700c62a740fb8bf902860d6c6248c4b0f0201d4621808312c2030cb19880505ea30d41c380730d2e41b40dd8c2a81772fe40318a9d06b6312400f8087182e0cfc05d40c3982e1e1cb3e92f50ffe06b40688c2280eb01d40438c1680eb156c03a40bd8ab601d46f04071a9b601c408380bc80eb0f3401c4073879a44f460380270716312a037c5050189013608b874d040d00c602680310a2200c4380804d034e15b4286404d818e024a018c0c7012606ac026800301e204b40188073018e03fc0d5934501d60c9400181a3034e01340a3821d130601d403782dd050a5e2c807407383564d1428383110006068c0d3835f120e054c039821d124100c60d5804d034603ac00181a70a2a1c049e180c3029e051c04a8031008e038c49040f18186053a075c04d0356000c0d181a70186053c4aa8146805b00b4122895e81970e6c065403f896600fa067c59b047102662818098819b2c6426f40078c4a001a064c0030215019ea79806700d2006c27880c880a72e140298bcf2e9203340298bcf019e51ac57c40cf975203ec5eb838f030a03ac029cb8501e22be407d8bd700a62e8431a88ef17a5014e078855b01f62b6c0678b9500a618d45e940cf81f62f5c078855b15b62be4a3b829317520e3c9f48bb508f6033ca0140f78f1a4e6c4508843023e14fc0f994a103f603b407b40fb8c7a2e12078cb8509020014078802717ae29c41a58a87037e2e6a078c0c7087a2ea40138bd700ee03642ad8bbd0a7a) (ReplayFast.packedGroup 6 0x16e4013803d0126019c4fd403d808623d400b9765037a00bc004403791ea010c00b9765037a389404c8036804f23d402180172eca06f426f8503004e389401bc40b0049009e26f850314ad008e9849501005d005e02e800d0042005c121873b295e1e4c004802f003e05b4acc8ccb050a140c0f182de802f003401082570b0e1c4402e80170012048c017401780ba52bc5138ccb01260332006c3570013002431e800d0012018c02e804101a900260048023002e018c00687990122009c37782630b6e029a013c5690019008e004800d004e1bec7d84009802e003401b85b50046010c22586af007a1344189851111ce241c1af80091c3500f601b85b5002e008c02186af0c0a0244006856f06be0c4c97f85690ad61d6c0e78349298a40fa013c017004e003201bc017001a008c013c8e70041008e03180170c0a0a2a00bc635001a51ac31686310f3a003c4739471039a005c0b782a1279e01440f181510036541c1c2870f0045005e00688e70c6a51ac31880170772008e0d28022802f0034a3881d125e2073c0e6879d2f96239c31686230c6a003c00b87030a12025404680e70522541a00bc8f306bd003602a80370086005c026803d00aa00dc021800d008a007c1048de9002e09342d5844b001218f45308005004217fc4f5814b016e131402c401780aa00f401b80431bd2011400f800d14c2005c00282090c7a112c013806b0012012201ec091001a015400f8045226e00f40028063049a0824021863d089616ac02989eb009a17fc0a584c50c02420c02c9075007e42d202cc0ed208e413c0308fd680a718f402a8043049a005c00685e70d22134437d87a300a6093c3208c86807b003402a801f008a44dc01e805b08a200dc31e801700b201ac0138049804252f419182bb0b3206d4024405b801a13c402f403d80aa00340229137002e0ff4038805b13f601bc31e845100aa011401382d100420ac414994bd007a243a038c045001a44dc4fd844b00aa005c237806f800a01ae01388fa80b7018c5c08b790f12199a02ac00d00a901660068004808b0034022805580ee0012022c037038a577c010403780be003601b800d00b20fd2006c00d00b202b40948a10806f0164006844b00c60352006c0590b5a003467a81a1006e112c022400d80c6003c3118165029205bc03c8163001a01542898515297205c41bc804108a2112c0a696be80b309342788635089633d40d980ad006e04a2026c4d12bd5011605284f100c60106020831d03425ae2020c09102ca403a01ec1b5130100de18e8124804f0d64013879f029219bc3288635032200142b783f4804f15bc013863d010e00ae0588004804f00dc278802709e215bc0154037807a11442db803713d60eac509956c807b00dc278844b041215bc1ab80910c0a007c0e381b3007a48f495090b702564a7a01bc56f004e00ae1ab8132804f05244ce83d70c26065c09840018bbe000413c86f90b5e002c191832906ae009c04f84a50082036c042845108961abc2358141140a00ac060891b005100ae67a89b8804f010c37c8040802f013402d8027150a00ac5dd801715ee01640378b9900e2014c34b86c308b601145e68bcb00d61c2c01b4071950a01bc5cc814300b20d645d38027150a1e04070944880df0164013802b177601bc5e6853d069657dc5d3406f80b2005c57b805b00de2e7c035802706962e9c54281f500562eec472883b1176190c1a7805280d7009c0158bbb0a6e20fc5e54059802e2bdc013802b177601645d3838b173e01ac06581810b1e2f2c29b8abb1bc22f32037c01715762bda035ca851732050c02c8027174e0e2c5cf8781002e2bdc02d802b29fa5e7c3e7858f05ca209443a80ab28f20a4ca1680710e42077c16887630a022f0a02cc01715ee009c54281f500562eec1ac805306962e64b119783179901160138a8503ea00ac5dd87552c4604640908bcc802f009c542802b1776005c1c78059174d005e0158bbb150a005c473855f1799005e02d8a8500562eec08f80f3030a009c5d38045173e005c06e816b026a2f2a00bc58f002e59240554045804e2a140158bbb008a2e9a02dc027150a00ac5dd804d074a0ec41cd8ba715ee2e7c022c781023e150c09f402797aa009c1d98b82804f01ac5d38bd5004e2bdc542802b1776011407b8bcc808b2f540138af700562eec037806b174e2a1408f834f1732050c03980630b1e011402d80e9173d01ce5ea806f0d5a009c57b802b1776095c5e585390f1e01cc38b874280e701ac5d38a8500562eec5ea802715ee047c0fa8b9f2e5a0ef49d6406f80d62f54542802b17762e9c0138af700a61e1c08f806f17aa18f4031406f81c215da035c35900a62f540138af700562eec4738bcd150a1e1407094a0808b0e8c2c7402b950a00ac5e6804517aa01ac2c48899118e1f4c037807300a61dfc3978b9f06960e4c5cc86c31056062c0f286e080df01ac0228bd500562b345e6406b80de01aa039c07306b22e9a039c02b036601ac039806f80de2bda039c04517aa00ac4068bcc80d7017c0d9802b80561e4c0358bc30a0615a2035c02b01c2024454294af15ee5a9403580530a1218f4031901480d72e9c98a806b059900ae0158bd511ce23d45d38053150a01d45e18073176638945e5853b15ee04dc5028063262901d65ea802b0132)) (q (ReplayFast.packedGroup 5 0x84003401580120a0c017844f03b9001e001800d007200aa001c003000e082402194bd156a000c00485b50002001c10480430c7a239c225832306260d341ad82270c520aec00a85690ada0504aba81db039a086c667801308be0b2a00ac6af044e52f4348800f0eb200540028115030602a41c081cd03ae15acaba84d10a2209d441740158ef2089c00a947d08de005c3828aad0112060c16c82f107d62c8a00bc033082a166200ac04f15462c940148aa5100a0b8c61f4007800e017400194af0d520024000813d064e008c14240078012000c00085b50c7e268cbb2859306b6185435c8007002a40ec2819763004900562da80092eca20cc191831301920d5c00081a500465c22003c0030b6a00241ad85930d720ca419183571066114426886cd00c9000e00480030b6e017422588e70bce05cc00f863f13465d9400b83fb25ae00440138007002a08ec7d840158262144481f40078012000c228805d0896239c2f3801f0b6e18fc4199765002e2d3c1fd92d7002205cc4d18593002a0074013835102620a141a682590032076438780070b31009e208840f06a211bc0988274803b189c81d942328423e5c0d785110eb612ac96f9450802f000c02e85b711ce179c4198451002e40ec26981af0039005e001805d0b6e239c2f3883302e6005c38781d9003b01fc0168004802f002400185b700ba239c2f3863f11ea04c400f8451000e00cc1428599298a140c4874007906618fc00781a500da522c18881d900c9000e0048357002e00c4a578637006e332caa481d1008603e40048003007a1e4c3928027001e0d6c00f8511006a00740ad93e9000e00bc14295992b4d00d600f800904b603d40918025006a15542c884ef08821f9c92b4003aa92074466594af0f2636d419081b706b6000c12b851102b613e201ec04300fe49da01bc031295e010c0048283004500c600b804300125d941ad801f03a600bc227803d2076508c01885110eb61d64a108037058205b430e819e806f0024021976503a600dc00f8285267e009201ec00900865d940e9802f006e56642078024806f010cbb281d3006e508c3ae801f001200bc227812f2de211bc13a846a806f010cbb281d3003e00240118025005e026c13a402380460022013c34d001100762d68271010a12943c98298802f009c190802711ea010c00b9765037a164c47384df0a0600f40b6844f007e15b43ac80372842033400e82de806f00dc1dc403f839e07441018113006f289ca0880cc804f00dc00f8026806f23d400b8043007e18fc30a84530b265d9409b8093299600dcacc82cf088e103c19d403f91ea010c00b9765037a) (q (ReplayFast.packedGroup 4 0x1c311946b089618d40e4807b04ee06a4bdf83f506ce0012006c001001202bc81b800300020024057800706b651ac1fb85151cdd001e0008009003e078405785b7001622f41ad800325ae51ac2258137035e3e5c63e933f2d7e40fa001c0010c6a000431880090002000c05780010012007c26b81e1089e000c0058007069a02d2003c00100060024005970e80070004004800b117a0a8400785b708a2007c001879d03620eec046822f0142239c2b68569039a16ac0f395cb0546004c00d930925ae076c0f084c5257e1a3a001c44b0b6e0004004800b117a0d6c001827707f6012c0d4808b09da01a43748057019e13641fa929e800700043118009069a0d5c1ad844b003e078400382f906ae0d34001400787de2d64001c3f5000a00ecb59808306cd00060038017001a52f422885b5001e000c004825b000218f42de95eb08960d6c55a83232b26235448d844903d245cc86184572525000600b800d0996134425794bd08a20024000800f0006007c19186ab0896055467a80df12c500360068003008600e400c8015008d006600c80430012005c000802f0006003401c8009000a011c00b85b5003a113c010976513460d3405f40218006003401c8047002e04f408486a70d0257ac14b401d813633d200cc009002e00040774017801a) (ReplayFast.packedGroup 2 0x3000200240058005000e0092002c00300120004057809b001a00241ad800100160eec1fa800480071144001400580760012006c6350001001e00480010016007c0018e5304e9000e001800900020d6c1ab834d015e16dc006801125ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35079 : (runProg 6 (evenMask 217) (s35079,get4 s35079 0) p35079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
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
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h8 h22 h36 h44 h72 h76 h88 h90 h92 h100 h102 h104 h110 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35079 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z6779 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z787 79),Z4524,(R Z7545 u88 88),(R u79 Z787 79)⟩,⟨(R u36 Z1771 36),(R Z5355 u22 22),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2696 u100 100),Z6147,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u8 Z158 8),Z3733,(R Z6903 u88 88),(R u8 Z158 8)⟩,⟨Z1012,(R Z4926 u76 76),(R Z7783 u110 110),Z1012⟩,⟨(R u36 (R u8 Z2048 8) 36),Z5635,(R u36 (R u8 Z2048 8) 36),(R u36 (R u8 Z2048 8) 36)⟩,⟨(R u113 Z2946 113),Z6292,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4058 u22 22) u76 76),Z7125,(R u1 Z414 1)⟩,⟨(R u90 Z1264 90),(R Z5076 u22 22),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2241,Z5838,Z2241,Z2241⟩,⟨(R u92 Z3116 92),Z6535,(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z660 79),Z4250,(R Z7307 u88 88),(R u79 Z660 79)⟩,⟨Z1496,(R Z5204 u22 22),Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R Z6011 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z6655 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3560,Z6830,(R u65 Z27 65)⟩,⟨(R Z887 u22 22),Z4552,(R Z7590 u104 104),(R Z887 u22 22)⟩,⟨(R u36 Z1830 36),(R Z5393 u22 22),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 Z2781 118),(R Z6178 u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u1 Z212 1),Z3764,Z6982,(R u1 Z212 1)⟩,⟨Z1070,(R (R Z4951 u22 22) u76 76),(R (R Z7824 u44 44) u104 104),Z1070⟩,⟨Z2122,Z5698,Z2122,Z2122⟩,⟨Z2992,(R Z6350 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z474,(R Z4114 u76 76),(R Z7159 u110 110),Z474⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5115,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2319,Z5864,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6558,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,(R Z4303 u22 22),(R Z7373 u110 110),Z697⟩,⟨Z1534,Z5256,Z1534,Z1534⟩,⟨(R u49 Z2543 49),(R Z6048 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),(R Z6687 u44 44),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z6852 u110 110),(R u1 Z44 1)⟩,⟨Z941,Z4694,(R Z7715 u104 104),Z941⟩,⟨(R u102 Z1905 102),(R Z5411 u22 22),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,Z6212,Z2806,Z2806⟩⟩,⟨⟨Z281,Z3854,Z7026,Z281⟩,⟨Z1135,(R Z5030 u76 76),Z1135,Z1135⟩,⟨Z2155,Z5738,Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R (R Z6383 u44 44) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4160,(R Z7198 u110 110),(R u15 Z517 15)⟩,⟨(R Z1366 u28 28),Z5165,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2364,Z5931,Z2364,Z2364⟩,⟨(R u118 Z3221 118),Z6590,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z731 15),Z4356,(R Z7448 u44 44),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5298,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6083 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,Z6721,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R (R Z6874 u44 44) u110 110),(R u1 Z100 1)⟩,⟨Z974,Z4726,(R Z7754 u44 44),Z974⟩,⟨Z2002,Z5485,Z2002,Z2002⟩,⟨Z2859,Z6252,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R Z7086 u88 88),(R u79 Z343 79)⟩,⟨(R u8 Z1188 8),(R Z5052 u76 76),(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨Z2189,Z5822,Z2189,Z2189⟩,⟨(R (R Z3094 u28 28) u44 44),Z6440,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4196,(R Z7250 u104 104),(R (R Z590 u28 28) u44 44)⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨(R Z2477 u44 44),Z5980,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),Z6627,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4464,(R Z7522 u88 88),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5320 u22 22),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2655 36),(R Z6116 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3456,Z6747,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R Z6793 u88 88),(R u1 Z9 1)⟩,⟨Z811,Z4532,(R (R Z7549 u88 88) u104 104),Z811⟩,⟨Z1811,(R Z5361 u22 22),Z1811,Z1811⟩,⟨Z2700,(R Z6152 u44 44),Z2700,Z2700⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3739,Z6943,(R (R Z188 u72 72) u76 76)⟩,⟨Z1037,(R Z4936 u76 76),(R Z7793 u110 110),Z1037⟩,⟨Z2084,Z5651,Z2084,Z2084⟩,⟨(R u113 Z2955 113),Z6311,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4072 u76 76),(R Z7132 u44 44),(R u65 Z434 65)⟩,⟨Z1274,(R Z5082 u22 22),Z1274,Z1274⟩,⟨Z2280,Z5845,Z2280,Z2280⟩,⟨(R u63 Z3126 63),Z6540,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z678,(R Z4266 u22 22),(R (R Z7315 u44 44) u88 88),Z678⟩,⟨Z1503,Z5209,Z1503,Z1503⟩,⟨(R u113 Z2529 113),Z6019,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),Z6663,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,Z6836,(R u65 Z31 65)⟩,⟨Z902,Z4636,(R Z7690 u104 104),Z902⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z5399 u22 22),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6190,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R Z6994 u104 104),(R u65 Z226 65)⟩,⟨Z1075,(R Z4991 u76 76),(R Z7831 u104 104),Z1075⟩,⟨Z2133,Z5704,Z2133,Z2133⟩,⟨(R u90 Z2998 90),(R Z6362 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R Z484 u26 26),Z4122,(R Z7164 u44 44),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5127,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R Z2343 u110 110),Z5868,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3184,Z6567,Z3184,Z3184⟩⟩,⟨⟨Z711,(R Z4310 u22 22),Z7396,Z711⟩,⟨(R u90 Z1539 90),Z5266,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2550 49),Z6062,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R Z6692 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z6858 u44 44),(R u65 Z64 65)⟩,⟨Z953,Z4701,(R Z7734 u104 104),Z953⟩,⟨Z1923,(R Z5415 u22 22),Z1923,Z1923⟩,⟨(R u63 Z2824 63),(R Z6220 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z294 u72 72),Z3861,Z7035,(R Z294 u72 72)⟩,⟨Z1145,(R Z5034 u76 76),Z1145,Z1145⟩,⟨Z2166,Z5744,Z2166,Z2166⟩,⟨(R u127 Z3049 127),(R Z6390 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4168,(R Z7206 u88 88),(R u15 Z531 15)⟩,⟨Z1393,Z5169,Z1393,Z1393⟩,⟨Z2401,Z5955,Z2401,Z2401⟩,⟨(R u63 Z3234 63),Z6600,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4364,(R Z7491 u88 88),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5303,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6088 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z6727 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R Z6880 u110 110),(R u65 Z116 65)⟩,⟨Z982,(R Z4904 u76 76),(R (R Z7759 u44 44) u110 110),Z982⟩,⟨Z2022,Z5499,Z2022,Z2022⟩,⟨Z2884,Z6264,Z2884,Z2884⟩⟩,⟨⟨(R u8 Z356 8),Z3885,(R (R Z7090 u44 44) u88 88),(R u8 Z356 8)⟩,⟨(R u8 Z1192 8),(R Z5056 u76 76),(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R Z2211 u44 44),Z5826,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3099,Z6496,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z4210,Z7262,(R u15 Z621 15)⟩,⟨Z1464,Z5189,Z1464,Z1464⟩,⟨(R (R Z2501 u104 104) u110 110),Z5991,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3256 127),(R Z6632 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4472,(R (R Z7527 u88 88) u110 110),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5324 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2664 36),Z6128,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3463,Z6754,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R Z6798 u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4540,(R Z7554 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),(R Z5367 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6159,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3746,(R Z6950 u88 88),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R Z1048 u22 22),(R (R Z4941 u22 22) u76 76),(R Z7800 u104 104),(R Z1048 u22 22)⟩,⟨Z2108,Z5660,Z2108,Z2108⟩,⟨Z2965,(R Z6322 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R Z4080 u76 76),(R Z7138 u104 104),(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5086 u22 22),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5853,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3151 127),Z6546,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,(R Z4288 u22 22),Z7321,Z689⟩,⟨(R (R Z1525 u22 22) u26 26),Z5218,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2533 113),Z6030,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),Z6672,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,Z6842,(R u1 Z36 1)⟩,⟨Z917,Z4648,(R Z7698 u104 104),Z917⟩,⟨Z1886,(R Z5403 u22 22),Z1886,Z1886⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6198,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R Z7012 u110 110),(R u65 Z237 65)⟩,⟨(R u118 Z1111 118),(R Z5004 u76 76),(R Z7839 u110 110),(R u118 Z1111 118)⟩,⟨Z2141,Z5726,Z2141,Z2141⟩,⟨(R u90 Z3007 90),(R Z6368 u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u90 Z495 90),Z4132,Z7171,(R u90 Z495 90)⟩,⟨(R u90 Z1334 90),Z5136,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2349,Z5872,Z2349,Z2349⟩,⟨Z3200,(R Z6575 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z720 u110 110),Z4326,(R (R Z7404 u88 88) u104 104),(R Z720 u110 110)⟩,⟨(R u90 Z1543 90),Z5288,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2570 113),Z6068,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,Z6707,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R (R Z6864 u44 44) u104 104),(R u65 Z68 65)⟩,⟨Z964,Z4708,Z7740,Z964⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5440,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u127 Z2840 127),Z6230,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3868,Z7052,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1168,(R Z5039 u76 76),Z1168,Z1168⟩,⟨Z2176,Z5750,Z2176,Z2176⟩,⟨(R u127 Z3057 127),Z6412,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4176,(R (R Z7210 u44 44) u88 88),(R u79 Z556 79)⟩,⟨(R u92 Z1425 92),Z5174,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5962,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),Z6607,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4426,(R (R Z7496 u44 44) u88 88),(R u79 Z744 79)⟩,⟨(R Z1628 u28 28),Z5309,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u113 Z2624 113),Z6099,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,Z6737,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,Z6890,(R u65 Z127 65)⟩,⟨(R u92 Z998 92),(R Z4913 u76 76),(R Z7765 u110 110),(R u92 Z998 92)⟩,⟨(R Z2028 u104 104),Z5507,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z6270,Z2912,Z2912⟩⟩,⟨⟨(R u8 Z367 8),Z3922,Z7104,(R u8 Z367 8)⟩,⟨(R u8 Z1202 8),Z5065,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2218,Z5830,Z2218,Z2218⟩,⟨Z3108,(R Z6507 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z645 79),Z4236,(R Z7275 u104 104),(R u79 Z645 79)⟩,⟨Z1471,(R Z5193 u22 22),Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z5998,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R Z6639 u104 104) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4494,(R Z7533 u88 88),(R u15 Z761 15)⟩,⟨Z1712,(R Z5341 u22 22),Z1712,Z1712⟩,⟨Z2669,Z6135,Z2669,Z2669⟩,⟨Z3489,(R Z6760 u110 110),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,(R Z6803 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4544,(R (R Z7560 u44 44) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1822 36),(R Z5371 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2739 113),Z6168,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R (R Z6955 u88 88) u110 110),(R u1 Z201 1)⟩,⟨Z1057,(R (R Z4947 u22 22) u76 76),(R (R Z7819 u104 104) u110 110),Z1057⟩,⟨Z2113,Z5684,Z2113,Z2113⟩,⟨Z2982,(R Z6332 u44 44),Z2982,Z2982⟩⟩,⟨⟨Z459,(R Z4106 u76 76),(R (R Z7154 u104 104) u110 110),Z459⟩,⟨(R u90 Z1322 90),Z5095,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2300,Z5857,Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z6552 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,(R Z4298 u22 22),(R Z7346 u104 104),Z693⟩,⟨Z1530,Z5244,Z1530,Z1530⟩,⟨(R u113 Z2537 113),Z6038,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),(R Z6678 u44 44),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z6847,(R u1 Z40 1)⟩,⟨Z937,Z4680,(R Z7705 u104 104),Z937⟩,⟨Z1897,(R Z5407 u22 22),Z1897,Z1897⟩,⟨(R u118 Z2797 118),(R Z6206 u104 104),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z247,Z3842,(R (R Z7018 u104 104) u110 110),Z247⟩,⟨(R u118 Z1122 118),(R Z5009 u76 76),(R Z7847 u44 44),(R u118 Z1122 118)⟩,⟨Z2145,Z5733,Z2145,Z2145⟩,⟨Z3012,(R (R Z6376 u88 88) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u90 Z505 90),Z4144,(R Z7183 u44 44),(R u90 Z505 90)⟩,⟨Z1356,Z5144,Z1356,Z1356⟩,⟨Z2355,(R Z5899 u88 88),Z2355,Z2355⟩,⟨(R u118 Z3208 118),(R Z6584 u44 44),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z726 15),Z4342,(R Z7408 u88 88),(R u15 Z726 15)⟩,⟨Z1550,Z5294,Z1550,Z1550⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6075 u104 104),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3378,Z6715,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z87,Z3665,(R Z6869 u44 44),Z87⟩,⟨Z969,Z4716,(R (R Z7749 u44 44) u104 104),Z969⟩,⟨Z1983,Z5460,Z1983,Z1983⟩,⟨(R u127 Z2849 127),(R Z6238 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3876,Z7079,(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),(R Z5047 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2183 u110 110),Z5818,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3068,(R Z6431 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R Z586 u28 28),Z4186,Z7238,(R Z586 u28 28)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5179,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5970,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6612 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4452,(R (R Z7515 u88 88) u104 104),(R u79 Z748 79)⟩,⟨(R u92 Z1645 92),(R Z5314 u22 22),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2635 113),Z6110,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,Z6742,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3719,(R Z6896 u44 44),Z139⟩,⟨(R u92 Z1005 92),(R Z4919 u76 76),(R (R Z7777 u44 44) u104 104),(R u92 Z1005 92)⟩,⟨(R u36 (R u8 Z2037 8) 36),Z5606,(R u36 (R u8 Z2037 8) 36),(R u36 (R u8 Z2037 8) 36)⟩,⟨(R u49 Z2930 49),(R Z6278 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u8 Z377 8),(R Z4050 u76 76),(R Z7121 u104 104),(R u8 Z377 8)⟩,⟨(R Z1256 u26 26),Z5071,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2236,Z5834,Z2236,Z2236⟩,⟨(R u92 Z3112 92),(R Z6516 u44 44),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z656 79),Z4243,Z7291,(R u79 Z656 79)⟩,⟨Z1482,(R Z5200 u22 22),Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R Z6004 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z6644 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z765 15),Z4508,(R Z7538 u88 88),(R u15 Z765 15)⟩,⟨(R u102 Z1757 102),(R Z5349 u22 22),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2686,(R Z6142 u104 104),Z2686,Z2686⟩,⟨Z3498,(R Z6772 u104 104),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R Z6788 u44 44),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z4526,(R (R Z7546 u88 88) u104 104),(R u79 Z788 79)⟩,⟨Z1808,(R Z5356 u22 22),Z1808,Z1808⟩,⟨(R Z2697 u100 100),Z6148,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u36 (R u8 Z159 8) 36),Z3735,(R Z6910 u104 104),(R u36 (R u8 Z159 8) 36)⟩,⟨(R u92 Z1016 92),(R Z4930 u76 76),Z7784,(R u92 Z1016 92)⟩,⟨(R u36 (R u8 Z2049 8) 36),Z5643,(R u36 (R u8 Z2049 8) 36),(R u36 (R u8 Z2049 8) 36)⟩,⟨(R u113 Z2947 113),(R Z6294 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4060 u22 22) u76 76),Z7128,(R u1 Z415 1)⟩,⟨(R u90 Z1267 90),(R Z5077 u22 22),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2269,Z5839,Z2269,Z2269⟩,⟨(R u92 Z3117 92),Z6536,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z669,(R Z4254 u22 22),(R Z7309 u88 88),Z669⟩,⟨Z1497,(R Z5205 u22 22),Z1497,Z1497⟩,⟨(R u113 Z2526 113),(R Z6012 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R Z6656 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3561,(R Z6832 u104 104),(R u65 Z28 65)⟩,⟨(R Z888 u26 26),Z4622,(R Z7592 u44 44),(R Z888 u26 26)⟩,⟨(R u36 Z1831 36),(R Z5394 u22 22),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z6180 u88 88),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,(R Z6985 u104 104),(R u1 Z213 1)⟩,⟨Z1071,(R Z4955 u76 76),(R (R Z7826 u44 44) u104 104),Z1071⟩,⟨Z2125,Z5699,Z2125,Z2125⟩,⟨Z2994,(R Z6352 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z480 u26 26),(R Z4116 u76 76),Z7160,(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5116,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2321,Z5865,Z2321,Z2321⟩,⟨Z3175,Z6559,Z3175,Z3175⟩⟩,⟨⟨Z702,(R Z4304 u22 22),(R (R Z7378 u44 44) u104 104),Z702⟩,⟨Z1535,Z5257,Z1535,Z1535⟩,⟨(R u49 Z2544 49),Z6050,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3316,(R Z6688 u44 44),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z6853,(R u1 Z45 1)⟩,⟨Z948,Z4696,(R (R Z7723 u44 44) u110 110),Z948⟩,⟨(R u102 Z1906 102),(R Z5412 u22 22),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),(R Z6214 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3858,(R (R Z7027 u44 44) u110 110),(R u102 Z282 102)⟩,⟨Z1136,(R Z5031 u76 76),Z1136,Z1136⟩,⟨Z2156,Z5739,Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R (R Z6384 u44 44) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4162,(R Z7202 u88 88),(R u15 Z518 15)⟩,⟨(R u92 Z1369 92),Z5166,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2367,(R Z5935 u44 44),Z2367,Z2367⟩,⟨(R Z3226 u110 110),Z6591,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z732 15),Z4358,(R (R Z7469 u44 44) u104 104),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5300,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6084 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,Z6722,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3683,(R Z6875 u44 44),(R u1 Z102 1)⟩,⟨Z976,Z4728,(R Z7755 u110 110),Z976⟩,⟨Z2003,Z5486,Z2003,Z2003⟩,⟨Z2878,Z6254,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R Z7087 u88 88),(R u79 Z344 79)⟩,⟨Z1189,(R Z5053 u76 76),Z1189,Z1189⟩,⟨Z2203,Z5823,Z2203,Z2203⟩,⟨(R (R Z3095 u28 28) u44 44),Z6448,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4202,(R Z7252 u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1452,Z5186,Z1452,Z1452⟩,⟨Z2478,Z5986,Z2478,Z2478⟩,⟨(R u127 Z3253 127),Z6628,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4466,(R (R Z7524 u88 88) u104 104),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5321 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2657 36),Z6118,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3458,Z6748,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3524,(R Z6795 u88 88),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4534,(R (R Z7551 u88 88) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),(R Z5362 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2713 49),(R Z6154 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3741,(R Z6946 u88 88),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1044 u22 22),(R (R Z4937 u22 22) u76 76),Z7795,(R Z1044 u22 22)⟩,⟨Z2104,Z5652,Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6312,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4074 u76 76),(R Z7133 u110 110),(R u65 Z437 65)⟩,⟨Z1287,(R Z5083 u22 22),Z1287,Z1287⟩,⟨(R Z2289 u100 100),Z5846,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3127 63),(R Z6542 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z681,(R Z4270 u22 22),(R (R Z7316 u88 88) u110 110),Z681⟩,⟨Z1504,Z5210,Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z6020,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z6664,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z6838,(R u65 Z32 65)⟩,⟨(R u90 Z904 90),Z4638,(R Z7692 u44 44),(R u90 Z904 90)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5400 u22 22),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u118 Z2790 118),Z6194,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z6996 u44 44),(R u65 Z227 65)⟩,⟨Z1108,(R Z4997 u76 76),(R (R Z7833 u44 44) u110 110),Z1108⟩,⟨Z2134,Z5706,Z2134,Z2134⟩,⟨(R u90 Z3001 90),(R Z6363 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4124,(R Z7166 u44 44),(R Z485 u26 26)⟩,⟨(R u90 Z1331 90),Z5131,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2344 u110 110),Z5869,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3196,Z6568,Z3196,Z3196⟩⟩,⟨⟨Z714,Z4318,(R Z7398 u88 88),Z714⟩,⟨Z1540,Z5267,Z1540,Z1540⟩,⟨(R u49 Z2551 49),Z6063,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3321,(R Z6698 u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R Z6859 u110 110),(R u65 Z65 65)⟩,⟨Z960,Z4703,(R Z7736 u44 44),Z960⟩,⟨(R u118 (R u102 Z1956 102) 118),(R Z5416 u22 22),(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨(R u63 Z2826 63),Z6222,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3863,(R Z7039 u88 88),Z300⟩,⟨Z1153,(R Z5035 u76 76),Z1153,Z1153⟩,⟨Z2170,Z5745,Z2170,Z2170⟩,⟨(R u127 Z3050 127),(R Z6398 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4170,(R Z7207 u88 88),(R u79 Z550 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5170,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5956,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6602 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4366,(R Z7493 u88 88),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5304,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6090,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z6728,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,Z6882,(R u65 Z117 65)⟩,⟨Z983,(R (R Z4905 u22 22) u76 76),(R Z7760 u44 44),Z983⟩,⟨(R Z2024 u104 104),Z5501,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u118 Z2886 118),(R Z6266 u104 104),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u8 Z359 8),Z3886,(R (R Z7091 u88 88) u110 110),(R u8 Z359 8)⟩,⟨(R u8 Z1199 8),(R Z5057 u22 22),(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨(R Z2212 u44 44),Z5827,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3105,Z6500,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z622 15),Z4212,Z7264,(R u15 Z622 15)⟩,⟨Z1465,Z5190,Z1465,Z1465⟩,⟨(R (R Z2502 u104 104) u110 110),Z5992,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u127 Z3257 127),(R (R Z6635 u44 44) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z758,Z4482,(R Z7528 u88 88),Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5325 u22 22),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,Z6130,Z2665,Z2665⟩,⟨Z3465,Z6755,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,(R (R Z6799 u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4541,(R Z7556 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1817,(R Z5368 u22 22),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6160,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3756,(R (R Z6952 u88 88) u104 104),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1051,(R (R Z4944 u22 22) u76 76),(R (R Z7808 u44 44) u110 110),Z1051⟩,⟨Z2109,Z5661,Z2109,Z2109⟩,⟨Z2966,(R Z6323 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z449 65),(R Z4090 u76 76),(R Z7141 u110 110),(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5087 u22 22),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5854,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u127 Z3152 127),Z6547,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,(R Z4290 u22 22),(R Z7328 u110 110),Z690⟩,⟨(R u90 Z1527 90),Z5219,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2534 113),Z6031,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),(R (R Z6674 u44 44) u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z6843 u44 44),(R u1 Z37 1)⟩,⟨Z922,Z4658,(R Z7701 u110 110),Z922⟩,⟨(R Z1893 u38 38),(R Z5404 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u118 Z2794 118),Z6200,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,Z7015,(R u65 Z238 65)⟩,⟨(R u118 Z1112 118),(R Z5005 u76 76),Z7841,(R u118 Z1112 118)⟩,⟨Z2142,Z5727,Z2142,Z2142⟩,⟨(R u90 Z3009 90),(R Z6370 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z502 90),Z4138,(R Z7174 u88 88),(R u90 Z502 90)⟩,⟨(R u90 Z1339 90),Z5137,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2351,Z5883,Z2351,Z2351⟩,⟨(R Z3201 u54 54),(R Z6576 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z721 u110 110),Z4328,(R Z7405 u88 88),(R Z721 u110 110)⟩,⟨(R u90 Z1544 90),Z5289,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2571 113),Z6070,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3326,Z6708,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R (R Z6865 u104 104) u110 110),(R u65 Z69 65)⟩,⟨Z965,Z4710,(R Z7741 u104 104),Z965⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5453,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u127 Z2841 127),Z6231,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3873,(R Z7054 u88 88),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1171,(R Z5040 u76 76),Z1171,Z1171⟩,⟨Z2177,Z5751,Z2177,Z2177⟩,⟨(R u127 Z3061 127),Z6416,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4178,(R (R Z7211 u88 88) u110 110),(R u79 Z557 79)⟩,⟨(R u92 Z1427 92),Z5175,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5964,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),Z6608,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4428,(R Z7498 u88 88),(R u79 Z745 79)⟩,⟨(R Z1629 u28 28),Z5310,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2632 113),Z6102,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,Z6738,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,Z6891,(R u65 Z128 65)⟩,⟨Z999,(R Z4916 u76 76),Z7767,Z999⟩,⟨Z2029,Z5597,Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6272,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3927,Z7118,(R u8 Z369 8)⟩,⟨(R Z1204 u22 22),Z5066,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2223,Z5831,Z2223,Z2223⟩,⟨Z3109,(R Z6508 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z646 79),Z4238,(R (R Z7283 u44 44) u110 110),(R u79 Z646 79)⟩,⟨Z1473,(R Z5195 u22 22),Z1473,Z1473⟩,⟨(R u49 Z2510 49),Z5999,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R Z6640 u104 104) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4498,(R (R Z7534 u44 44) u88 88),(R u15 Z762 15)⟩,⟨(R Z1737 u38 38),(R Z5345 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2678,Z6136,Z2678,Z2678⟩,⟨Z3493,Z6761,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,(R Z6805 u88 88),(R u65 Z24 65)⟩,⟨Z864,Z4546,(R (R Z7561 u88 88) u110 110),Z864⟩,⟨(R u36 Z1824 36),(R Z5372 u22 22),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2743 113),Z6170,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R Z6956 u88 88),(R u1 Z206 1)⟩,⟨Z1058,(R (R Z4948 u22 22) u76 76),(R Z7820 u104 104),Z1058⟩,⟨Z2115,Z5692,Z2115,Z2115⟩,⟨(R Z2987 u26 26),(R Z6334 u110 110),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z460,(R Z4108 u76 76),(R Z7155 u104 104),Z460⟩,⟨(R u90 Z1323 90),Z5097,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2312,Z5858,Z2312,Z2312⟩,⟨(R u127 Z3163 127),(R Z6554 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,(R Z4300 u22 22),(R Z7349 u110 110),Z694⟩,⟨(R u90 Z1531 90),Z5245,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2538 113),Z6040,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),(R Z6679 u44 44),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z6849 u104 104),(R u1 Z41 1)⟩,⟨Z938,Z4688,(R Z7712 u104 104),Z938⟩,⟨(R u102 Z1899 102),(R Z5408 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u118 (R u102 Z2798 102) 118),(R Z6207 u104 104),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u8 Z249 8),Z3847,(R Z7019 u104 104),(R u8 Z249 8)⟩,⟨(R Z1123 u88 88),(R Z5010 u76 76),(R Z7850 u110 110),(R Z1123 u88 88)⟩,⟨Z2146,Z5735,Z2146,Z2146⟩,⟨Z3018,(R Z6378 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z507 u76 76),Z4146,(R Z7184 u110 110),(R Z507 u76 76)⟩,⟨Z1357,Z5145,Z1357,Z1357⟩,⟨Z2358,Z5903,Z2358,Z2358⟩,⟨(R u118 Z3212 118),(R Z6586 u110 110),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4346,(R Z7410 u88 88),(R u15 Z727 15)⟩,⟨Z1553,Z5295,Z1553,Z1553⟩,⟨(R u113 Z2575 113),(R Z6076 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,Z6716,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3666,(R Z6870 u110 110),Z88⟩,⟨Z970,Z4718,(R (R Z7750 u104 104) u110 110),Z970⟩,⟨Z1989,Z5461,Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z6242,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3877,(R Z7082 u88 88),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R Z5048 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2185 u110 110),Z5819,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3071,(R Z6432 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R Z587 u44 44),Z4188,(R Z7241 u104 104),(R Z587 u44 44)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5180,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2454,(R Z5973 u88 88),Z2454,Z2454⟩,⟨(R u127 Z3249 127),(R Z6615 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4454,(R Z7516 u88 88),(R u79 Z749 79)⟩,⟨(R u92 Z1651 92),(R Z5315 u22 22),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u113 Z2636 113),Z6112,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z6743 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3721,(R Z6897 u110 110),Z141⟩,⟨Z1006,(R Z4920 u76 76),(R (R Z7778 u104 104) u110 110),Z1006⟩,⟨(R u8 Z2039 8),Z5607,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u49 Z2932 49),(R Z6280 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u8 Z378 8),(R Z4052 u76 76),Z7122,(R u8 Z378 8)⟩,⟨(R Z1259 u26 26),Z5072,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2237,Z5835,Z2237,Z2237⟩,⟨(R u92 Z3113 92),Z6522,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u79 Z657 79),Z4244,(R Z7293 u88 88),(R u79 Z657 79)⟩,⟨Z1491,(R Z5201 u22 22),Z1491,Z1491⟩,⟨(R u49 Z2518 49),Z6007,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z6651 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),Z4510,(R (R Z7539 u88 88) u104 104),(R u15 (R u8 Z766 8) 15)⟩,⟨(R Z1762 u100 100),(R Z5350 u22 22),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2691,(R Z6143 u104 104),Z2691,Z2691⟩,⟨Z3500,(R Z6774 u44 44),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R Z6789 u110 110),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),Z4528,(R (R (R Z7547 u44 44) u88 88) u104 104),(R u79 Z794 79)⟩,⟨Z1809,(R Z5359 u22 22),Z1809,Z1809⟩,⟨(R Z2698 u100 100),(R Z6150 u44 44),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u36 (R u8 Z160 8) 36),Z3737,(R Z6918 u88 88),(R u36 (R u8 Z160 8) 36)⟩,⟨(R Z1019 u88 88),(R Z4934 u76 76),(R (R Z7787 u44 44) u110 110),(R Z1019 u88 88)⟩,⟨(R u8 Z2050 8),Z5645,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u113 Z2952 113),Z6306,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4062 u76 76),(R Z7130 u104 104),(R u1 Z423 1)⟩,⟨(R u90 Z1268 90),(R Z5080 u22 22),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2271,Z5843,Z2271,Z2271⟩,⟨Z3118,Z6538,Z3118,Z3118⟩⟩,⟨⟨Z671,(R Z4256 u22 22),(R Z7311 u88 88),Z671⟩,⟨Z1499,(R Z5206 u22 22),Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R Z6015 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z6658 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R Z6834 u44 44),(R u65 Z29 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4630,(R Z7615 u104 104),(R (R Z889 u22 22) u26 26)⟩,⟨(R u36 Z1834 36),(R Z5395 u22 22),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6182,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R Z6987 u44 44),(R u65 Z221 65)⟩,⟨Z1072,(R Z4963 u76 76),(R (R Z7827 u104 104) u110 110),Z1072⟩,⟨Z2130,Z5700,Z2130,Z2130⟩,⟨(R u90 Z2995 90),(R Z6358 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4118 u76 76),Z7162,(R Z482 u26 26)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5124,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2338,Z5866,Z2338,Z2338⟩,⟨Z3177,Z6560,Z3177,Z3177⟩⟩,⟨⟨Z705,(R Z4306 u22 22),(R Z7380 u104 104),Z705⟩,⟨(R u90 Z1537 90),Z5261,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2545 49),Z6058,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z6690 u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z6855,(R u65 Z62 65)⟩,⟨Z949,Z4698,(R Z7724 u44 44),Z949⟩,⟨Z1911,(R Z5413 u22 22),Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R Z6216 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3859,(R Z7031 u110 110),(R u102 Z291 102)⟩,⟨Z1141,(R Z5032 u76 76),Z1141,Z1141⟩,⟨Z2164,Z5740,Z2164,Z2164⟩,⟨(R u63 Z3037 63),(R (R Z6386 u88 88) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4164,(R Z7204 u88 88),(R u15 Z519 15)⟩,⟨(R u92 Z1375 92),Z5167,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2369 u38 38),(R Z5939 u110 110),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3232 63),Z6592,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4360,(R (R Z7470 u104 104) u110 110),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5301,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6086 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R Z6724 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R Z6877 u44 44),(R u1 Z104 1)⟩,⟨Z977,Z4730,Z7756,Z977⟩,⟨Z2015,Z5491,Z2015,Z2015⟩,⟨(R Z2880 u54 54),Z6256,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R (R Z7088 u88 88) u104 104),(R u79 Z346 79)⟩,⟨(R u8 Z1190 8),(R Z5054 u76 76),(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨Z2204,Z5824,Z2204,Z2204⟩,⟨(R (R Z3096 u28 28) u44 44),Z6494,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨Z618,Z4206,Z7254,Z618⟩,⟨Z1456,Z5187,Z1456,Z1456⟩,⟨(R Z2479 u44 44),Z5987,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R Z6630 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4468,(R Z7525 u88 88),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5322 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2659 36),Z6120,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3460,Z6749,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,(R Z6796 u88 88),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4536,(R (R Z7552 u44 44) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5365 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2717 49),(R Z6155 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3742,(R Z6948 u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨(R Z1045 u22 22),(R (R Z4939 u22 22) u76 76),(R (R Z7798 u44 44) u104 104),(R Z1045 u22 22)⟩,⟨Z2105,Z5656,Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6314,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4076 u76 76),Z7134,(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5084 u22 22),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5849,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3128 63),(R Z6543 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z683,(R Z4272 u22 22),(R Z7317 u88 88),Z683⟩,⟨Z1510,Z5211,Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z6027,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z6670,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z6839,(R u65 Z34 65)⟩,⟨(R u90 Z907 90),Z4642,Z7694,(R u90 Z907 90)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5401 u22 22),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u118 (R u102 Z2791 102) 118),Z6195,(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R Z7002 u104 104),(R u65 Z232 65)⟩,⟨(R u118 Z1109 118),(R Z5000 u76 76),(R Z7836 u44 44),(R u118 Z1109 118)⟩,⟨Z2135,Z5707,Z2135,Z2135⟩,⟨(R u90 Z3004 90),(R Z6364 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4126 u22 22),(R Z7167 u110 110),(R u90 Z491 90)⟩,⟨(R u90 Z1332 90),Z5134,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2345 u110 110),Z5870,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3198 u54 54),Z6572,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z718,Z4320,(R Z7400 u88 88),Z718⟩,⟨Z1541,Z5285,Z1541,Z1541⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6064,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3323,(R Z6699 u110 110),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z6860,(R u65 Z66 65)⟩,⟨Z961,Z4704,(R Z7737 u110 110),Z961⟩,⟨(R u102 Z1957 102),(R Z5417 u22 22),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2834 127),Z6223,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3864,(R Z7046 u104 104),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1154,(R Z5037 u76 76),Z1154,Z1154⟩,⟨Z2171,Z5747,Z2171,Z2171⟩,⟨(R u127 Z3051 127),Z6410,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4172,(R (R Z7208 u88 88) u104 104),(R u79 Z551 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5171,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5959,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6603 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4368,(R (R Z7494 u88 88) u104 104),(R u79 Z742 79)⟩,⟨Z1606,Z5307,Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6091,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z6731,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,Z6884,(R u65 Z118 65)⟩,⟨Z986,(R Z4909 u76 76),(R Z7762 u44 44),Z986⟩,⟨(R Z2025 u104 104),Z5503,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u118 Z2896 118),(R Z6267 u104 104),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u8 Z365 8),(R Z3911 u22 22),(R Z7092 u88 88),(R u8 Z365 8)⟩,⟨Z1200,Z5061,Z1200,Z1200⟩,⟨(R Z2214 u44 44),Z5828,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u92 Z3106 92),Z6502,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u15 Z633 15),Z4230,(R (R Z7273 u44 44) u104 104),(R u15 Z633 15)⟩,⟨Z1466,Z5191,Z1466,Z1466⟩,⟨(R (R Z2504 u104 104) u110 110),Z5994,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3258 127),(R (R Z6636 u44 44) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4490,(R Z7530 u88 88),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5326 u22 22),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2666 36),Z6131,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3467,(R Z6757 u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R (R Z6801 u44 44) u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4542,(R (R (R Z7557 u44 44) u88 88) u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1819 36),(R Z5369 u22 22),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6166,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z194,Z3758,(R Z6953 u88 88),Z194⟩,⟨Z1052,(R (R Z4945 u22 22) u76 76),Z7816,Z1052⟩,⟨Z2110,Z5662,Z2110,Z2110⟩,⟨Z2976,(R Z6330 u44 44),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),(R Z4092 u76 76),(R Z7152 u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1320 90),Z5090,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5855,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u127 Z3153 127),Z6548,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,(R Z4294 u22 22),Z7343,Z691⟩,⟨Z1528,Z5220,Z1528,Z1528⟩,⟨(R u113 Z2535 113),Z6032,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R (R Z6675 u44 44) u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R Z6844 u110 110),(R u1 Z38 1)⟩,⟨Z934,Z4660,Z7702,Z934⟩,⟨(R Z1894 u38 38),(R Z5405 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u118 (R u102 Z2795 102) 118),Z6202,(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R Z7016 u104 104),(R u65 Z239 65)⟩,⟨(R u118 Z1120 118),(R Z5007 u76 76),(R (R Z7843 u44 44) u110 110),(R u118 Z1120 118)⟩,⟨Z2143,Z5729,Z2143,Z2143⟩,⟨(R u90 Z3010 90),(R (R Z6374 u88 88) u104 104),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z503,Z4140,Z7175,Z503⟩,⟨Z1341,Z5140,Z1341,Z1341⟩,⟨Z2352,Z5890,Z2352,Z2352⟩,⟨(R Z3202 u54 54),Z6580,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R Z722 u110 110),Z4338,(R (R Z7406 u44 44) u88 88),(R Z722 u110 110)⟩,⟨(R u90 Z1545 90),Z5290,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6071,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3327,Z6713,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z6866 u104 104),(R u65 Z70 65)⟩,⟨Z966,Z4712,(R Z7743 u44 44),Z966⟩,⟨Z1977,Z5457,Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6232,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3874,Z7067,(R u15 Z314 15)⟩,⟨(R Z1176 u88 88),(R Z5041 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2178,Z5752,Z2178,Z2178⟩,⟨(R u127 Z3062 127),Z6420,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4182,(R Z7212 u88 88),(R Z562 u76 76)⟩,⟨(R u92 Z1429 92),Z5177,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5966,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),(R Z6610 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4438,(R Z7513 u88 88),(R u79 Z746 79)⟩,⟨Z1630,Z5311,Z1630,Z1630⟩,⟨(R u113 Z2633 113),Z6104,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3436,Z6739,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R Z6894 u104 104),(R u65 Z129 65)⟩,⟨Z1000,(R Z4917 u76 76),Z7770,Z1000⟩,⟨(R u36 Z2035 36),Z5601,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u49 Z2921 49),(R Z6274 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3930,Z7119,(R u8 Z372 8)⟩,⟨Z1235,Z5069,Z1235,Z1235⟩,⟨Z2224,Z5832,Z2224,Z2224⟩,⟨(R u92 Z3110 92),Z6512,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u79 Z647 79),Z4241,(R Z7284 u44 44),(R u79 Z647 79)⟩,⟨Z1478,(R Z5196 u22 22),Z1478,Z1478⟩,⟨(R u49 Z2511 49),(R Z6002 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),(R Z6642 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 (R u8 Z763 8) 15),Z4502,(R (R Z7535 u88 88) u110 110),(R u15 (R u8 Z763 8) 15)⟩,⟨(R u102 Z1755 102),(R Z5346 u22 22),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2680,Z6139,Z2680,Z2680⟩,⟨Z3495,(R Z6765 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,Z6815,(R u65 Z25 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4548,(R (R Z7563 u88 88) u110 110),(R (R Z885 u22 22) u26 26)⟩,⟨(R u36 Z1825 36),(R Z5390 u22 22),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2744 113),Z6172,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3762,(R Z6958 u88 88),(R u1 Z207 1)⟩,⟨Z1063,(R (R Z4949 u22 22) u76 76),(R Z7822 u104 104),Z1063⟩,⟨Z2119,Z5693,Z2119,Z2119⟩,⟨(R Z2989 u26 26),Z6338,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z470,(R Z4110 u76 76),(R Z7157 u104 104),Z470⟩,⟨(R u90 Z1324 90),Z5099,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2315,Z5859,Z2315,Z2315⟩,⟨(R u127 Z3164 127),(R Z6555 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R Z4301 u22 22),(R Z7355 u104 104),Z695⟩,⟨(R u90 Z1532 90),Z5247,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2540 113),Z6043,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3298 127),(R Z6680 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z6850,(R u1 Z42 1)⟩,⟨Z939,Z4690,(R (R Z7713 u44 44) u104 104),Z939⟩,⟨(R u102 Z1900 102),(R Z5409 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u118 (R u102 Z2799 102) 118),(R Z6208 u104 104),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u8 Z258 8),Z3848,(R Z7021 u104 104),(R u8 Z258 8)⟩,⟨Z1129,(R Z5011 u76 76),Z1129,Z1129⟩,⟨Z2153,Z5736,Z2153,Z2153⟩,⟨(R u63 Z3019 63),(R Z6380 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,Z4148,Z7185,Z512⟩,⟨Z1361,Z5146,Z1361,Z1361⟩,⟨Z2360,Z5915,Z2360,Z2360⟩,⟨(R u118 Z3214 118),(R Z6587 u110 110),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z728 15),Z4350,Z7412,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5296,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2577 113),Z6079,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3392,(R Z6717 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,Z6871,(R u1 Z91 1)⟩,⟨Z971,Z4720,(R Z7751 u104 104),Z971⟩,⟨Z1990,Z5462,Z1990,Z1990⟩,⟨(R u127 Z2852 127),Z6244,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R Z7084 u88 88),(R u79 Z340 79)⟩,⟨Z1181,(R Z5049 u76 76),Z1181,Z1181⟩,⟨(R Z2187 u110 110),Z5820,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3082,(R Z6434 u110 110),Z3082,Z3082⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4190 u22 22),(R Z7243 u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u92 Z1438 92),Z5183,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2475 u44 44),(R Z5974 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),Z6619,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4456,(R (R Z7518 u88 88) u110 110),(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),(R Z5316 u22 22),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2645,(R Z6114 u88 88),Z2645,Z2645⟩,⟨Z3452,(R Z6744 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3722,Z6898,(R u8 Z146 8)⟩,⟨(R u92 Z1010 92),(R (R Z4921 u22 22) u76 76),(R Z7779 u104 104),(R u92 Z1010 92)⟩,⟨(R u8 Z2040 8),Z5628,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u113 Z2940 113),Z6284,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,(R Z4054 u76 76),(R Z7123 u44 44),Z406⟩,⟨(R Z1260 u26 26),(R Z5073 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2238,Z5836,Z2238,Z2238⟩,⟨Z3114,Z6524,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z658 79),Z4247,Z7296,(R u79 Z658 79)⟩,⟨Z1494,(R Z5202 u22 22),Z1494,Z1494⟩,⟨(R u49 Z2519 49),Z6008,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3266 63),(R Z6652 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z4512,(R (R Z7541 u44 44) u88 88),(R u15 (R u8 Z767 8) 15)⟩,⟨Z1765,(R Z5351 u22 22),Z1765,Z1765⟩,⟨(R Z2694 u100 100),(R Z6144 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3501,(R Z6775 u110 110),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,Z6790,(R u1 Z6 1)⟩,⟨(R (R Z810 u72 72) u76 76),Z4530,(R (R (R Z7548 u88 88) u104 104) u110 110),(R (R Z810 u72 72) u76 76)⟩,⟨Z1810,(R Z5360 u22 22),Z1810,Z1810⟩,⟨(R Z2699 u100 100),(R Z6151 u44 44),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u36 Z161 36),Z3738,(R Z6932 u88 88),(R u36 Z161 36)⟩,⟨Z1023,(R Z4935 u76 76),(R Z7788 u44 44),Z1023⟩,⟨Z2083,Z5647,Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6310,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4064 u76 76),Z7131,(R u1 Z426 1)⟩,⟨(R u90 Z1271 90),(R Z5081 u22 22),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2274,Z5844,Z2274,Z2274⟩,⟨Z3124,Z6539,Z3124,Z3124⟩⟩,⟨⟨Z677,(R Z4262 u22 22),(R (R Z7313 u88 88) u104 104),Z677⟩,⟨Z1500,(R Z5207 u22 22),Z1500,Z1500⟩,⟨(R u113 Z2528 113),(R Z6016 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z6659 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R Z6835 u110 110),(R u65 Z30 65)⟩,⟨(R u90 Z901 90),Z4634,Z7688,(R u90 Z901 90)⟩,⟨(R u36 Z1837 36),(R Z5398 u22 22),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u118 Z2788 118),Z6184,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,Z6989,(R u65 Z225 65)⟩,⟨Z1074,(R Z4964 u76 76),(R (R Z7829 u104 104) u110 110),Z1074⟩,⟨Z2131,Z5701,Z2131,Z2131⟩,⟨Z2997,(R Z6359 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z483 u26 26),(R Z4120 u76 76),(R (R Z7163 u44 44) u110 110),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5126,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R Z2342 u110 110),Z5867,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3183,Z6566,Z3183,Z3183⟩⟩,⟨⟨Z708,(R Z4308 u22 22),(R Z7392 u110 110),Z708⟩,⟨(R u90 Z1538 90),Z5265,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2549 49),Z6059,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,(R Z6691 u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R Z6856 u104 104),(R u65 Z63 65)⟩,⟨Z950,Z4700,(R Z7727 u110 110),Z950⟩,⟨Z1913,(R Z5414 u22 22),Z1913,Z1913⟩,⟨(R u63 Z2821 63),(R Z6218 u110 110),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3860,(R Z7033 u110 110),(R u102 Z293 102)⟩,⟨Z1142,(R Z5033 u76 76),Z1142,Z1142⟩,⟨Z2165,Z5743,Z2165,Z2165⟩,⟨(R u127 Z3045 127),(R (R Z6388 u88 88) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4166,(R Z7205 u88 88),(R u15 Z529 15)⟩,⟨(R u92 Z1376 92),Z5168,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2370 u38 38),Z5942,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3233 63),Z6599,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4362,(R Z7490 u88 88),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5302,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6087 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R Z6726 u44 44),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R Z6878 u110 110),(R u65 Z115 65)⟩,⟨Z980,Z4732,Z7758,Z980⟩,⟨Z2016,Z5496,Z2016,Z2016⟩,⟨(R Z2883 u54 54),Z6260,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R Z349 u72 72),Z3883,(R Z7089 u88 88),(R Z349 u72 72)⟩,⟨Z1191,(R Z5055 u76 76),Z1191,Z1191⟩,⟨Z2209,Z5825,Z2209,Z2209⟩,⟨(R (R Z3097 u28 28) u44 44),Z6495,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4208,(R Z7258 u104 104),(R u15 Z619 15)⟩,⟨Z1457,Z5188,Z1457,Z1457⟩,⟨Z2499,Z5990,Z2499,Z2499⟩,⟨(R u127 Z3255 127),(R Z6631 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4470,(R (R Z7526 u44 44) u88 88),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5323 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2661 36),Z6125,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3462,(R Z6750 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z6797 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4538,(R (R Z7553 u88 88) u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5366 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2719 49),(R Z6156 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3745,(R Z6949 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1046 u22 22),(R (R Z4940 u22 22) u76 76),(R (R Z7799 u104 104) u110 110),(R Z1046 u22 22)⟩,⟨Z2107,Z5659,Z2107,Z2107⟩,⟨Z2961,Z6316,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),(R Z4078 u76 76),Z7136,(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5085 u22 22),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R Z2291 u76 76),Z5851,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u63 Z3140 63),(R Z6544 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,(R Z4282 u22 22),(R Z7319 u88 88),Z688⟩,⟨Z1516,Z5215,Z1516,Z1516⟩,⟨(R u113 Z2532 113),Z6028,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z6671,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R Z6841 u104 104),Z35⟩,⟨Z913,Z4646,Z7696,Z913⟩,⟨Z1871,(R Z5402 u22 22),Z1871,Z1871⟩,⟨(R u118 Z2792 118),Z6196,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3828,(R Z7005 u110 110),(R u65 Z233 65)⟩,⟨Z1110,(R Z5001 u76 76),(R Z7837 u110 110),Z1110⟩,⟨Z2136,Z5725,Z2136,Z2136⟩,⟨(R u90 Z3006 90),(R Z6366 u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z492,Z4130,(R Z7169 u110 110),Z492⟩,⟨(R u90 Z1333 90),Z5135,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2347,Z5871,Z2347,Z2347⟩,⟨(R Z3199 u54 54),(R Z6574 u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R Z719 u110 110),Z4322,(R Z7403 u88 88),(R Z719 u110 110)⟩,⟨Z1542,Z5287,Z1542,Z1542⟩,⟨(R u113 Z2569 113),Z6066,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z6706,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R Z6863 u104 104),(R u65 Z67 65)⟩,⟨Z963,Z4706,Z7738,Z963⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5432,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u127 Z2837 127),Z6224,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3866,(R Z7049 u110 110),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1167,(R Z5038 u76 76),Z1167,Z1167⟩,⟨Z2172,Z5749,Z2172,Z2172⟩,⟨(R u127 Z3056 127),Z6411,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4174,(R Z7209 u88 88),(R u79 Z555 79)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5173,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5960,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6604 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4422,(R Z7495 u88 88),(R u79 Z743 79)⟩,⟨(R Z1627 u28 28),Z5308,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2623 113),Z6092,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,(R Z6734 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R Z6887 u88 88),(R u65 Z126 65)⟩,⟨Z989,(R Z4910 u76 76),(R Z7763 u110 110),Z989⟩,⟨(R Z2027 u104 104),Z5506,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6268 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u8 Z366 8),Z3914,(R Z7094 u88 88),(R u8 Z366 8)⟩,⟨(R u8 Z1201 8),Z5062,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨Z2217,Z5829,Z2217,Z2217⟩,⟨(R u92 Z3107 92),(R Z6506 u104 104),(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u15 Z634 15),Z4234,(R (R Z7274 u104 104) u110 110),(R u15 Z634 15)⟩,⟨Z1470,Z5192,Z1470,Z1470⟩,⟨(R Z2505 u104 104),Z5996,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3259 127),(R (R Z6638 u104 104) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),Z4492,(R (R Z7532 u88 88) u104 104),(R u15 (R u8 Z760 8) 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5340 u22 22),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u36 Z2667 36),Z6132,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3488,(R Z6759 u44 44),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R (R Z6802 u88 88) u110 110),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4543,(R (R Z7558 u44 44) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1821 36),(R Z5370 u22 22),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6167,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R (R Z6954 u44 44) u88 88),(R u1 Z200 1)⟩,⟨Z1053,(R (R Z4946 u22 22) u76 76),(R (R Z7818 u44 44) u104 104),Z1053⟩,⟨Z2112,Z5683,Z2112,Z2112⟩,⟨Z2977,(R Z6331 u44 44),Z2977,Z2977⟩⟩,⟨⟨Z455,(R Z4104 u76 76),(R (R Z7153 u44 44) u104 104),Z455⟩,⟨(R u90 Z1321 90),Z5091,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2295,Z5856,Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z6551 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,(R Z4296 u22 22),Z7344,Z692⟩,⟨Z1529,Z5221,Z1529,Z1529⟩,⟨(R u113 Z2536 113),Z6034,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),(R (R Z6676 u44 44) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z6845,(R u1 Z39 1)⟩,⟨Z935,Z4678,Z7704,Z935⟩,⟨(R Z1896 u38 38),(R Z5406 u22 22),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6204,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨Z244,Z3832,(R (R Z7017 u44 44) u104 104),Z244⟩,⟨(R u118 Z1121 118),(R Z5008 u76 76),(R (R Z7845 u44 44) u110 110),(R u118 Z1121 118)⟩,⟨Z2144,Z5730,Z2144,Z2144⟩,⟨(R u90 Z3011 90),(R (R Z6375 u88 88) u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u90 Z504 90),Z4142,(R Z7181 u104 104),(R u90 Z504 90)⟩,⟨Z1355,Z5141,Z1355,Z1355⟩,⟨Z2354,Z5895,Z2354,Z2354⟩,⟨(R Z3203 u54 54),(R Z6583 u44 44),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z723 u110 110),Z4340,(R (R Z7407 u88 88) u110 110),(R Z723 u110 110)⟩,⟨Z1546,Z5293,Z1546,Z1546⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6074 u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3375,Z6714,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R Z6868 u104 104),(R u65 Z71 65)⟩,⟨Z967,Z4714,(R Z7748 u104 104),Z967⟩,⟨Z1978,Z5458,Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z6234,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3875,(R Z7068 u88 88),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R Z5042 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,Z5817,Z2182,Z2182⟩,⟨(R u127 Z3063 127),(R Z6430 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z567,Z4184,(R Z7214 u88 88),Z567⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5178,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5968,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R Z6611 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4450,(R Z7514 u88 88),(R u79 Z747 79)⟩,⟨(R Z1631 u28 28),Z5312,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2634 113),Z6106,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z6741 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z6895,(R u65 Z130 65)⟩,⟨(R u92 Z1004 92),(R Z4918 u76 76),(R Z7776 u104 104),(R u92 Z1004 92)⟩,⟨(R u36 Z2036 36),Z5605,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2926 49),(R Z6276 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u8 Z375 8),Z3931,Z7120,(R u8 Z375 8)⟩,⟨Z1247,Z5070,Z1247,Z1247⟩,⟨Z2229,Z5833,Z2229,Z2229⟩,⟨Z3111,(R Z6514 u44 44),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z648 79),Z4242,(R Z7287 u110 110),(R u79 Z648 79)⟩,⟨Z1481,(R Z5197 u22 22),Z1481,Z1481⟩,⟨(R u49 Z2514 49),(R Z6003 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z6643 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4506,(R Z7536 u88 88),(R u15 Z764 15)⟩,⟨(R u102 Z1756 102),(R Z5348 u22 22),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2684,Z6140,Z2684,Z2684⟩,⟨Z3496,Z6768,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,Z6829,(R u65 Z26 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4550,(R Z7565 u88 88),(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z1828 36),(R Z5392 u22 22),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2745 113),Z6174,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3763,Z6968,(R u1 Z211 1)⟩,⟨Z1064,(R (R Z4950 u22 22) u76 76),(R (R (R Z7823 u44 44) u104 104) u110 110),Z1064⟩,⟨Z2121,Z5694,Z2121,Z2121⟩,⟨(R Z2990 u26 26),Z6339,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z472,(R Z4112 u76 76),(R Z7158 u44 44),Z472⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5101,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2318,Z5863,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z6556 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,(R Z4302 u22 22),(R Z7357 u44 44),Z696⟩,⟨(R u90 Z1533 90),Z5255,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2541,(R Z6046 u88 88),Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R Z6686 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R Z6851 u44 44),(R u1 Z43 1)⟩,⟨Z940,Z4692,(R (R Z7714 u104 104) u110 110),Z940⟩,⟨(R u102 Z1901 102),(R Z5410 u22 22),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u118 Z2801 118),Z6210,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3849,(R Z7023 u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨Z1130,(R Z5029 u76 76),Z1130,Z1130⟩,⟨Z2154,Z5737,Z2154,Z2154⟩,⟨(R u63 Z3023 63),(R (R Z6382 u44 44) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4158,(R Z7188 u88 88),(R u15 Z513 15)⟩,⟨(R Z1364 u28 28),Z5147,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2361,Z5918,Z2361,Z2361⟩,⟨(R u118 Z3218 118),(R Z6588 u110 110),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4354,(R Z7446 u104 104),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5297,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z6082 u44 44),Z2594,Z2594⟩,⟨Z3394,Z6720,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,Z6873,(R u1 Z92 1)⟩,⟨Z973,Z4722,(R Z7753 u104 104),Z973⟩,⟨Z2001,Z5463,Z2001,Z2001⟩,⟨Z2855,Z6250,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3879,(R Z7085 u88 88),(R u79 Z341 79)⟩,⟨Z1187,(R Z5050 u76 76),Z1187,Z1187⟩,⟨(R Z2188 u110 110),Z5821,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3092 u44 44),Z6439,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4194,Z7248,(R (R Z589 u28 28) u44 44)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5184,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R Z2476 u44 44),Z5978,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3251 127),Z6620,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4458,(R Z7519 u88 88),(R u79 Z751 79)⟩,⟨Z1659,(R Z5319 u22 22),Z1659,Z1659⟩,⟨Z2647,(R Z6115 u88 88),Z2647,Z2647⟩,⟨Z3454,Z6745,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z149,Z3724,Z6900,Z149⟩,⟨(R u92 Z1011 92),(R Z4922 u76 76),(R Z7781 u104 104),(R u92 Z1011 92)⟩,⟨(R u36 Z2047 36),Z5629,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2943 113),Z6290,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4056 u76 76),(R Z7124 u110 110),(R u1 Z408 1)⟩,⟨(R u90 Z1262 90),(R Z5075 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2240,Z5837,Z2240,Z2240⟩,⟨(R u92 Z3115 92),Z6534,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z659 79),Z4248,(R Z7303 u110 110),(R u79 Z659 79)⟩,⟨Z1495,(R Z5203 u22 22),Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R Z6010 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z6654 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4522,(R Z7543 u88 88),(R u15 Z768 15)⟩,⟨(R u36 Z1770 36),(R Z5352 u22 22),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2695,Z6146,Z2695,Z2695⟩,⟨Z3503,Z6776,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35079 ok35079)
