import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s39525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 8560235087493820203028) (lf 57349)) (node (lf 88859811084653856798556166) (lf 12215148598) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 918834384642424872) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927719) (lf 1117004865827668044) (lf 7449927719) (lf 7449927719))) (node (node (lf 1663115) (lf 3293515) (lf 115461874925636) (lf 1663115)) (node (lf 92487031319406406267060242) (lf 16644333688) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6510190609) (lf 918836583665713196) (lf 6510190609) (lf 6510190609)) (node (lf 7852679251) (lf 115461539487826) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371454885892) (lf 3391869) (lf 9002857885863061717048) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 98965710602256) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191327264458147414166) (lf 131953475846196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 16376127604) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386186389) (lf 117660831105064) (lf 1098989367538319434) (lf 103914386186389)) (node (lf 106115557187765) (lf 8264979100320919928860) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053766813) (lf 119859653066816) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 91268592222216) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335431) (lf 3162411) (lf 118758396592166) (lf 1335431)) (node (lf 1333122668064743462) (lf 864793393975787578) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 129206509478091) (lf 14630469672) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196222757368004648) (lf 1135020364117213262) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 112160656195722) (lf 3490135) (lf 127556905664586) (lf 112160656195722)) (node (lf 64325255864371) (lf 113262784577614) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953375891) (lf 15033172012) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 122604674187272) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 918841536031588368) (lf 1044936275868319800) (lf 12282159239)) (node (lf 136902151184565) (lf 138548129792016) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354476007638) (lf 7084387493895012302902) (lf 136354476007638) (lf 136354476007638)) (node (lf 141303956054201) (lf 1004411581708681284) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 778273) (lf 1597484) (lf 778273) (lf 778273)) (node (lf 1564735) (lf 136349911810076) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 8855401031261475225664) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 828737105475076104) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1613957) (lf 3424565) (lf 101167015591986) (lf 1613957)) (node (lf 164930771066922) (lf 1116994973108994106) (lf 164930771066922) (lf 164930771066922)) (node (lf 59928551710789) (lf 136347495596072) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 1008923970718318676) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892968591) (lf 3162467) (lf 134155988795496) (lf 13892968591)) (node (lf 103916265447573) (lf 136352529055828) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158293) (lf 1117010363385823276) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513076) (lf 12819152934) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14563942537) (lf 810737553593761820) (lf 8560262131081817030716) (lf 14563942537)) (node (lf 138001394393259) (lf 9150593946049359642640) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 136351656640566) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 972888576562495562) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564823) (lf 878301994572759086) (lf 1564823) (lf 1564823)) (node (lf 12953559201) (lf 8043744272225569259548) (lf 12953559201) (lf 12953559201)) (node (lf 942187) (lf 131955220676686) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 111060607123476) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7305658333200028598407) (lf 3522881) (lf 118759604551736) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 1135012670153392192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 819754091852234796) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 9150593984532266614870) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 3539313) (lf 7231925411090868355114) (lf 10134659219)) (node (lf 101717107957911) (lf 1135030264486920288) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 6863008549512073887796) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 14966931530) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 1080953531236483100) (lf 8560235113882099269700) (lf 12550643867)) (node (lf 33539064504365) (lf 10469343260) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 113262180548666) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852565098911132447113276) (lf 990910671653404760) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1581217) (lf 13087703092) (lf 1581217) (lf 1581217)) (node (lf 46734412128261) (lf 5637505064) (lf 46734412128261) (lf 46734412128261)) (node (lf 1597603) (lf 136354072559706) (lf 1597603) (lf 1597603)) (node (lf 3252619) (lf 7231970434992514236436) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 90119) (lf 3391773) (lf 8560262109091584475156) (lf 90119)) (node (lf 127005875364007) (lf 107214598209590) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035941177349128326) (lf 102260219002920) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 9150548943038434689100) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624369291) (lf 3260753) (lf 13154222148) (lf 13624369291)) (node (lf 102816485367955) (lf 927853686511222860) (lf 102816485367955) (lf 102816485367955)) (node (lf 1513262256589733904) (lf 1135009369000722476) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 16846332147) (lf 9127583752) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312389) (lf 3539325) (lf 8560172056890246201400) (lf 10537312389)) (node (lf 35737953542185) (lf 102264245534736) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777753) (lf 8043699249423435006004) (lf 1777753) (lf 1777753)) (node (lf 136905775554745) (lf 1099000915765919782) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805813397) (lf 131952334995496) (lf 9003002015344788996178) (lf 10805813397)) (node (lf 139100906021045) (lf 864776895999770652) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103053652125) (lf 138551351017536) (lf 139103053652125) (lf 139103053652125)) (node (lf 974943) (lf 103363220307976) (lf 974943) (lf 974943)))) (node (node (node (lf 1597579) (lf 3522861) (lf 134151559610406) (lf 1597579)) (node (lf 58827026571307) (lf 918841538850160698) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314800843) (lf 16912449576) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465828) (lf 9298122896727891165262) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301739535) (lf 3391835) (lf 120960372670546) (lf 5301739535)) (node (lf 33538930286613) (lf 1008919577168183374) (lf 33538930286613) (lf 33538930286613)) (node (lf 1089988771729391762) (lf 112155823800364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389332) (lf 882786897200971796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12416376981) (lf 963877532305375248) (lf 7748515319844572790844) (lf 12416376981)) (node (lf 1531963) (lf 9150512881256066826256) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 9150422830154240180278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812229816) (lf 1004418178778546244) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 516111) (lf 13086916652) (lf 516111) (lf 516111)) (node (lf 516143) (lf 8043699236229295472668) (lf 516143) (lf 516143)) (node (lf 6510321753) (lf 113263388508236) (lf 6510321753) (lf 6510321753)) (node (lf 1958079) (lf 9002857859474782650376) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 111062620389426) (lf 4764803079)) (node (lf 25841409253391) (lf 13087801408) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315628109) (lf 1135024762163740712) (lf 7315628109) (lf 7315628109)) (node (lf 68727060930605) (lf 1008926169741606996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956873) (lf 3342691) (lf 8117369124431514189862) (lf 9731956873)) (node (lf 846777897163571348) (lf 1080981571400237142) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 64327403610181) (lf 1080987063388209196) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135043461982748852) (lf 12819251250) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 972865490509791368) (lf 837759151358033948) (lf 1044938474891575356) (lf 972865490509791368)) (node (lf 138001260109979) (lf 85764860084252) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 981884780365381686) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 122609103372362) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 927848737299611694) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 9298140883638609985564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990885) (lf 14630469716) (lf 1990885) (lf 1990885)) (node (lf 17249050817) (lf 127553281785876) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1188972292462395396) (lf 3227973) (lf 134152767569976) (lf 1188972292462395396)) (node (lf 16174817425) (lf 13826023502) (lf 16174817425) (lf 16174817425)) (node (lf 1071978770998051014) (lf 98961684070444) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 9298276023513268551766) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 3309941) (lf 846770195682263082) (lf 12013723795)) (node (lf 135802102669463) (lf 1135043458626453624) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 819754093865517108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393785) (lf 14497079384) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627467) (lf 1135014318951071772) (lf 9002983993249698086980) (lf 12550627467)) (node (lf 68723570860077) (lf 1116978477548273692) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057693) (lf 131953878499386) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 1099000919121363032) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15101075617) (lf 927848737702264884) (lf 15101075617) (lf 15101075617)) (node (lf 11953940565910645915652) (lf 138546786959400) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 138553498501216) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 7305793440084505690132) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 93469628776486) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 1008906383028650038) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033081294923) (lf 918839882200645672) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 8855446073854818779212) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758603403) (lf 3277139) (lf 118760544075846) (lf 13758603403)) (node (lf 6863008549520194945170) (lf 981896882039767116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033618231379) (lf 1008911876090232876) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 891787499385962504) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 3441023) (lf 909828287046959160) (lf 1237015)) (node (lf 11511056563710617616424) (lf 112159850332176) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 66526963769429) (lf 7896134304032744914996) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283625) (lf 1004410481391730744) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12684861589) (lf 98966985670700) (lf 9003056061838852423768) (lf 12684861589)) (node (lf 139101174472861) (lf 9298023790048298139676) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135028616763637916) (lf 927847081992372288) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105591) (lf 115457848393736) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1089541) (lf 3457327) (lf 108863060230186) (lf 1089541)) (node (lf 129205167055019) (lf 107214866645050) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634004080183119200394) (lf 1080976068271767592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355549880548) (lf 9298140911126400680014) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 9731956875) (lf 3277149) (lf 120960775323736) (lf 9731956875)) (node (lf 11363716799950966136882) (lf 1135020366734786638) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48933972369477) (lf 1080977167783411756) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028083) (lf 945837291984273428) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14564139159) (lf 1080953530431176720) (lf 882808888305942588) (lf 14564139159)) (node (lf 32439015923739) (lf 1008885487811330064) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139083) (lf 864791189650931766) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 1044942872669577284) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 123156241842220) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 8265069172313467502620) (lf 1564847) (lf 1564847)) (node (lf 123709890961569) (lf 123158993305676) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067569) (lf 9002956938666584981512) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 127555295051826) (lf 10134560903)) (node (lf 11745452199) (lf 927848738507571264) (lf 11745452199) (lf 11745452199)) (node (lf 14832738507) (lf 1135030259721961512) (lf 14832738507) (lf 14832738507)) (node (lf 110016382146554406048989228) (lf 1117015860944044116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1187977) (lf 3342697) (lf 9002839861568947552294) (lf 1187977)) (node (lf 1098981675319574676) (lf 1080983768276009050) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51132995510293) (lf 1135043453861691436) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 12819333180) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878685320413320) (lf 927831143905607708) (lf 8117459212916736180292) (lf 972878685320413320)) (node (lf 9224227824150620029082) (lf 10469310492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555816989) (lf 8043744286519220420662) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727731888189) (lf 990907373118521426) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 4362346513) (lf 1008913530592428078) (lf 4362346513) (lf 4362346513)) (node (lf 614467) (lf 9298275991627431346204) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 16912449620) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 7748380189865518874644) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9731907717) (lf 3162439) (lf 115461338054716) (lf 9731907717)) (node (lf 131954281660560) (lf 14362632278) (lf 131954281660560) (lf 131954281660560)) (node (lf 8781650092016033906830) (lf 837769590141796396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 9150666047623862812768) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 3408249) (lf 846774593728774194) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 79167790317584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 7527136372163099492404) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 14764728412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 100066497314856) (lf 8117513257211776352326) (lf 1286173)) (node (lf 68723839311925) (lf 6863008536317934354460) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718491165) (lf 1135009369000935482) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664395965) (lf 1099000919389798492) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1368227) (lf 981891933230809140) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 837768490630152232) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 927853679062138956) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 8117450179329202356244) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 107763280150566) (lf 1335429)) (node (lf 31338833174537) (lf 1116992774085738550) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291179273090748661770) (lf 13690830888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 963883575726997582) (lf 1908841) (lf 1908841))) (node (node (lf 13758603397) (lf 3539285) (lf 134153707094086) (lf 13758603397)) (node (lf 8929061901273685835922) (lf 1080976073842098252) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020456222141603906) (lf 13825065004) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 1004418174752014344) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1499287) (lf 864780748316999696) (lf 9002956965054864048184) (lf 1499287)) (node (lf 12953526455) (lf 119856431841296) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930391) (lf 1008905279020630068) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238713) (lf 882808887433527356) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615939732) (lf 102265520603180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9298023808194401697948) (lf 117658213859356) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 778331) (lf 1008911876090396736) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 9127690248) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1122437) (lf 3277107) (lf 120957688315946) (lf 1122437)) (node (lf 1053937981793255562) (lf 1008908582051905594) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5167996997) (lf 1080977167783411752) (lf 5167996997) (lf 5167996997)) (node (lf 7181262891) (lf 9150666037728258162766) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222795) (lf 3440993) (lf 127558113624156) (lf 11745222795)) (node (lf 134702591025331) (lf 119859854393428) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327672045651) (lf 123151745450028) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028021) (lf 990873288258060308) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416360585) (lf 107212853018652) (lf 9002920938456868274236) (lf 12416360585)) (node (lf 103916399648939) (lf 9150548910053085855760) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 12214501430) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 990900776048754758) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269903) (lf 136350381572140) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 981870486714220572) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005191840) (lf 13825114190) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034785) (lf 101165002326036) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 107764488110136) (lf 13355835527)) (node (lf 16040452263) (lf 1008911880586788928) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 11677319212) (lf 5302214727) (lf 5302214727)) (node (lf 7584210991) (lf 8265123247394833252438) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 3260781) (lf 9002893904764476096550) (lf 3422724115)) (node (lf 65424633258023) (lf 1080987066810892384) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400518164) (lf 112161863598126) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 14966882372) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 981874339434151964) (lf 8560199085085080240196) (lf 6107144219)) (node (lf 35738222026805) (lf 1116978477548240924) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605901) (lf 8265006138411358617658) (lf 68725718605901) (lf 68725718605901)) (node (lf 68726792364093) (lf 122609640243282) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805813393) (lf 878301994975412276) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 105557411594280) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 136353804124246) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 8117396136133673811988) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9814001136677396004875) (lf 3342663) (lf 12617351228) (lf 9814001136677396004875)) (node (lf 32439284441139) (lf 15033720928) (lf 32439284441139) (lf 32439284441139)) (node (lf 7584096335) (lf 1008906378532012076) (lf 7584096335) (lf 7584096335)) (node (lf 16175194345) (lf 105012488036360) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182836931262867980292) (lf 3539321) (lf 7231970454783723536440) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 79170474672144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 12080283700) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 15571083368) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10478164998020239958042) (lf 1335336) (lf 9002956974950468698186) (lf 10478164998020239958042)) (node (lf 33538661785629) (lf 819740899725983772) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218715) (lf 112163071557696) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606779068) (lf 6789068426640514777096) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 30239724216359) (lf 1135006073083625524) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504854511682) (lf 1080962874132037672) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 134155989721284) (lf 963882476215369804) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326217) (lf 7748542319452104507412) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 945837292856688660) (lf 90117)) (node (lf 88859811120682653817520134) (lf 13087719478) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393151111) (lf 1116992771199516712) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 1135019264605585484) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3178833) (lf 118760409858116) (lf 11476787339)) (node (lf 102816619602099) (lf 16644595832) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583932433) (lf 102260219002924) (lf 7583932433) (lf 7583932433)) (node (lf 7852679219) (lf 127556167467103) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645553156100) (lf 3416479) (lf 7453367412465659838520) (lf 10182981059645553156100)) (node (lf 35737953558569) (lf 810727103401459728) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002144061571222) (lf 136351522422836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955257345633878072) (lf 16375513183) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12684861595) (lf 119857706909736) (lf 8117540285406610391122) (lf 12684861595)) (node (lf 106115557187741) (lf 9150422815860589019164) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103322218701) (lf 123158187999296) (lf 139103322218701) (lf 139103322218701)) (node (lf 1056863) (lf 93467615510536) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597575) (lf 3244331) (lf 120957419880486) (lf 1597575)) (node (lf 10920940896786378440712) (lf 12483584058) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 113813212455051) (lf 15033172008) (lf 113813212455051) (lf 113813212455051)) (node (lf 136905372803303) (lf 8265105228598277226574) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112160656146564) (lf 3211609) (lf 13556875338) (lf 112160656146564)) (node (lf 33538661834773) (lf 963883583041880142) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605092909203) (lf 16107044908) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867061) (lf 12819005460) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642887) (lf 927831143100301328) (lf 9003056044246666379320) (lf 14429642887)) (node (lf 16711622837) (lf 918813494458548240) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 7527109351664846848054) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 909834883244310596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 221207) (lf 112161125400620) (lf 221207) (lf 221207)) (node (lf 532543) (lf 138548935098396) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 8265123235300205346880) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 9002839845076273135624) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 103366038880306) (lf 13221666949)) (node (lf 1351139265865949226) (lf 1135009371618508858) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 59929625469003) (lf 138546787287080) (lf 59929625469003) (lf 59929625469003)) (node (lf 15772246187) (lf 1080981565829988436) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842263877932630150) (lf 3195235) (lf 16375513196) (lf 7600842263877932630150)) (node (lf 134702859493557) (lf 138551552344148) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133264076869) (lf 1008926169741606956) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135043461982863540) (lf 14966636582) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14564139169) (lf 878300893853155356) (lf 9002983988851651575868) (lf 14564139169)) (node (lf 138001394393243) (lf 9298167898639304491024) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 7896125297933001785398) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 1004423676739420234) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826967) (lf 11678277678) (lf 1826967) (lf 1826967)) (node (lf 17248559293) (lf 8265105201110486532124) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 136353267253326) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050873) (lf 115458653700116) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122313) (lf 3547567) (lf 120958627840056) (lf 1122313)) (node (lf 12953444497) (lf 13691543628) (lf 12953444497) (lf 12953444497)) (node (lf 113813078204559) (lf 837768490630152236) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 9298167937122211463254) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 3178869) (lf 7748434245155675324458) (lf 10403094675)) (node (lf 135802102669491) (lf 1117024662070427760) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151174) (lf 7084369478396991160372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577650871) (lf 14094426194) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 1080971123422527516) (lf 9002956971651933814852) (lf 14698127515)) (node (lf 33539064504349) (lf 85767544471580) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 12482936890) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792886373586534460) (lf 1044953867785855064) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1843361) (lf 918833290969448500) (lf 1843361) (lf 1843361)) (node (lf 11953940565911115702338) (lf 123151745122344) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 8929278100447367282850) (lf 138553095848026) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260675) (lf 7969840197942238478356) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 9002983966861419020308) (lf 155655)) (node (lf 127005338427527) (lf 963877534855512118) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 1080966172666970152) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 9298122895628379537484) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3342673) (lf 134153572876356) (lf 13624500363)) (node (lf 102816619585683) (lf 112161125466188) (lf 102816619585683) (lf 102816619585683)) (node (lf 1513271052682756112) (lf 12885426220) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16443662547) (lf 14966390792) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990677) (lf 3359103) (lf 882806689282687032) (lf 12147990677)) (node (lf 66524816023605) (lf 837748701165731856) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348821) (lf 8265060178308352278580) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456473) (lf 1004418177033715754) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12684894365) (lf 136350381572136) (lf 9003056058540317540434) (lf 12684894365)) (node (lf 139100906021021) (lf 8043645193033766928412) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232520908) (lf 918839882737614912) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 909407) (lf 107761266884616) (lf 909407) (lf 909407)))) (node (node (node (lf 1335443) (lf 3359023) (lf 101166478721066) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 927843788759089210) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410416439435) (lf 927853678659469352) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957033582820) (lf 8265123242996786741326) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5301723147) (lf 3440987) (lf 127557442535506) (lf 5301723147)) (node (lf 64325524332597) (lf 1008919579315667022) (lf 64325524332597) (lf 64325524332597)) (node (lf 1089990970752647314) (lf 1008918473160097836) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582389300) (lf 1004410478975811604) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14563860629) (lf 981891930814890000) (lf 7969876248729490063420) (lf 14563860629)) (node (lf 33539064487979) (lf 9298086833846011674640) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 9297996782744185028662) (lf 121510733439179) (lf 121510733439179)) (node (lf 9187586568371679461560) (lf 972885278027612228) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 86441664369572614215221262) (lf 117660831105068) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 8265060165114212745244) (lf 1581247) (lf 1581247)) (node (lf 6510321697) (lf 13690896460) (lf 6510321697) (lf 6510321697)) (node (lf 9445859000902036996286) (lf 7748515291257270468616) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764917767) (lf 3326265) (lf 115460666966066) (lf 4764917767)) (node (lf 61026049810471) (lf 918839888039215168) (lf 61026049810471) (lf 61026049810471)) (node (lf 59929625468997) (lf 1008926169741606952) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722466349) (lf 1080983764853276756) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187983) (lf 3178857) (lf 6936804525309719674918) (lf 1187983)) (node (lf 1098981675520925874) (lf 1135024766928781398) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 48933972254741) (lf 1117015860944044076) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 14966734898) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320429716) (lf 864780749122306076) (lf 9003056046445689634876) (lf 972878685320429716)) (node (lf 138001260044443) (lf 810733698323644444) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817045) (lf 1008906378532257846) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 1099000918181838922) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 107214061338670) (lf 2214830097) (lf 2214830097)) (node (lf 1597507) (lf 8855446047466539712540) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 15033172052) (lf 1876163) (lf 1876163)) (node (lf 17249018097) (lf 9932996628) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1188972292932182022) (lf 3260741) (lf 107764756545596) (lf 1188972292932182022)) (node (lf 12886327440) (lf 1335380) (lf 12886327440) (lf 12886327440)) (node (lf 999912930287337614) (lf 963869282075574316) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911023) (lf 8855446081551400173658) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 3342709) (lf 9002956957358282653738) (lf 14161207443)) (node (lf 100617327796375) (lf 7084252365015470014480) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 102266661453876) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440295513) (lf 14496292952) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14698111115) (lf 10939105320) (lf 990899677409542212) (lf 14698111115)) (node (lf 68723570860061) (lf 1134992876326191132) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556749) (lf 136351925076026) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224719069) (lf 1044956066809110620) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 319523) (lf 107214463991860) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 11677319208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 136355548954736) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 7453367392674450538516) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 97867675353126) (lf 1106053)) (node (lf 1035923583015338118) (lf 1008913531129298998) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 105558753935400) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 9298167931624653324364) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537279621) (lf 3293523) (lf 120959567364166) (lf 10537279621)) (node (lf 8929061901273753084066) (lf 1008918477656555596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 63227757764691) (lf 1116998268757737516) (lf 63227757764691) (lf 63227757764691)) (node (lf 16846315731) (lf 909801897895477256) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 3506559) (lf 8117513249515194957880) (lf 5838921751)) (node (lf 11511308765289750364200) (lf 113259361976336) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12691900407449987498068) (lf 8043708256622689763380) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956283609) (lf 1004411580903374904) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14832345237) (lf 107214463729708) (lf 1098999263142969436) (lf 14832345237)) (node (lf 139100905971869) (lf 112160655638556) (lf 139100905971869) (lf 139100905971869)) (node (lf 1135030266232406172) (lf 7896134310629814681664) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105583) (lf 118756383326216) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 111062083518506) (lf 1409359877)) (node (lf 129204361715851) (lf 963877535123947578) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058123378647646346) (lf 1117004865827602472) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 8855446074954330406990) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 3318163) (lf 127557845188696) (lf 9731956871)) (node (lf 11363716799950966136852) (lf 1135020368882270286) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327403610195) (lf 1135020364117164076) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641320629) (lf 1004418175557320724) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805747849) (lf 1080971122617221136) (lf 9002893916859104002108) (lf 10805747849)) (node (lf 67623924949035) (lf 1080943082922999824) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733373595) (lf 9150449851752004452406) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 107759388057668) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 123158389325868) (lf 1564833) (lf 1564833)) (node (lf 1581121) (lf 8855364982673246896156) (lf 1581121) (lf 1581121)) (node (lf 141302345474209) (lf 131955086458956) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658067553) (lf 91269397528596) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11946262578) (lf 11208302727)) (node (lf 11745452175) (lf 105564055699520) (lf 11745452175) (lf 11745452175)) (node (lf 14832738501) (lf 1117024657037197352) (lf 14832738501) (lf 14832738501)) (node (lf 110016824868412175078228012) (lf 1135030259721961556) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1319057) (lf 3178861) (lf 846767996659007526) (lf 1319057)) (node (lf 1098981675520925844) (lf 1080983770423492698) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 64327672045589) (lf 98967723868206) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 14966816828) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 927848736091652124) (lf 9002902928456405270596) (lf 1269787)) (node (lf 9224227824150619963546) (lf 918820090991149084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294605) (lf 8855401025763917086774) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329366109) (lf 1004423677276291154) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830161) (lf 1080971124630487086) (lf 6509830161) (lf 6509830161)) (node (lf 680003) (lf 98959536521256) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 119861129461846) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 9002758786880050085908) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 79174032212100) (lf 3211591) (lf 118759872987196) (lf 79174032212100)) (node (lf 131954281660560) (lf 14362894422) (lf 131954281660560) (lf 131954281660560)) (node (lf 6510207053) (lf 864791188308672556) (lf 6510207053) (lf 6510207053)) (node (lf 7584211049) (lf 9298240000213807661152) (lf 7584211049) (lf 7584211049))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 8117459203021131530290) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 783705503087001616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 9298023803242437673012) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 14967079004) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10478020867438799962132) (lf 107214597963816) (lf 9002956972751445442630) (lf 10478020867438799962132)) (node (lf 35738221912093) (lf 7084369465202851627036) (lf 35738221912093) (lf 35738221912093)) (node (lf 105181121531399715726983244) (lf 8043744288718243676218) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153060609606975708) (lf 127550597431391) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1400995) (lf 1008905283517022260) (lf 1400995) (lf 1400995)) (node (lf 125357547602052) (lf 864790088797028392) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443580645) (lf 8265069198701746569292) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 9002893894868871446548) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 108862791794726) (lf 1597573)) (node (lf 57728185999399) (lf 1116999922186387510) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233316286277107722) (lf 13825065000) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642281) (lf 981897974504915022) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85771571773572) (lf 3359063) (lf 115462277578826) (lf 85771571773572)) (node (lf 1482805) (lf 1135019267223158860) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 688172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 990866691188293640) (lf 2007157) (lf 2007157))) (node (node (lf 1761431) (lf 878307490117713936) (lf 8560280143281303289912) (lf 1761431)) (node (lf 136902151184567) (lf 123154966773776) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272279) (lf 1135006070466052148) (lf 15101272279) (lf 15101272279)) (node (lf 136905641107641) (lf 945859282216828988) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270363) (lf 107214866432044) (lf 270363) (lf 270363)) (node (lf 1135012671898730652) (lf 119857237147676) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778327) (lf 1135012667535818816) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 134149546344456) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 127554758180906) (lf 10000343173)) (node (lf 1053944578863022218) (lf 1008913531397734458) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241755211) (lf 1135020364117164072) (lf 6241755211) (lf 6241755211)) (node (lf 16040943819) (lf 9298239990318203011150) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 3490145) (lf 14764834908) (lf 13892706443)) (node (lf 103915996995733) (lf 123156241842260) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995624981) (lf 136347495596076) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641205941) (lf 1044916484390510612) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14563844233) (lf 89620667007004) (lf 7969939299124273365052) (lf 14563844233)) (node (lf 103916399648923) (lf 9298122862643030704144) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855771) (lf 117659958689846) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 108858899685446) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564827) (lf 138549404860460) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601568) (lf 1008892084881096732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564941984) (lf 117661569302606) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034753) (lf 103364025614356) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 108863999754296) (lf 11208417415)) (node (lf 16040452239) (lf 1008913531800387648) (lf 16040452239) (lf 16040452239)) (node (lf 7449731147) (lf 95663149137964) (lf 7449731147) (lf 7449731147)) (node (lf 7449731119) (lf 8855419057754612645974) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 3309933) (lf 9002956955159259398182) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 1080987068958376032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 11677630510) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 14966898758) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 981891931620196380) (lf 9002920942854914785348) (lf 6107389979)) (node (lf 35738222026797) (lf 1134992876326158364) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398229021) (lf 9150449853951027707962) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419804) (lf 1098993765584617535) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12953329821) (lf 837768497676632116) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 360488) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 138552827412566) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 8560117993903508357140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1171595) (lf 3162443) (lf 134153036005436) (lf 1171595)) (node (lf 92487031319406406334308386) (lf 15033983072) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6510206993) (lf 1116992771199516716) (lf 6510206993) (lf 6510206993)) (node (lf 17248952553) (lf 1826879) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182981046450943836164) (lf 3187075) (lf 7969840217733447778360) (lf 10182981046450943836164)) (node (lf 1515577) (lf 1134986279256391696) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 117659824472116) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943288) (lf 1564780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10478164998020038606868) (lf 1597480) (lf 990902975944425546) (lf 10478164998020038606868)) (node (lf 68723570810925) (lf 9150404801462079504412) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890977949) (lf 113262583201856) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548161054572732) (lf 7231790284410349322248) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 56628003282983) (lf 1135014320561684532) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027664488512300269574) (lf 1135006070465789992) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 981896874993287244) (lf 1892455) (lf 1892455)) (node (lf 3457291) (lf 9002920916466635718676) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 9002956945263654748180) (lf 155653)) (node (lf 88859811120685952352403462) (lf 918841538581725238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442498) (lf 1135007169977434152) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 8043744298613848326220) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3211601) (lf 120959433146436) (lf 13624270987)) (node (lf 100617462112403) (lf 16913031292) (lf 100617462112403) (lf 100617462112403)) (node (lf 7584096273) (lf 1008908577555300396) (lf 7584096273) (lf 7584096273)) (node (lf 7718199347) (lf 12818677855) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312403) (lf 3441021) (lf 7748515317645549535288) (lf 10537312403)) (node (lf 66524816023607) (lf 100065222246416) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061472918) (lf 138550545711156) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554793) (lf 16376389748) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14832345243) (lf 123156241842216) (lf 9002984000946279481426) (lf 14832345243)) (node (lf 139101174472891) (lf 9297996768450533867548) (lf 139101174472891) (lf 139101174472891)) (node (lf 123709890863261) (lf 131954281152576) (lf 123709890863261) (lf 123709890863261)) (node (lf 1007735) (lf 97865662087176) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1204363) (lf 3391789) (lf 127554489745446) (lf 1204363)) (node (lf 1400875) (lf 13087752250) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 16107044904) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803301) (lf 8855401038958056620110) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112160656195716) (lf 3277145) (lf 134153975529546) (lf 112160656195716)) (node (lf 64325524299827) (lf 981897979403911246) (lf 64325524299827) (lf 64325524299827)) (node (lf 1089990970954113218) (lf 16643981356) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305913909) (lf 9932890132) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905047) (lf 927848735286345744) (lf 1098979471933669432) (lf 14429905047)) (node (lf 16711688377) (lf 9298077826646756917264) (lf 16711688377) (lf 16711688377)) (node (lf 51133398278219) (lf 837769591886659638) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360920) (lf 1004413780731969604) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 221199) (lf 112163272884268) (lf 221199) (lf 221199)) (node (lf 516155) (lf 918820091528314908) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 8855446067257749012544) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 8560136001704948105224) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3424567) (lf 107764085456946) (lf 1105927)) (node (lf 164933992415277) (lf 1135014320964337722) (lf 164933992415277) (lf 164933992415277)) (node (lf 6241755205) (lf 981902372551442472) (lf 6241755205) (lf 6241755205)) (node (lf 1126030764498567338) (lf 1117010363385823316) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1187857) (lf 3260771) (lf 6936741474914936373286) (lf 1187857)) (node (lf 134702591025301) (lf 981902379597906006) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672078421) (lf 1117012562409111596) (lf 64327672078421) (lf 64327672078421)) (node (lf 1117027414004498612) (lf 12819185706) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14564139145) (lf 819744752848519196) (lf 8560280145480326545468) (lf 14564139145)) (node (lf 102816351084699) (lf 9150666003643397701648) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 9150503894947532996662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 1044946171204460618) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564815) (lf 13087653934) (lf 1564815) (lf 1564815)) (node (lf 12953526433) (lf 8855401011470265925660) (lf 12953526433) (lf 12953526433)) (node (lf 1892581) (lf 138552290541646) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 118757188632596) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1188959098322862084) (lf 3178821) (lf 127555697705016) (lf 1188959098322862084)) (node (lf 16174817455) (lf 13691805772) (lf 16174817455) (lf 16174817455)) (node (lf 131405532717199) (lf 864790088797028396) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 9150666042126304673878) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 3228021) (lf 9002812842170206535722) (lf 12013707411)) (node (lf 101717107859607) (lf 1135039058432458864) (lf 101717107859607) (lf 101717107859607)) (node (lf 103366625961301253300994070) (lf 100067638165556) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9150697582724241866934) (lf 14093639762) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 1116999920441557020) (lf 8117540277710028996676) (lf 12550627475)) (node (lf 68723570860085) (lf 981870486713892892) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057741) (lf 119859250413626) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067245789) (lf 118754504335448) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12953329809) (lf 918841538447507508) (lf 12953329809) (lf 12953329809)) (node (lf 11953868503918561476612) (lf 131948911886376) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876069) (lf 131956428636256) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 846758101054357524) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286727) (lf 3522845) (lf 9003001981259928535060) (lf 286727)) (node (lf 127005875298439) (lf 981884785264377910) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486466157489704943750) (lf 1135009369000722472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 8265123241897275113548) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537279627) (lf 3162451) (lf 111063962566726) (lf 10537279627)) (node (lf 133603213631667) (lf 112163272949836) (lf 133603213631667) (lf 133603213631667)) (node (lf 1513271053890715664) (lf 105558753935404) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 16443662515) (lf 1004400582565707784) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925125) (lf 3383707) (lf 9002893914660080746552) (lf 12147925125)) (node (lf 66524279119913) (lf 105562780467216) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 9298077846437966217268) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 1004418177570586674) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832378013) (lf 138549404860456) (lf 1098993765584830546) (lf 14832378013)) (node (lf 106115557138589) (lf 8265006121918684200988) (lf 106115557138589) (lf 106115557138589)) (node (lf 1008927827197264028) (lf 7896125303430559924288) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 115457138689183988937637950) (lf 108860778528776) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597587) (lf 3408175) (lf 103365502009386) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 927848738104918074) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226456770) (lf 112155823800360) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136355080093924) (lf 8855419053356566134862) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5301723143) (lf 3490139) (lf 14093746258) (lf 5301723143)) (node (lf 64325255864341) (lf 1080977171206242382) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929206034056095482002) (lf 1117004865827602476) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 891794096455729172) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416376969) (lf 1008895936393117712) (lf 8117450201319434911804) (lf 12416376969)) (node (lf 67624059232307) (lf 963849490866536464) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003542139091) (lf 105565330604086) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302006923448) (lf 1004421477313478724) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319067) (lf 119857706909740) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 927827290783072284) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095537184) (lf 117661435084876) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105473) (lf 9002893888271801679880) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 118759201898546) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 918841539252813888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793849541) (lf 1080987063388209192) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792233005) (lf 1135026961187029076) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731956873) (lf 3211625) (lf 7231952430489609371686) (lf 9731956873)) (node (lf 9002857885867424759956) (lf 1008926174237950042) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 1135030259721961516) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121147479) (lf 12819300408) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878684649324680) (lf 10940022812) (lf 1098981670956924988) (lf 972878684649324680)) (node (lf 7010609527555859234970) (lf 819740897712603164) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555817037) (lf 1116992771199762486) (lf 53332555817037) (lf 53332555817037)) (node (lf 9298289549712696230074) (lf 972892974609006674) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346525) (lf 963877534318641198) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 9150593952646429409308) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 16107044948) (lf 1876131) (lf 1876131)) (node (lf 17249018081) (lf 134150351650836) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1188972292932182020) (lf 3293509) (lf 108864268189756) (lf 1188972292932182020)) (node (lf 16107700398) (lf 1597524) (lf 16107700398) (lf 16107700398)) (node (lf 1071978770998050958) (lf 1008905279020367916) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 9150593986731289870426) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 3252619) (lf 9003001993354556440618) (lf 12013756563)) (node (lf 135801968418983) (lf 85771570872336) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 9297996781644673400884) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926621122617) (lf 14967046232) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14698373275) (lf 98966985670696) (lf 9003002007648207601732) (lf 14698373275)) (node (lf 35738221977645) (lf 95667980976156) (lf 35738221977645) (lf 35738221977645)) (node (lf 51132995575837) (lf 138550948364346) (lf 51132995575837) (lf 51132995575837)) (node (lf 141304224719037) (lf 120953527591004) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 352291) (lf 963877534721294388) (lf 352291) (lf 352291)) (node (lf 125358017388738) (lf 1135002771930857512) (lf 125358017388738) (lf 125358017388738)) (node (lf 7852630117) (lf 138554572243056) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 7748515297854340235284) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 101166210285606) (lf 1138821)) (node (lf 1035927981061849222) (lf 1080963977066709046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979607051) (lf 1116998268757737512) (lf 58829979607051) (lf 58829979607051)) (node (lf 15503777959) (lf 9150666036628746534988) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758505093) (lf 3375445) (lf 127556637229126) (lf 13758505093)) (node (lf 8929043885775664726162) (lf 1008918479804039244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 63228026200147) (lf 1135012667535654956) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315699) (lf 1004413776705437704) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237139) (lf 734172510832263184) (lf 8560235107285029503032) (lf 1237139)) (node (lf 106115288719541) (lf 9664364560) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054346977364) (lf 8265069185507607035956) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 141303956283577) (lf 1004418177973239864) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719730837) (lf 100066497314860) (lf 1099005860212736104) (lf 121508719730837)) (node (lf 864795044787683484) (lf 113260167282716) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1826911) (lf 9150512907644345892928) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 120955406614536) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 115460130095146) (lf 4630585349)) (node (lf 837765199679471754) (lf 981886984287633466) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478159274122) (lf 1135019264605519912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 9150593980134220103758) (lf 7315742795) (lf 7315742795))) (node (node (lf 11745239183) (lf 3375457) (lf 14496399448) (lf 11745239183)) (node (lf 103916265447603) (lf 117660831105108) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972369429) (lf 117653516222508) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576181) (lf 972858889748545556) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416458901) (lf 1135014318145765392) (lf 8560181066288524214332) (lf 12416458901)) (node (lf 94905178124558541550665754) (lf 1116971880478834704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139035) (lf 112162400469046) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 1099000917779185732) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 131952334995500) (lf 1826977) (lf 1826977)) (node (lf 11806208975238779568160) (lf 9150512887853136592924) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564942040) (lf 136353133035596) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067521) (lf 93468420816916) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 134152364916786) (lf 13355786375)) (node (lf 16040452267) (lf 107215269298240) (lf 16040452267) (lf 16040452267)) (node (lf 120960038027460) (lf 1135043453861691432) (lf 120960038027460) (lf 120960038027460)) (node (lf 1957999) (lf 1135039055815114836) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 3195245) (lf 9002857875967457067046) (lf 10805715081)) (node (lf 1499191) (lf 1135026963804553306) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 6863008546213539004462) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 13154902084) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378259) (lf 89620667334684) (lf 7748542345840383574084) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 85767544438812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605909) (lf 105565599039546) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 1044950569250971730) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6510092321) (lf 1135014320159031342) (lf 6510092321) (lf 6510092321)) (node (lf 1614019) (lf 100059182366760) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 123159664394326) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 7231952420594004721684) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1138699) (lf 3227975) (lf 120958896275516) (lf 1138699)) (node (lf 16107700368) (lf 14631067738) (lf 16107700368) (lf 16107700368)) (node (lf 7583948877) (lf 12214255660) (lf 7583948877) (lf 7583948877)) (node (lf 7584194665) (lf 9298276029010826690656) (lf 7584194665) (lf 7584194665))) (node (node (lf 1220629) (lf 3449251) (lf 990889781804892210) (lf 1220629)) (node (lf 9076653869361651925142) (lf 837748699420753936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 112162266251316) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926621024345) (lf 15570821224) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10478164982626875818004) (lf 102265520603176) (lf 9003002008747719229510) (lf 10478164982626875818004)) (node (lf 68723839311917) (lf 100066027552796) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121531399715324264476) (lf 8265123232001670463546) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1153060609606975676) (lf 134155384815724) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1466531) (lf 1080962877555081268) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 12080021544) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241477) (lf 9150512914241415659596) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 7748524305053594992660) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 111061815083046) (lf 1138823)) (node (lf 57727112241161) (lf 1135007172595253302) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 688168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044900) (lf 1008919572671791182) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 918820095555354756) (lf 3408215) (lf 118760812511306) (lf 918820095555354756)) (node (lf 33538930286643) (lf 1135019269370642508) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020455122562727954) (lf 14362001452) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867123) (lf 1004423672310235144) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 10939924496) (lf 990893080339775544) (lf 12282159251)) (node (lf 16711622839) (lf 131951059927056) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 8043744285419708792884) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185305) (lf 1004418178241675324) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 270359) (lf 105564055535660) (lf 270359) (lf 270359)) (node (lf 1135011022429913244) (lf 123155772080156) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 778319) (lf 8043744292016778559552) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 6936804508817045258248) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221568645) (lf 3326259) (lf 11409391658) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 1080966176089964602) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315497035) (lf 119852807913512) (lf 7315497035) (lf 7315497035)) (node (lf 16040943787) (lf 9298276019115222040654) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3514795) (lf 134155183489116) (lf 11745222791)) (node (lf 134702859460787) (lf 123158389325908) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135158341) (lf 138546787287084) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 81371108990996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14564139157) (lf 107212853051420) (lf 9002956967253887303740) (lf 14564139157)) (node (lf 138001394393267) (lf 8265123208911926280208) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407790235) (lf 123157516910646) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 1099000917913403462) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826971) (lf 138551552344108) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705568800) (lf 1116978477548601372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564909216) (lf 119860592590926) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8657969249) (lf 107762072190996) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 111063023042616) (lf 13355901063)) (node (lf 131403384971407) (lf 1080969474624847936) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449731143) (lf 1008901980485435436) (lf 7449731143) (lf 7449731143)) (node (lf 16175194347) (lf 9150566962934502342742) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422740499) (lf 3285391) (lf 9003001991155533185062) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 1117015865977405536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 123156980039726) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 13557555274) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 1008895937198424092) (lf 7969939303522319876164) (lf 10537361555)) (node (lf 35738222026781) (lf 819740897712635932) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 9298023806540972556346) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 1098993770618060882) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15100813469) (lf 864790095440904244) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 112155286667304) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 123159932829786) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 828743702544842772) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1269899) (lf 3195211) (lf 108864805060676) (lf 1269899)) (node (lf 92487031301390908245950482) (lf 16107462768) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583948817) (lf 864793387331960876) (lf 7583948817) (lf 7583948817)) (node (lf 140753663541480) (lf 1564767) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182981059645553156114) (lf 3219847) (lf 8560136028093227171896) (lf 10182981059645553156114)) (node (lf 35737953558581) (lf 9664036880) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 119858847760436) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950812216) (lf 884831) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020239958036) (lf 113260637044776) (lf 9003002010946742485066) (lf 10478164998020239958036)) (node (lf 68723570810909) (lf 7084387479601361141788) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766861) (lf 12885590080) (lf 139103053766861) (lf 139103053766861)) (node (lf 1153060609204125884) (lf 7748299118475156291592) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 56628003266567) (lf 837769597188259894) (lf 56628003266567) (lf 56628003266567)) (node (lf 12027736546106338197510) (lf 864791188308672552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 1008918473160163404) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 7969939277134040809492) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 548869) (lf 3375389) (lf 8117540251321749930004) (lf 548869)) (node (lf 100617059360903) (lf 927848737836482614) (lf 100617059360903) (lf 100617059360903)) (node (lf 963883583311200390) (lf 12482723880) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 8855401037858544992332) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476885643) (lf 3244369) (lf 127556503011396) (lf 11476885643)) (node (lf 133602945179827) (lf 927853684363739212) (lf 133602945179827) (lf 133602945179827)) (node (lf 1513271053890732108) (lf 1116994970222805036) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 16577896691) (lf 12818907144) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 3506557) (lf 8117450199120411656248) (lf 12147925139)) (node (lf 66524279136297) (lf 819734302656217104) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 918833285667848244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554777) (lf 1004418176765280294) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121508719730843) (lf 123158389325864) (lf 990907373990936658) (lf 121508719730843)) (node (lf 103916399665309) (lf 105563585773596) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103322218653) (lf 136352327729216) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 101164197019656) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1335435) (lf 3457325) (lf 11140956198) (lf 1335435)) (node (lf 32438747504683) (lf 918836589504331834) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410282221707) (lf 16643981352) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621465828) (lf 9150548944137946316878) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3154255887) (lf 3359067) (lf 118761349382226) (lf 3154255887)) (node (lf 64324987412501) (lf 981897981551394894) (lf 64324987412501) (lf 64324987412501)) (node (lf 981902380672499858) (lf 16912449580) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329169461) (lf 14966489108) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659209) (lf 107212048072720) (lf 7453367414664683094076) (lf 10134659209)) (node (lf 1116998273120780468) (lf 927820693713305616) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608357357961242) (lf 8855274924974350483510) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 945863680263340100) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778267) (lf 113260637044780) (lf 778267) (lf 778267)) (node (lf 516151) (lf 7896125283639350624284) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 9298167925027583557696) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 846751503984590856) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 108863597101106) (lf 2617319431)) (node (lf 1433647) (lf 12886237248) (lf 1433647) (lf 1433647)) (node (lf 7315497029) (lf 1008923970718318632) (lf 7315497029) (lf 7315497029)) (node (lf 68727060930637) (lf 1135024762163740756) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1224996691971784712) (lf 3309923) (lf 6936777503711955402790) (lf 1224996691971784712)) (node (lf 134702859460757) (lf 1008923977362178134) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133264076821) (lf 1135026961187029036) (lf 51133264076821) (lf 51133264076821)) (node (lf 1135041812513980596) (lf 14966669354) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 828750302433935496) (lf 878301993364799516) (lf 9003002003250161090620) (lf 828750302433935496)) (node (lf 138001260109995) (lf 9298239956233342550032) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 7896134305132256542774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 111057922941002) (lf 16846250203) (lf 16846250203))) (node (node (lf 8191210140627507527822) (lf 918841538044854318) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 17248559289) (lf 8265123215508996046876) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 14362001492) (lf 1925349) (lf 1925349)) (node (lf 17249050849) (lf 120956211920916) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740061023700435124228) (lf 3195205) (lf 12348915768) (lf 9740061023700435124228)) (node (lf 16174669969) (lf 13825761358) (lf 16174669969) (lf 16174669969)) (node (lf 131405532684431) (lf 12080021548) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943791) (lf 9298239994716249522262) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 3277173) (lf 8117414162626811232298) (lf 14161191059)) (node (lf 135802102669479) (lf 1135039060579942512) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 7527091336166825705524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 14966997074) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 8560262135479863541828) (lf 14698111123)) (node (lf 33539064438813) (lf 1008892084880769052) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555702301) (lf 123157785346106) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245757) (lf 122610042896472) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813457) (lf 927840490224205876) (lf 15100813457) (lf 15100813457)) (node (lf 11953940561512599404548) (lf 136347495268392) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315726437) (lf 136354475212896) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 9002857866071852417044) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 9003056024455457079316) (lf 155659)) (node (lf 819750800901554310) (lf 981891933365026870) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 12885426216) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 9298140910026889052236) (lf 16040911015) (lf 16040911015))) (node (node (lf 13758505099) (lf 3195219) (lf 115462009143366) (lf 13758505099)) (node (lf 133602945163411) (lf 963882483530252364) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728595) (lf 981890277923356716) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1004403881100640264) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 3408255) (lf 8117477220718175928376) (lf 810733704834072708)) (node (lf 66524816023593) (lf 8265006115321614434320) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769431) (lf 927840484922605620) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 1099000916571226162) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121508719763613) (lf 138551552344104) (lf 9003002018643323879512) (lf 121508719763613)) (node (lf 139101174472885) (lf 9150449837458353291292) (lf 139101174472885) (lf 139101174472885)) (node (lf 1135030266232520860) (lf 9150503900445091135552) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 111059801817096) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 107763548586026) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 102265520816186) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043708269824413548682) (lf 1008918473160097832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880550) (lf 9150566958536455831630) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 5301985295) (lf 3539291) (lf 134154512400466) (lf 5301985295)) (node (lf 64325524299797) (lf 1080977173353726030) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133264076883) (lf 1135019264605519916) (lf 51133264076883) (lf 51133264076883)) (node (lf 112434676543674628493180980) (lf 909808494965243924) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14563860617) (lf 1008913528579162128) (lf 8560172059089269456956) (lf 14563860617)) (node (lf 67624059232299) (lf 981863889644453904) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733439131) (lf 7527136373262611120182) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854496202495295672) (lf 990899676537126980) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319063) (lf 119859854393388) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 7896134290838605381660) (lf 1564855) (lf 1564855)) (node (lf 141302345474265) (lf 119860458373196) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067577) (lf 909801898767892488) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 120958225186866) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 927847087293972544) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758980293) (lf 1117015860944044072) (lf 13758980293) (lf 13758980293)) (node (lf 110016824881924623630630988) (lf 1080987063388209236) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10805715081) (lf 3309929) (lf 828753598149492774) (lf 10805715081)) (node (lf 1098979476296319124) (lf 1008926176385433690) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327672045637) (lf 1117024657037197356) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147447) (lf 14966784056) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320429704) (lf 13087506460) (lf 7748524331441874059332) (lf 972878685320429704)) (node (lf 9224227824150620029098) (lf 864776894657396764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057755) (lf 1135007169977679926) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 1004421478253002834) (lf 2072701) (lf 2072701))) (node (node (lf 6509830173) (lf 981891932828155950) (lf 6509830173) (lf 6509830173)) (node (lf 581699) (lf 9298167905236374257692) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 16643981396) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 7231871355800711905300) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9731907719) (lf 3342661) (lf 111063291478076) (lf 9731907719)) (node (lf 16107552912) (lf 14362001443) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998018190) (lf 1135006070465789996) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8855513644349823500462) (lf 9298167939321234718810) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 3375481) (lf 9003056036550084984874) (lf 14161240211)) (node (lf 135801968418967) (lf 8264843985735028801552) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 105565196386356) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 14765514844) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8043618171440365453450) (lf 107214463729704) (lf 1098986069003436100) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 98966515908636) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 9298077849736501100602) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224522429) (lf 122610311331932) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 417827) (lf 981883680853491747) (lf 417827) (lf 417827)) (node (lf 112163408068740) (lf 819754091852234792) (lf 112163408068740) (lf 112163408068740)) (node (lf 7315693637) (lf 138555109113976) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 7969876226739257507860) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 103365233573926) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1080971125167358006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918146) (lf 1135012667535654952) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9076870068535266164902) (lf 9298276018015710412876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758603409) (lf 3490133) (lf 13288439878) (lf 13758603409)) (node (lf 8929061900174174208146) (lf 1080976071694614604) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 63228026216531) (lf 13690830892) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 945830694914506760) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237127) (lf 878304191582781456) (lf 945857084065988664) (lf 1237127)) (node (lf 12416639157) (lf 117657408552976) (lf 12416639157) (lf 12416639157)) (node (lf 1549304248486510676) (lf 981883680853753908) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 136905641238745) (lf 122607895412792) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14832607389) (lf 107214597963820) (lf 14832607389) (lf 14832607389)) (node (lf 1135012671898730676) (lf 10469670940) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 794719) (lf 9298086860234290741312) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 127552476479496) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 118758665027626) (lf 4630683653)) (node (lf 1053944579064422562) (lf 981891933633462330) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1679437) (lf 1008919572671741992) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 9298167932724164952142) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892722831) (lf 3408225) (lf 134154915053656) (lf 13892722831)) (node (lf 101716973740181) (lf 119857706909780) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995625029) (lf 119852807913516) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 1004421474092253204) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14563942549) (lf 89620666974236) (lf 8117477222917199183932) (lf 14563942549)) (node (lf 94905178124558541550600218) (lf 1134986279256752144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 113261912113206) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332443) (lf 1004418178912763974) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269911) (lf 131954482479148) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601592) (lf 9298086840443081441308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1013431976714764448) (lf 138552156323916) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658034801) (lf 97866467393556) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 103366441533496) (lf 11208351879)) (node (lf 11745419407) (lf 981890282822516800) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 837765192095219756) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1135043453861691476) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 3244397) (lf 7748515307749944885286) (lf 1204243)) (node (lf 31339772796967) (lf 1135026965952036954) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 105564793733166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130775) (lf 13154115652) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 107212853379100) (lf 8117477227315245695044) (lf 3959660571)) (node (lf 1548349) (lf 1008892084880736284) (lf 1548349) (lf 1548349)) (node (lf 51133398294557) (lf 864793388674187322) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 115455969452114) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319069) (lf 819754099167117364) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 102258474057768) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 131955757547606) (lf 1990891) (lf 1990891)) (node (lf 9482761497348356702400) (lf 7748461254658811691028) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 5033517067) (lf 3260743) (lf 127555966140476) (lf 5033517067)) (node (lf 1466419) (lf 14631329882) (lf 1466419) (lf 1466419)) (node (lf 5302231057) (lf 100061195714604) (lf 5302231057) (lf 5302231057)) (node (lf 13577380161132323242088) (lf 9298276037806919712880) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 46732801187861) (lf 3506553) (lf 9003001997752602951730) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 9664004112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 113261777895476) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 15570108511) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85837127663781805736280084) (lf 105564055535656) (lf 8117513259410799607882) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 7527091322972686172188) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890977997) (lf 9298167921729048674362) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445872513900345000124) (lf 81372987424776) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 1080971125033140276) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 98961684070440) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 9298086866831360507980) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 9002902902068126203924) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3522857) (lf 115459861659686) (lf 1204359)) (node (lf 57728185999369) (lf 1135014320695902262) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416455883) (lf 14362001448) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040680) (lf 1080977167783460942) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112159850840196) (lf 3424599) (lf 120959835799626) (lf 112159850840196)) (node (lf 31339638579221) (lf 113255335444515) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605361377491) (lf 14630469676) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867109) (lf 74774039224328) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429642899) (lf 13087408144) (lf 9003002001051137835064) (lf 14429642899)) (node (lf 12953526453) (lf 136349106503696) (lf 12953526453) (lf 12953526453)) (node (lf 16711950553) (lf 8265123228703135580212) (lf 16711950553) (lf 16711950553)) (node (lf 141303956185273) (lf 103361341546556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270351) (lf 1335340) (lf 270351) (lf 270351)) (node (lf 1135012671898681500) (lf 131951865233436) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1843423) (lf 8265105220901695832128) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 7231952413996934955016) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1220741) (lf 3375413) (lf 134151828045866) (lf 1220741)) (node (lf 59927477723179) (lf 1080971125435793466) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132458688581) (lf 123151745450024) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 981902372551442516) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706439) (lf 3539297) (lf 15570141288) (lf 13892706439)) (node (lf 134702322573461) (lf 131954482479188) (lf 134702322573461) (lf 134702322573461)) (node (lf 46734814781461) (lf 1008923970718318636) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 1099000914557960212) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416458889) (lf 878297595318222876) (lf 8117540273311982485564) (lf 12416458889)) (node (lf 103916399583387) (lf 9298140877041540218896) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 131953610063926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 1004418179181199434) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237135) (lf 878300895061114926) (lf 1237135) (lf 1237135)) (node (lf 12953559225) (lf 1134992876326518812) (lf 12953559225) (lf 12953559225)) (node (lf 942183) (lf 123159127523406) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 108861583835156) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 115461069619256) (lf 13356032135)) (node (lf 131403384938639) (lf 1080971125838446656) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 1116988373152940076) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 9298140915524447191126) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570453523) (lf 3482023) (lf 6936777505910978658346) (lf 5570453523)) (node (lf 101717107957927) (lf 1135030262339436640) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 1135002771931168814) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 13556768842) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 1008913529384468508) (lf 8117513256112264724548) (lf 10537361547)) (node (lf 68723839311931) (lf 864776894657429532) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767885) (lf 112162668904506) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792889672121417788) (lf 1099000918718709842) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319057) (lf 12080930868) (lf 1319057) (lf 1319057)) (node (lf 55531042086981) (lf 113254932512808) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 131956025983066) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 9002839851673342902292) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1400971) (lf 3244363) (lf 111063828348996) (lf 1400971)) (node (lf 92487031319405306755432466) (lf 16107724912) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7584096333) (lf 12482723884) (lf 7584096333) (lf 7584096333)) (node (lf 1990771) (lf 107764958093380) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645083369476) (lf 3375485) (lf 846777892263657528) (lf 10182981059645083369476)) (node (lf 31339772813353) (lf 1080943082922672144) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 123157382692916) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643491687329514818043960) (lf 1826924) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361557) (lf 13086916648) (lf 9003056054142271029322) (lf 10537361557)) (node (lf 68723570745373) (lf 102265050841116) (lf 68723570745373) (lf 68723570745373)) (node (lf 121510733389981) (lf 117660629778496) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056891) (lf 9002677715489687502856) (lf 1056891) (lf 1056891))) (node (node (lf 88858040197222780681601030) (lf 864791194952532022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504384708614) (lf 12214255656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 1080976068271833164) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 8117513229723985657876) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p39525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4582972c16b0162071a971c7b90b364b7424888a71152243448188b5113a498c0ce84e6a5c31ee42888563258e073c45f880d02ed4b7e3dc8511258e073c45f8175101b218c40652bd83aa4af296ec15b0e72124429352db83be051a96cc741069d4b5e94f90811f7a12ec8424c478a22143462343f3807a0fca96ac5a30b3e1482969c60b0c594b4632f865d0bc54b3e1d7811905e14b360ae802ea597073c2b185970f72498c37c92c9917223ce47a88f2a58f165c0e785630b594b163058628a587096433c826ca4d73fcc8b484b522c5436e806916d097e462286cc7910f321dca643c3cd006e03fc93583e889531a5c2544b83990e2e3c5c1835b16d13f4e7e990db097e4362960cfe7227a12fc89944a981e212a295fc7c524364a9c2f152bd8b2e1f042d692291805356e1ec86430bc5321e6ad8c9306ba321a95dc03f23c14ae62e9802304290fd602083f486a30eb41a852b7835a06dc0a352b5836a070c0a352b3a54a4ac60eb81b703314abe07384aaa55b1e4c3bc52ab80a60852954c5a10b461292953c6130c1e1eaa13ec1ef04f94a960eb81469ab70d9c1b98d5aa5470f6c07384a8a5431d041a8529fa53e3f0c25b8fc6a53f134425f90a8a4371f1490d529d8f920f2294dc3db09514a660349297919e1fde45987f6a52b077c0a7529382320bda948c3d70c1210228a9d15308b2456a947c1f10c160842946c3ab03c20e3c1e44353875a0d4a945c3ad0e820d4a944c643011608ea943c7af0d461d72942c5eb0c414a0e33586670bc5145e26e851687cb0f341f245bd8fa216f2940c5eb07d149fe3cc878f0e5949f63d8875ca4f7046c2815279875a1a243468354a4ef06b40db8148a4eb17bc1f5486d916621b2939c1ad036e053a938c8b3100549be33d86790f5549b63b886c2a4d721bc402c855100949a62e785d10e9946ce30a91b2a4cf03dc0bb52658f3e1e6c3cc820905f206fc130420b8f3e1e6c1058260a4c714442d6446d8b3e02dc236526187561f540f483c8a4bf1f542dd525d8f921de292dc6590752029c12643bb8f660e8c0ea8375077549663da83b8a4af0f3422385ef07cd49562f687550ca51ffe41a87fea4a748c43e187aaa4a30f5c2d285a30819492e3ea924a8e3f1c3438f87aaa49f133407f524d84c202140608430906b23ec41a4cab995619243258e12995732ac3238ccca497167c0f485bca493416410c901882a342242f6908a829b05340d78150a48f03c425642db874e0b6a922c03507ce0194921c7f110cd48961d19224a48300d41f3523f810210ba91ec16302be10ba91dc5a3237600bc0ae81c6a473215c415c90d105548de45b88099206202291ac1e12467046c0a752318e7a1cec2f140a58c7619ba050c0a1002a0292109c1f1042548be0408430a36707c48d9522d8e7e16043bc51d58b4a03048ea522b810210ca914c85f117722f445d5227874e0c0c912c1d50779488e0ef81490102488601f80e1005d487e08c81e10632053a90ec3ad0e92486e32e87aaa43316841d6874b0f550fc602183f0a42f1a5c0788294a42b1a1c2f186d50d89484e15384d501b20402908c603009a0ffa3f8c8fd0fe1483e01f8191021d483602480688e5f1d043d5472b8e5e1e4439548d78f8a1dca3f0c73f0ee5194643486750fc2235c328520b8fb62192904c75309a61aba903c03901a2027a902c1d70295480e04d817f0312071a900c33f038d47fe43491fd91da235a8fdc18b019e026a8fcc7550d5d47de2fe91f58cea187a8f9c6e3024a0bd243dc87b11f621928f8c01d002a01ca8f7c133024e071a8f6c5f1006e13541f543f588a60fd28f5c6950e960a5a8f4c6e3024a140a400c8dd1001479e38287110f5547963808843121a23ba8f1c73f0a85478603f809aa3bf07cc7c151dd8b3e16f28edc43d000d4766385871d0f55472e1ec91caa3af182c172805b0429472e321808b0861038e03f82510471038607180e1038d20568e58814a3ab19b423651d38b4a19b423851c5847e40e23bed033047e41ba1f7c3d507dd1dee3bd878f0ef946be0fa82bf235d001e00380032389474608c8317028d205e2d2846c8fdb1fb440b51cf84a209ba8e6c8fb10f521c61ea83f48fb71f6c43851cb91f6232a440c3d51101472631b86352065208647d8820a38f21cc43e48918236071a425c7ed10951f963f28890919b001c00085fd07f91f7e3ef88cc90731f9441c48738fbe21ca8e2c6350831470e1ea83f2a38317cc2fa908a910317dc1fa47e98fd222028dfcfbd20b20b04835483791f62052411c83711da208a8dec0e7021d46ee08f8123005d46e6090811d005d46de08b8115005d46d639f81630a8546ce02f8214a363168420f846c835306a40d28735066e1d7c60ac84d121a23fa601c3a307751b2615b80e505291b0e36485c90d852ff65fe830b05fa0c246014bfd97fa34cc17f8c1497fb0c041868bfca35f03943468294a35b075c08c814ea353057c0b18432a34f1e543c983d707b211c28d2d1a5234e46a483d51a5a34a0aac14e9054a3571e5c3c7816106a146a61509042a2730f6c1ec83d5226644e489e9147087e149454851a7a0ae469683482a52081468e6d88485162146866f284811639467e23f84751b7d467602b805b038d46660209198a33700fc0875199889e0fd28cbc1d50771) (ReplayFast.packedGroup 6 0x4d6e08c82f4a6b305b42a253579012203a9aac80d12114d4e0ad8739066d4d460ad8528a69f0414017534d836206fc0a4534b8c164d260298212a68f06fc0a548479016211a9a2c41f0a814d0e0cd8336a683198c33e533f8c16084a99ed32318054cee3da8c02a673058c2a253378c2a102a99ac7330a514cce20f8544a663078c2dd532f883e47520d4c7350ebe06a447f882b04994cb60ee85850b754cae0b6874b0a894ca60e693278f7e300a992c57b0b754c8e3fe885ea64307543e08c03048321644128240a61b161c986531f8f82300a98ed23702f14c6e0a6931982320c9a98bc0b725e94c562f9862ca627055c0bc53118102028a470c86111c14c3e0f385baa61b07742dd530b832e16ea97fc05100e54be60ac87330922149a972c3bf073d4b8e32d824ea557182c95552df8bea182431652dd8fca21aa965c7330a4d4afe46e878ca52706fc0a7528191ba22da93ac1e323b949ae0ee91dc8ff721b43fd5263918622d2028c04f00a2071a3f3c7e70ff520a64148908a4bf198423752598be24bfa927c6610cf949360788697052d4916009801f021d488e1ec9222a48307c495f425f8762097a901c03f2405489e36692e2a437158c96f5213875e4a4a904c3cd248947ee1ec924ca32f07c497c49138a224b2a488cfd124d5243e019924e921b1ee4931490b8bda4822481c1cb018d24062d092e491fb166496e48fb806a4a0247ac73d243523b62cf925e91cf0e8c92c48df879a49d245ec3cd248122ce3e09226915b00e48fd441d806e484a071c1f301c50ef61d183bc849b0ea4126422b83da08aa116c1ed04590ffe1e8841c87f30f3c1fc43a7879e0ffa16ec3a705b9080e0f58202840307ac10041ff83d607fa102c1eb0409093e1d4824e88330f4420c428183de0a0213fc1ef04fd09ee0f7827a90c70e8c8cb43b987460ee21dbc3a3076d0ed61d183b487cf0f341f343e3879a0f8a1f5c3cd07d5126e1e9849a87f70f3c1fd43fd879e0ff224cc3d3093114a62cc852890c3218c430483390c620ca414c8631051207e431881e835722f40d54897917a225a405c8bd1015215645e88ac8ffb22f43fe401190aa00423fcc8550ff120f642a883c8fcf22cc3f348939166224a03cc8df00f120c646f8830904f237c413481d91be2072420c8f51081227e47a889e91bb240c48048a9920622a2427c903109d209648188249187243446148a7921a229a44dc90d11352136486884c9087243442148c991ba239a458c8dd1161229646e88a490932374424488791da221a43fc8ed10fd228e47e88a2910b23f4442481391f6204a3ecc8fb0fb1223647d888c8f1b243c3c648c792261e32462c9110f19230e485878c8b8723142e148c19186170a409c8c10b85204646485c28ff7231c2e141ab902606aa3f5c811035501e63fd807880231fac00847e78fce00423f1c7e300211f763ee80108fb31f640084335874a0cd219bc3a5066d149e2cc852689c7166c27144e78b36139a272c59b09c913a62cd84e888370f4420d441787a2105a24ec3d3093916b62cb85aca5fb07cc97e50d783aa435a96cc3ad25b10fce1ea83f2a3c716848f145bd8b3e16f294ec3ab25394ab63cd92aca55707c495543f587aa0fd293dc5a324f5356e0f98d5aa5430eb495052af87b64aba946c31f251948963e09224841702f4105523d87b248f291fc3d9247d491e34b9246a4570f6491551ed879a47b28f5c1f523d548be1ec922ea4230f3c90843f187aa0fc2984c5f5238546d62c091b484c30ec413044718b4a11c211ac1f3046908e60f98238846f07cc11b519987b2466229fc5a10a7d0fb61ea83ec886b0f6421a442f87b210ba216c3d908591b260fa86c888d7169423544698b4a11a2237c5a508dd0bce1d782f285ef0ebc17b42f9875e0be2252c3db09490d561d68354869f0eb41a7434d875a0d3210ac1f1042908460f88210842f07c410b423b83e608ea148c1f505210a560fa8294895b0f6c25644a787b6129a107c1f1041d102e1eb840a8a0f168c28345058b461412281c5a30a050bc61d782f085eb0ebc17a429983ea0a62149c1f505250a5e0fa8296847b07cc11e440d87ae1032204c3d7081110161eb8404880f0f5c203443187b210c2219c3d9086512ae1ed84aa89ff168c27f45018b4614021e4c3ab079116e62cf85b8a5eb19848d845478b42151a2a1c5a10a8515062d085408a8b16842a251a987b246a22dbc59f0b6d16d62cf85b48b77167c2dd52b987ae4bd28aec31d22b94aa61ed92a8a51307cc94445e18bc24ae28f4c5a323d1485e0fa9216a3e70ebc8f951d783e2475a440c04311014c1e0e580c7034a05ca407c80f03554c1601b83e8900722cc40180fea6071744360481b91ea206a980c847114322f4450484591ea211297fc6ad07d221b44744fd381b2321a7e7cfcf1fa54bf6129808304714bee93888e8a5f3015c9788212a5ef184c305872684bf1eac12f81c6a5eb017c30a840ca5e707d43a0873b05314bc605e80b9005d0fa61e683e8a5df174c0118212a2bb0ebc36c811905e9435e2cb87c10b593f467e884b3099a13247f64ffd86ba4baa7e8cfd1098212f47f74fd19ffa13548ae44a987b612a27e7cfcf1fa2135486b4fcf898212f47e752ed86e64bae2b192bca5d3055c0bb52e78982457a8b0c4d50982)) (q (ReplayFast.packedGroup 6 0x2396437880501fd236e77d94591dc61a04a598ced05363b5425e88db290e3a8c1d683af0532005c06b802511ca1abc3a783ab23f2242ca5a48e5806e12f4474927110da04048f68171086e028a46dcefb0bae529c76294591dc612f431b88e5000a523c75182bb1da21d5411f88db10da111c1f548e58bae529c762863728b23b8c25e86810536518475182bb1da21d5411f86af11b6239444991fd093a4954291843719e551862eb94591dc612f4340829b28c223a4357874f296d51863409460a96f0eb41d587550ea652d67689479a8ce3bba676d459075a0ebc1d5829127ae0a4c06b868d19da0e5c3cf83ad0f2e0eac1ca81970ee551864369479086e47b246dc8db28c151e625f889310da12748f6852319e711049158edc99db3c047718ed51d463b446798ced1df533ce3cf87970ee933b626a8037075a0eac157875523f233b467988e906ba51e2a59ced5296317bc77d54af802e009404f54ad803a027aa55c5d10b9218b2a54d2dd0935524606b9490a3f3130434091f8a94f0eb41d882368d5b12f435654418092476a760c7a90f2e3b04a2054a580ce528e94b861ea9431f6c1fe51db88b20ff2466c45923b6471c466549f8bfa187aa4ed1c70831526e00991c2a9331a2c94d5497806a3a1aa4ac5d70479524e38b8626a923036c1d683af28b20a643468f5ca91f036406d8ec928b23b8aa46d24307d1522e10f8035291321bc3fc8068a90f0eb41d7948581ca0a627e9c4d51fa5520e2eb86c0a9030eb41d783b1041e007c14c85d1042151fe2e785fb245e115c1fe547d875a0ec4321808b047951d631b88129d8351d4760547b802621c2a3cd271020121de31c84188fcb1f9443b53e7a7ce36fc23b8b1aa8ef185402f8216a8eb0ebc1d8928ea8e7010c1f754718bfa0fe2a37c52b245551b6275946b80aa102aa34c0770c72106aa33c197073551962fb83f4a8830ec41d59440a8c707040d98146a8c3111c329545f8082470aa2ec68b0d7d516e2fa83f4a8b30eb41d7882381e21a5c14c422b8bea0fb2001c003000a08ac411827ea8af0eb41d89444a8ab1a3414954538326466a980d301281951462fe8049074d513e27592a2a89b13aca25c6090815512634280df0935511e0c88394a88b01fc11a54438a1205221f9c5f707e5510633e826ca87f17d4a1ec043238550ee2fa83f2a8731a2c9575437860a0c1c5f95435874a1cd44614ceba86a33bc1af8ceaa86b0d941b88d54a86750cca1a8dbf08fa2c6aa1ac48508f22c4aa19cb1d1b8211ec6f2543196de34141b58cea8947174420484a30a0d4e1634a93848ebf1cd43af542f839605e2a16c7d1261d50ae0f385bca85306dc2a3542782360522a12c047006a01a492183e4a84705b43a58542a7a31ecc9e854218f9a1ca2a0fc0b1016600baa0ec15f02ba506e038806f005d50660f1939b8f8e4e6a991d3230779505e0ab8735066950560f488eca8271b8417c541183ba16e2a07c1e723b95036368811305b94df61bf822726f9502e2b48178a81315a46215221a37200bc14282f49c2301fc0f99220995738446558cc8a80f15742ab8e52a80b37ac23c8dc2a80711e45cf5401839e05642a8931da63a16b2708ccab1ce619347084b6596ca331c2a88b6a96cb153c2b48b64a7ff049428353fd8d9a1bf2075c0ef01d6071a668c64b0c8e33429fdd35b02320aec0a553f9863e051a9d6c3ad02c2071a738c16106a52d1658f8deb08fa370a5a0c2390cca4eb2594cb291ce22d1423d8e3896532ca4242847d1c692ca65a0847916514fde33680c108dd4f2e08993caa6a70d6c1139352a7eb12146f353f3866e4fc4601531f83aa089c1ad873902b64c7c19b93f1909e21629f7d23904994e2e1c5938aa7db075498f53eb8e724d429b6c57d26d94fa66f38b1f08f6370a9f3c47309022c4a9acc161254118c60ac855724cd109e213816d26b20d4a317c62f0b8a18c29f2c03901354f769ee816705214f8e0238202a7bb485c9ee8292a7c3190411d53df8e661d7a8f5c29723d61a5c2a153dd8d2a150a9edc79923d60bd29ecc2f10dba0a5a9ebc0e505214f560928504a7a7046c28253d18b5a4a043ae41a9844e06a29e7c3db07b215029e6c16103314f2e36882da884f109c0b58544a793107c9e3c78f0f264f162a293c38372205a9e0d35502f14efe4058852a77b00fc04d53bb837215129dcc7df10cd4ede0ee9378a76b00ec028802ea767450c7f184d522554ec601e83eea75f0dcc9ca53ad8c86205a9d5c61108154cce39f9332a7531f4499853a7901205e29d2c11902954e8e2e385d70d894d6611c82350c864d629d0c1d703314e7e2f986c4a73b4a2422a539b8b0616ea9ccc1dd0b0a4de29cbc31924c14e5660181792727202c42f530d8f8e4c329c8c11b0a0d48ee049923aa6f7055c9bd538f82ba057c017537b86d64dea9c6c1c705d609829c5c16125154e263c887990ef14e1e36d87aaa70b1a443d553838cb609329c0c15706ba05e299dc37726754dfe3d08260a4b7089492d537d82ae4dee39a8336a6f31f442dd53778bee470a448c5a311214dd6601875f26e7237442c534f82124d3a9b8c227066d4dbe28d9232a6db1cfc9b5c16326654da602083eea6cf1f1c2c1930ea6cb06fc0a353638e7210442945361a3720bda9afc74b0a8d4d76368811309d1) (q (ReplayFast.packedGroup 6 0x535ea3e8edaa9ab17fc023821d0401534e2f583e6a88f06542cf85a1288d534636788c2a99f04f476754cd877e0b041cf54cb8bfe17f4a64cec325723b6aa63c1d50f820ef491490d6a98b0efc13a54c3974215446f354c188b2386aa5fc837040552f69238f28a977039414b54b98b3e16842ab85631c1952de34680e5057e0a5aa5ac6f911e62312a59c451247d52c6026860307f9529e342849aa4a3015492854978f3a1e542cf85a108a6162c2c69491832e1dd2a47c71b25a9521e2fb943ca8fb168c2d291bca8f3174414a546f8b3e16845df8e4d0aa2394aa33c5a10b4a022c3218434a8c31a3414b5459889a02b2a23c7710b1d5016a028de6a883007404d40ad8b421694217842d002a171c43840ab815602b43ec54118b4616848fc540386720e529ffc77905861dca9c1c0af2705228e4518866a7df2c5c6ea847b1b754f8e057865b27dd4e563d387950cf94dd63df83b6a66f4dcc3ae52fb82e203ea923c5a30b42491a92ac68b2551491e07384a6a3f30f6c92351bd80aa101a780c7c70b0e5042777c54f17713b8e3a5816d06a53b763da873326e93b5602f93369d93165c2b086a1121a4b2437e4ec587124a82751d40317291cbe3e2872e8fff036434182a701fe1ffc13f4e87a772187a73ec0eb2535355e02682009a673e141538f769a63175c11d4d2b8f961c94694c7a10cf9349e39f853e9a4b14946fd4d238ba20852690c5cf042533ce321843299db09441094ce9828604c40e34ce18b16058c2c94cd582c6151a638c5fd00920ff262bc5fd28812de63a0877496ef17fc9f14b7185be0a525aec6471b99237e08d850090db1af43ba48498dc64ffa408c03f021e200e01280a28fd714ac95746ed8772037437e46e985861c6c93646af839a1eec9ca46ab839a4e52329c1cd0f7e4e522e1c0df0d0a127220ec0d901f10e8638d86c281bb218447c40038006194c06e8ec886271144a3741ff84fe20f440840dd81ba3b420fdc7bb0779037676083ad075e0ec4a2b8ec5065603746388c5703f22f5a06ec23f1df5000e3298ed500063b3476483ad075603740fd8ee30d0a037c1d082c105863a8c78081ff006e0a6c0b8810125f60c4a1d0c6531d923b540018ecd075a0eac1cb83950322065c751879f0f2e170c3b941fb874207ec1d080dd01b2107447485c31e021a0c15383128b8700dc06c80dd075a0eac1cb83950b8605c4300c86f100a03ea20ec037075a0eac938886d083a3c041cb85c38ee23bbc77d844b11bd10761d683ab083a05c41ca43a181ba0eb41d5829b05820b0c7518f0101b200dc341831311d249c4080817103ff07fc1cd43138be200dc1d683ab0d5e1d3c1cd8171032e0404777880110d611141f541ff9e021a0c2f8803701b20a6c3a786af100623a206ec0dd1dc607fc16082c31d46135478040dd897e12c4751813d1dd1000e3f580dd00060eb41d583131d461344a3c4313875a0eac0c8839a81bb000c7648ec105ae0eb41d783ab1da2515c762832b1a4234ac1ba8c708007000c7648ec105ae0bec1d683af0756037476883a105920b2c18986b91dc634a469984b706ba3bbc0c98b7a87430a7476082d7075a0ebc1d58ce119c60d6c63043139d920b2416586b916ed03763a780dd05360c4c16386b916f10c4e14d80031d923b0416b82fb1e020b3c2f8868309921aac77488eb109604ec189833184323a1a06ec0dd1dc607fe1d683ab03fe3bbc0cb839483ff13440fdcea3007e33b206ec4bd096e3c043b88eee80073b2476082d7075a0eac373800305360a74150829f1da23c04751819107322ddc3b88ee3096e3bba001c6e716f23bec2f78ec91d820b5c1e68e7d00063c0434184c9099e1bb43748ee91dde064c09d8e87292e011c10c94571d8a18dc0348ec105ae07ac3f787f5106e20d4409884903fe09f4300831101ba09ec760824907420ebc1988333044e231c5ae81cd0355000e77d8b771dc61a1406f84b1096e09f47748eef107620e40c987f700061b0c1638ed103f60cac76294a703fb171c2eb86be83f70eb41d783ab1a4234ac1bb8b70800717bc1e68ec103d60eb41d783b10ee23b44a2b8ec50c6e0cac11f85c319aa000c0fe81fb027601a47434b77807e3bec3cf87970376039c34584ab16ee3bbc2a2947d1d8a33a43bc82c719db06448de4ce9875a0ebc36182c71da21d641958d2a96ef1a2c07384ab007e3bec1d687a90f2e0ebc0c9852b021e3b7416384411da22ddc2be86bf0b8e17cca538ef50cfa3b1433a832b1a4d2dde1d683af07562ddc697835d1a452de67648ec105ae0bec1d683af1d4612fc26a84d11dc63c04777868b16f21dc476882c919c21b1419585c7294e3b125bcc2fb075a0eac361946705911faea588ec90fd63a8c5bc83ad07560a6c14e94471da12de67518ec105ae33a4002800b1d822de4743821929120fa2674cea31d820b5c6768ce91d820b5c341827d107621b41f584471df533b676082d7292e2de617d8797075e1e945bc813b1e021ca477486f31a9933a67808b79875a0ebc1d58ce91a623494163810b1da20d745bc47eb9d92036414f8c8680f301e43f548db8fda21ba329d45929663b547718ced0536236c78082bf057a3a8ca4884bf1d463b44a2b8ec51df618dc11f8447006e0eb41d583eb10de21a440291fd0202194c1bb836b1aad) (ReplayFast.packedGroup 6 0xd646444c7d98fa0d9464a553d80fe027a408c193102154ee01a804729aa53b4033553980aa1022a9bc68301b209fa743ce8707cd54d660b837f169d54ce00e8238aa63021c11c54dd82ba03caa6dc3d329b939f692a8e7c8bdb17b4a6d51f58bce47d2764c7af1d91128e00f84a2a817073ca0553fb862e4fea213c74b084d4c2e0ee930aa44f143c91351fb876247eaa90c4c92a4147de07691f69e87073c7a145178aa2145aa97c0d127c94c162f593048e5f0eb439754078aa2501a9fcc1e127f14d8e0ad9362a5f3155c97c490d8b2e2432a5cc56d29712dde10e8b76a82f0daca0b532583ba4c9299dc1cd26754cce2be9332a6df078c9b7536b8afe4daa47dc3cd11f523b60f288ec90c71f04431552d816e497a946c7c9251946d62d091b4aa5707d40f99529872e0e7c0b08354aa4f07c48148fb309aa4062a92c5eb1179548e020844f262154862f883e8aa3f038408753d58dc64f52a8ec5f30e2e4b4aa8dc6050c0e1eaaa8cc68d05721b12676c60b19d93b262888ec8aa2f1b3c16d55158af64edaa89cddd163211ec6de551182c6150aa87c1dd0b6d54361568f9aaa171e843cd869925a154162e985cb0c4d533e02e8406a983007c08f84a2a95318ec21a54a78c1a1022a00c7a90f42168c0918505275f01640e353959f8a0a8c826538183b202cc0e342018bfe080297dd2a7233a08528fbc1bd03763dbe9c282969ea7169405b81c69e8715442d64f178cca178a750c577083e4f2474ec5bb035a06c42a2879b102d3a560e787c1275d3a3634686be9c67022429984329c4b01fc11d4d1d8f261e6c3b94b338f861c9254fc1db0791233e8db81468e6f0c8c0a54495896a133426584951e69145e0ac81cf02f112be0e6938080970a9c765400d801a495454f94c928ca53843d387950b46169430c867d00963d4c7a18f6f0cea116426e8e2480971e9c3ca86190cfa167c2d2804b29be12bc7198f3e895f168c26e84af0cea390a025c04b0f4e1e5430c867d0b3e16847ac86750b5239aa025c5a30b4213742578e3e801b0034776873700963a9c923800d1db23a9ca6483cf0a2e04e47658ee7119e137434280df096252a2537c4dd2891233e7458ee7096223ea39bd4c9001a012c7538ec3235e0b7c92385178f4618643ca872d0a2e3bb2375c50b1b9d145e3d387950b3e169430c867d0a2e1bdca0245178f4e1e5430c867d0b463c5478b84dd0cea375a025ced9153e233ca08804b01b63b9a22ec2b90529012ea088f710bd600dc1f4886b114a21bc402886500965322055c4791931012e44687db079e532c2d185950b4239ec77384dd0a2e0fe41d385151ba629bc24d86eb0156012c39b845c919f532454f8ed91ee217ac01b83e910ca223476580d924aa233a54fc00d1dd9233e77384dd294d1fde06d80d91e19125692a8f288023168c6e3400d801a3b6400894c90f4e1e542cf85a50c32125402488cd1ee200cc54f85e70cfa47dc33a88cf1c3e393c3fb847b00cd2a7e46685f724aa3dc4a6485a10b4a0fd4a708f6f1e92537ca6048cda90e3a9a24ac5f707e64954a6485a10b4a186474c83f529c24e547508e9d1d2a19d422c85251c5900460068ed9001a12542708f7124aa5324a7083f31dfe179c7738ee11d16036c466801089c3533c7534495843e3b641f98e8a801b0034a8344139d4e491c773400d801a3bfa03cc7b928010036006813d1d4e1c6c03c849481f73b2c1518ed280f35324a6580370bd63dc41f488650fb601241d384e118e221bc3fc8805111a036c76183cf0b2a321c07d80650536072c0548e7b153e3b2c0f786850b861f6440994750826056403c4a9f8f3a06f434682df29fe0a5414983bf003e541224ac1451d150036761800d1d9e087ca7d8e8a8927387c727847b16650036a6485eb001a124c7538037092927be03f82510469124e24985eb092b0fa443387df23ed0036a648f71096e3a9c249800d053600fc7678ef3288e064c769810f053a03947654493806a04ec745400d896e17ac1e794cb0b42230454f87db0926204c00681ef074e3b2c24882bf13dd124ea6585a30b42124c24a8685074e347402482bf02763a3254fc59f0b4221941f38ef3086e53ca460c6330c6a21e6a718ee0892f4bec2c7441586720e72008c049079e532c2d185a10b4a116454f8e191c3631c424b887910e6004420a88c08deb168c2d092a9094e172400b91c288bb03ec28b86f502b2073c0d5845d118d525ea3294969c6716a433a84591c6554261df8326aa0b083c1288352986f11d461b4f719ee2541476c84d51e095416a829507a4aa3b9aa82cf71097e3b627b8d5050b924aa42fb94971ee154161fa95051de612ec7734f71aa0e3dc42608f52aa0f134c25d8f5eaa0b4954779950389a63c12a80c4d3098e3da2a64c5a30b4a5322a4dd49b080d53fe16f8326a88703d40da81c3288553f60c893bca9f7014ca7cc03929ef034403954f5827a3a9aa79c1930b1953c607a92b4a9df168c2d28404a9db20dc3f754cb8b461694a6554eb80fe08e2a74c1912999539e70d85611c61349625b843f1a49539616f8292a9c716842d28081086953862d085a5089e48fa328c65107cd39162598e44a8eb07b42f39474a9bf3d242928f58a9bb037c34281fea77315742b48e48a50b4ee494254db8ea61aa2a6cc4592961)))) (q (q (ReplayFast.packedGroup 6 0x51cb24810d014535de6bb84450876449a6bbd137087244b25c0cd7706be0ddc5c04d779aee0d745e756a78e6605642ae8526ad4b1e6c0b28da706a95a8e35a9282ad43146c8ee569f8d4e4f42b4ec2950bba46dab4dc1c72d33007c0b75517aa2e0cd60d18334ad2f1a84288856127a15a5623d8d7aad27037437f56918d6a0b42b47c57b26715a3601c809cac2b154cb0a568b81ba4ff2b44c51b02955a1e07884aaad0b15e43b95683ac7e141ab40d3e7162159fe08592a4acfb042c1695633850658cc1a8567b8d9e0c14ab7567988060182b3bc019004e0272b3ac36516fd594e53d965314d157363cd87a12b9956960e6956eaacf1ea43d387a105f2071cab38da78f521e9c07495a487731eec1dc4d59971a35641b58da6ace70d7c5bf56718c8e464ab37c60d081959b67e582a720a559ae3468294acd302dc2354da58f721eec6d24bb188ea2ec2ab7c7bb2add599e05980609aa71b343678d52accb341467f854f19f9598e2a885631b9159862f995fcacbf1834202565d816604840304751acaa1d446e184731b69596e5418a7b0a1e29cab2cc7bb2caf1efc6f548ef8a1e59523a8c7c103aa165c1d1879b0f261954366870111ee23bc47c88bb1186218486b83b90a920d5c3a887792b9d59566d684731b75594e2398a64aca317bca9f5393a72605cab27c63b086157c60e695f0ac9b29244a7836f13c1592e3dd9614ac931ea43d3964780fa01ec0e356458082026a900c7a90f4e58a4ae99200ac87004c00a80c2ac8303b419d8290ac7f0164204563d8c7a08e29e5c279279558ee04381c6ac3346dcb0c802eac7305fc0515637839e55b2b1ac2831d8a58ce0db82f4abff004c00e80a2ab8f360cae38d78a98319843d487a70f424b448dd94c12bfd58c62c3942cac5f0074204562d82220be2931c59724c63d0a6bac7331ae958ae1ed942315ad502e0d782f4a46f15a491b940aac5318f411b56278d6a58963cd87930ee9588e35a86988c630dbc31856218a3e50aab0fc9a1133e178ab0ec6050c55586e0729452ac33041c0a355e3862e578aae2c5612b89239e0e6837711ce0374afd56178b0e0e4c3bc466f8ba2175c33756158b3a4d8c39c878cac270f6c1eb88491355582e2c48d1ca4831ea43cd87a70f424b4492081f303ea582ab08c2f505e604841095531869e54c41a8560f82d208e2b06c79b0f420a34b05d60b05f14d562b79354a50f1ebc0e79286a9b707bca6d526782ae0d8c933560b836e0d52b04c1f103ea0bcab03c63d29d54b2696486fea50f0df42b486a3250e16b2b02c79b0f260e4c3ba560391fe1d72b00c59b25f21ccc3c6c8a90f1957fea0f81c6abfb18143134f178cd23c5aafdc7af0d421bf2afcc01b0052028aafbc6b10ee557d61be8b5eabe705b41cd55f18ada1edc350864706ee1d8c9b983b8abdf0f5c28355ed8a0613fc0918408abd70f6c1eb84fe936726c44d985e2abd3004c00e95e7830a028aaa2c3052a89579608c831d2529578e143935aabc30abc85b4703854e413237fc7030f021bfaaefc35f0e6a5776350875cabb7030c0e34aeb839e2baaaecc6a50d46310aaebc1f91f9d57562af8561195d4a1e45c88b711e6237437e8785250d56be28295af09fd574e0418238aba337bc6e886a51a09343670b86a51a19573e6db84731b8957362a381b70a0d4d563ae935502ed572e3538d02ab9350d44034bf78d461a845fb52bfa57e4f7aae3c4731af557161b89228ab87328464c8473192d5706012801f018556fe14191f2824b049417c55bd83d24e6aaddc11309cd56e62848078ab6f0c6c3935237a46e16b2adac385071e0a5aad9c7b30ac216b2ad8c56906ee48a2ad7c11f095556b625485468fe306dc17c47dd8fe21f72989c1cf06ce4c4aad5c5450a7e059c94d55a9a55e49ea966c07d0b9a172c04992cca93f048c10b529780924a5ca4f55a7868a071aad2c0ed038d568e05b807d01023d4cab4846a919f17342e588ceab4305b40b284aaab3f049417b559d87161de26abc6031aad47968f2940cab3703b4ab35599a9da5352acbc1cd06ee239aacac8a910b1564e07584aaab2311e45f155618e465582ac7c15927824f7a618c47318615636391862eab170ce4167417d81ee05ee0bd819b02f921b63cd879310d94b8607b92e0ab130ce41cd558785ae4112aa9c4392aa556161c380a2ab07016c10a5581864a18baabfc45307dd55f684c8fbf054e411aaadc07d2ab555ee0cb84549bff37fc3248e02aaf319243258db6aaef15f43b94e079c2a143c703557582da0d52aa1d5432146422421f90baaae7017c1095243a48601b2aabc05b2aad55c62ff94d5102b205430f4d339a663e6aab7c3b901ba1c02ab6c6cf1d9155ae0b68163073955a602e84f30815559e19d8296aacb03dc0ac92e0aac72e8c03c8de2aac31c6c2fc544180265102aafc6c30bf155760099554aab7060c04d5559888222f2aabc2e50429555603e81830145554e91790a2aaa304649ad82bb028d553e47788f91086218416e819d0771553619f823aaa97039414a5549832e0282914d0d72452218a94bd29700cd498e39c9262aa8f009404d55458d9e1c02aa1d543210a110c83f55438882112c84f553f806a54fa3fdc7fb23d9550602a9290996311ec658553f80ce490c45e4c8988a248ba63ecc7d06e2) (q (ReplayFast.packedGroup 6 0x3eac7bd8f7d097a3dfa7d5cfab09aa12fc7d84fab9f5a13047d55161897e42ba893c4472ca1200e00b88029aa7421c80c821d1f152db67c49077043a405a43dc87b08312a067e7821d14eb43048b08fc894e342047de84c12115253635c862c91df0c3cab7486d9b9a36e423c8dca8dd7186c6f3466b8cea3732333c50d1ba9128e251879b0f421ea43d3926f2e0a032c06986eb26ce025c251879b04d2099cb03866b0f2621b43b993ff0ccd21b606580d30dd64d9c04b84a30f361e843d487a724de09a413396070cd60e241ab865f0cba025404785490afa114c3b885f910da5a8c47793fb27a60844b66894d14ea5bcc5418a7b14e2253a53ac35705820ad45b696230bc62a0c53d8a71acb601e453b48ef8f521e9c3d085210ea22244075816e90db19841eb965f294e008400f816f298119ae330865f0cba1e6c3c987a10eea1de443696270d7215f4ac9866b2c3e1d44af688ef06a64b6415c927291df1e4c3cd87790a921dd435c88ef2cb658144a6ca6b150229e45118a75244e29c2477c7930f361de42a4894d2c0a292453d96e125791d469c885208cd719841eb94a700425812251c0d30dd6354c04a808f012e032c3cd87930f421d44251862f0c0a18ac35c85cb0b9a21b43b9838911dd128e3a880d30dd6023c04b9367019619ac1c7826d2e0a128c1618667858e5b52251c667071e0e243cd87930f421dcc2be84530bf2128ca00912727a60534b6696e92e0d449e333838f0f420ad49e996cd2c465c1a251c7a90f421484448811b02de00b401584a3250519ae3a886eb012e4d9c06980cb0f361e4c3d087750ef221b4b1386b90afa564cb7f82630cce19ac89395ed2e0d449e33387a10a121484b81811b2bdd354e30796fc91df15f46a9872311de58648db806091df1ea43d392912ad25a6a3a8c66d2dfd1bae3a891272bae0e4cb6495f90dd61af4ad746eb8ea21e6c3d087a90f4e49bc89386610cba48bc32f80d301961bacb5795e916651bae9b491270ea209a4330879b0f421ea43d3926f04ce197caeb83932bfe084c1ab83890f261dcc2a496a32b86197491796072c92449c3a882690cc2571c3d095d706ae4af41c995ff294e1974917865f2b5a4f4cb2a88ef0dd559266d896492dee5bd2aebc6612ca658145338a7908e6298a893c75104ce09a43cd87a10f521e9c93780d3019650acb18942d2d9257e42a4857926d258143b891270a325abcb6682b52ac2542a893d6c92bf258141c4879b0f421ea43d3926f224d2db65cb8b6d2bae2dd2893c3572d46197caff821326d257e4b6486610cba48bc3d085f925a2449c28d95e32d9a542cb7c82b52dea4924223843921455a8e6138c0f16a25b7c60356058f361e4c3ba886d2b5f1ad4968519f86ba5b723a8c7930f425b5c3a886b91aa70c8c3944751adfe19b4333866b04c65b5c6a987930f425acc1c99605245a042c43686b52de256bc0a682fb2e16587c3a8965b2d46467c5314751a16a19d432596e50ea236c2b59c66d0f4257fca5393d32d665ae44779404988f309c6238c1cadaf354c946826d0cce19ac336922f2b59585e5f192bd17b156b606980cb0f361e4caf49127028e4adcb77811b0d7258143b9858d2b5a0b3aaf4c7a90f4e4ffcaf48323026214840e396d7030a16326a9c0d301961e4c32a9617281e16ec9b485090a9215e4b7f82630cda5b24afc96a306ae0e243b896fb224e146c28f96cd0c5e5c3c96d81191aa65c3423a8db51a6a2e4c6bc861b2db55c3eb5182b52c4617e4941570d9af62e546e18d371ac2073430d835d2cf5354e6a98d84ae1729f453f9282ad735ae46f2570988e63702b83d7072cb64a0c5408a790a2229aab83c66b2c3e5c0c5248a7b14da4bb44a756c7981e307461192eb16a15006336866b07ae1014a5396c70042007ca0092832c4e127c1c4816eae0b0c8cb5757038cd6587c941894d94f229ac52392ed1299467ea02919f11de3792b80cc27183a144461156ffa51a09b2b7ec25904da08441c7831525395aceb598db1192e35e46d592ed17255ace8cf96e52d663792893c13d0256042c89356fb984a306c23a8c18abd31ea43d39569294e57a40e356f99a6a36acaeb8cd8adef40ec10e9010adeb3e3c21c8f8aade746dc0a75243917a00d492156f1a94e5b1c00f84aaaddf077cb6a56878d2e5a1ab76c5ef190d1f7606c87dcac9717bc0a84d53874637ac6a98dc11b66377cb258d68add70d7451d56e98576588ab51c79b0f261dd443696a2adcf5b845c38c8b06ce35529ffc79b0f264ffab72cd851af211fc6c156e38aa237eab70d6e106e60d7463f56e196c20d6c5bf56df8f765b760ab86aaadb70734b3d56d98a4249cab6bc7a9112214bcae656d5828e0534b69c11b0a415b461c483529acb05640ab8d64ad9f21444189382ad271eecb4983bcad9b1ea43d396cb81d6129ab64c019004e028ab0bc79b0f26585ab63c7a10c1a57b4b2f56c5973a12bc6b355938f521e9cac956c39ffe12f47f856b79b065adc6c256c18aa24af2b5fc45914d1588e3cd87a12c455af63df83bcad7711e46d456b9a33e36c2b5bc4791af55ad64058172ad67328c5cf96b1a5da373233bc7bf0ced5abe3c987a12d5b1ae439356ab8f7e19dc4709326ad53023c04a91b8ac9333741138d66ac1f36f423c8ddea26f4b64b0792a0a24f) (ReplayFast.packedGroup 6 0x179428a886507c647b42648ea502763baa28ac88d0a2a12f424c45159dfa111c8e6977f0b921794bc7813b0fd60f8c28a886a8fd7132426787ea8a2b22c4452859b0b2e14542b987eb9ec23d343f58f40af1f3bf422391cd2efe171c76f8ee51d4a13548f6886b116215cc1898ef0af1b091c13745738b32165c2b9578b888a5e2a96ec4bd25b95e2e21c978aa5bb0fa496e8498af17171c7b68f4706263d5a24cc5990b361a0424c5789810200babc3c07d23dd5e1606896d0af0701fc01745738ea615ca756c4d502763ab2bc0c07b0102205abbfc59d0b3218d420b54718b3a166ca3840e781ce00babbec5970b3a36fabbdc7d10b695de66d98da91b625dde3e8924eaeeb01241fd5489a9120f9abb9c68504f95dc629784ab094e1b6c9e9576f82664ed2bb6c06f2529106e31a841aa917011ca45406d8a3a01b2bb5c48508fa3452b40d68127ce36c423d8da8aed31ac435b8f16aecf0ebc36c87aa99e7022c679575f80be5d7abb2c1e30b6d5d8e31286230bc55d8600c8027013d46768ce8216aebf1854204575d994e319c3518ca4aeb71b7c28253e186824f82baccfbd054e4112babc5cf0b8e18b2ae8d38505254efe0ab937b277e50ba574d5d12b9633e43518dce95832b045618ae90d4a27ea560d5cb15821a8c4f555cb8d42572abaac6930d1e1eaaba9c6db0f561a4c283575189724202ba7c4bd215138067018d070d463802ba6c60b0429305660a8336ae971ebc39a937b182a1d72ba4c88710d11a2634486870f555d1e161871924d95a2e0e887bb2d160ef2ba2c1cb06fe05e2ba1c74106a95d0691587490c860d4ab9fc7330aaa1d6ab9ec1d106b6300a971c35101e61d2c3a284a49a2702bc9714d118b4616842d28d111a261244687573b83c61f1c8f9851b23d216e42bc9686ae731314266817aae6f202442c83b4ae6b1b5436985e286431f3c190972ca84304640f186d922ba0c740a594b728415cce191862eae630c74909572f84e20304336971123a95cb61c68a9eae571f0c3b95727804e10cab92c0b70cc2205ca9685a503b2025cb9285a50cc25c9c3e2867d2e5308ac00157258f4a1844b9491a92456071cb9291b4ae531e643e285c70cfa18b438294910ee55c9e3e288f50f561cfc9154b338d622ccab92c4f92e470174205406d8dae1412035c06d000201aab90c3871ce14c260209308ae3f322c1878ca4ae3b1014b2f971b8c221eaaaecd51b0c4d3106aec8c40ae0f33acb8357198f9a147c2dc5717821204141d892f1038e057c9a74c419a0631043538c54ae2b07c4130571388fa33dab88d28904c14dfe9bf82f8ae1f17148e1570d80b2101ab85c1d118055c1e6c483591ad95c162aa849123115c0e08c8146adff0744b49533d83a24cf406356fd87b20f5422a56f58d161292b78d6ef18ce322c1b88ca6addf5bbc67783751a095bbe1b6837b1b115ba6039804f00aa11bab70c61b061a419485f903b077e5b7e11f9076adbb4e6404b8585282a09d2b4ec1f5022a0464b4e56d78816016440b56d180aa01caac7c1cb06fe563a19ac38d063e2a7a16dc85b10ae2114426833505b55abe3cd93f38f1e19f2993c6190cf9093631286232461067e1ad82270f7e1964993824d033e06949f95327905a20ac4278857066e066c99353e3a7c64fb2006c00d1df1578e0f1851f02071f348ee40fd8206001407e4d59980e2d441ae8c0e97032e046ac4b8b8ac6152c5c5559f9bd2360c1bb8b9ca44f152c91355738e825b426d2c7b71b49548601a9520a71b1b74af153598dc6567a7bfc6152ae5363e1c5935883ff07bc0ff4d4587624e324a6c79b0f2618144a687748ccf5abc3338de70a163762697c66d0cc209b2600cc011a8a34bc6c74d4586060c3c6a24d2f860e34ba4a6c6bd129935067bf8d2d9a820c1c1878d2c9a8335041818d86ad9b186c6f28ddf0aa22e7ab5ed0b304364082b5dc7b90b5947fe32791ff07c52356327888511a95ace21e910290f718e403b845910f5199eb5785110ccd5abe6e58dcf0a1e371a62dcc7703f2316a988c45126215a8e23f84751551206e40d885aad372b245698491157d596e6128c2308fe3062b2ac0ed02dd594602a94a6a31724447e884cb096240128b0c60d08c254e2807c0531f593f0e2ad85671c9114e6044853902dd30be6178be4986f462c25f900e986330c48b08fcc986312f426a8fc2840b01341024c2b986230ac23f8c36894703442515649972a2e7c23a8b92abaf575c7ca55918c1e084233bc6772d793dfe6078c27060a2ffa055cca301563282600cc3318220c146004c4d9f42433c8858f7f224130e68338f990432409a618cc3918623132617d59117bd30ae61784791855589e62b90a2ab27564c7cc56239f3a432c10e90fc91c3306c6118479184919de4708676abdf303c5ed837316a157b6b5d8db290ef01dc43b55e9843240a2aebd0b9043a408aad7d1b725b556b6850821d2039564e813821d217d54ee023804920353f5e7ea8fdf097a3f5aa60c30f060e31caa00c0db097e321a9ffc2d305be0b429fdc77528ca1de292cd0251f2e3e0410d8f86a04b496410f82192049496680a821d20c93ebe21c84471f5d44662f785eb217d3eb630782129f5700d492c4f7f843a54ea7becf7d09aa12fc88c4f7da21a130488247e7809a07ac03b87e69ef7))) (q (ReplayFast.packedGroup 6 0x39e2741c59b1bb139e62cd8dda9cdb382470586a11bf138fe28d85990b36374c1fd8e3f278e3a7271fc51b1e0616742cd8e190b3a166c71386a11c7e38a26f9c469102e13ac20081b90e86151a477d5cd08d11d0e3a187470bc51086330881687f723bc28d842107f6144c78185971be63dac7368f31088a133c6fe4e6d8a2a46626f9c4210a2a0fb428a83d911de108473c83fb1e063a0c2ce85971be616647068a931d2213ac250849f1bfa5e8c73684cf007e3ae2748c5971bfa12f42678f509d073c0c1fd84211cf2165c2cc8e0d1e5e3ccc3a98e130e7e1dcc3e28ee49cf3108473c8445089208ac7994e79884214541f683fb1cf13a0672c8e799e5e111c7b64e59888a3a6a477ce350b36371c1fd8f030b3623bc711c59b2bc63762477c6a103c616ec3e38dda884316742cd842111de107c1fd8e591c4e165c7118f031c7e38a43508e189cb3166c2cb859d2bc6388a210c8ef083e16742108e590a32370a72cc59d0b2e23bc20f8dbe884323bc20f83fb0a2614547818e590a3616742cb84211c3939b626a84d31e5d396647785970b3a107c28d86e707f63c0c72c8e370e7e235c3174e598b2e107c2ce86a11c3938fe3e387e091df38b428d85990b2e39242cb85991e0638fc73686a51a3e1a8473783fb0a12144c94688ef1b45312e05b846e91df165c2cc878903421dec1ab88ef189538fe28e8e2c88433dac26784d31e6250f475d43fb9e0616642cd859707f6108473c8e590b0638fc72f86a12bc6397273cc59d0b36165c2bb841f1c45392e70c8e270d4238a2210c3fb0b32166c71a84211ba538d62cd8e2f8b2e3752210c3fb0b3a166c6dd83fb084214ac28a83ed1c5e3c0c29885af0af238d433095e32bf938d62ca859b08de07143d5870b1b8e376c3508dd89c632cec3508b389c5f144c781859b1eaa3cc425e8dc688430fec2cd85971c5e375429985310a560fec28985151e0616542d885af07da38c423184611c6a55a4a3581c71cfe108401a8e789c6b165430486111d061eaa718c595080a5c743048e829c5f0fec716c5990b36374a6fbc5990b2e37726fac7a108c2141a1fdc3fb1a2b16642cb851b1bb9223e6e48de30d4237823aac4f308c6071a1fdc51b07f510862f892dd1d010fee78185150a260fec21087550a56109425e8f57088e21ce2cb8db08eab14c429583d90b3a16542cb85770afa107c5548e1d1c6e135425e86a10d4e3d547ab8e811d6238d468a85730eaa1c7478d951b05761a642f144218a6214ac1fd83d90a261454781859d0b2a165c210844d0aee15f420f8f311cfe3c9c7998aa91c3a38dc26087550ae61a843538ea91e3238d468a82bb0e3a1a64a8d85e28843146c21085330a560fec28985151e060fb47988f2709823aa49178e7f07b2165c28e81371122118c3a88a790ae5108621084248ae7181c36d85e2884b165c6e544218a62144c28a85950b5e14641f68f311cfe546c31643fb884214ac21284290a66173c1fd8f030ae6111c289851510e614549f383ed03be39fc065889090e714641f697571e6115ce2ce85971be615e428c8df1093337dc3508df487f71454781859d0b363d5c1f68f330be212f424c888f10e64b74000803507f63a7ca9c8f3a88433c0c21085730a2a144c7b983ed1e663c0c71685990b2e39242c684d503263af22b9cf03084218ec31f85cf0a2a15cc1f68e4a884316742cc8597084238ac28c85831c3638bc3508e309c9719c428985151e0616642ca8e4b0b5e14643138e831e621eac22384ed1bf612f47aa4e4b8b32165c706864b198515ce31f859d0b32165c2b98e6b1c5610842c5858d0f8a52422b9c5731c5b1464bab45738c7618fc28985151e0616742cc85951d0615cc2d7867d0f56392c71684ed08423d541f684bd1e6115ce31d859d0b32165c7358e2b0cfa1f14210858a8a2715cc28948898cea5dfa3f5c2511efd15ce2b9851507e915ce28a85130fd6144c7788efd0cea3c0c28a859d0b2e121c44488b10ae6134c8e180431d49144e7818efd0a263b5a3f5c43707d9144e33a85e90c32111c451977f0a26220c44287db10ce51c48f688bd1d263bac1f184bd099e22f42cb8e910fd63d4474b84511e711fae27587eb0b32166c228852b1c093a467568e90af473c5c234846f010202fc01757a19d7213347b0579f898a134c75a4f41910e21d2757c51b0b253a4e7498eaf1e815e763e3940eaf331f1c2da4eaf82763aba8b0c44f26d1145628a91611dfa5e649b4577f8b3a165c21e977f090e5e6e442887caf3319d42ce8597086e113c2438883239a3b7ebbf8edeaf2f1984bcac7cb0cf95e4e0409206af231984b74557f808255fabbcc59d0b2e5de2bc7c7d10cf95e2e231963eaeeb16642cb857f0b0a37728b0c5150bea3bda79ccdb11b6645842d7867c9dcb11242cb862f2bc636c228ac5151dad3a6e2248f329d13020404f48a5888a3db2451c59d0b2e111c33a84868fd70f8c2678ef08a27166c2cb84c90dde0f8c45185128a2b3c0c28a88a50fd63a2443291cd0b8e179401a92dd1dfa111cbbf8ee506263b7a452c5e51d1200d445e92dd24ae5e2a3f5c86b11621fac74f8e9b088e133c2b947eb90ca1f6c2e485e50b3a166c01a92dd0fd6132426784d51ec23d4475c944f2eea3ce23f5c86b11623bf422385731de114567818efd088e) (q (ReplayFast.packedGroup 6 0x11a421483d90dbe07142ca83fb0d1202dc1fd859714f2178c2f9867d10fb36c458d84831bc919de3cc84f71d4915060e281bf0b2a1eac2a083d70802118c2cb8a790e861e2c6d845418a0e14dc234449f82ce07142ca83fb08c21a240df81b9086e107c750933308d20f5c200849f0a3a1b5c3d585030e8e14b45da8454893f0fec35f85f30cfa165c6f28efd08cf0fec2f985f70cea21f4798446182ce06fc3d084670a0a14743d08167037e119c28384a107f60f6c2328e9b0a0a19843cd80bf017606c40dc859708c23a849b59333114600bc01f80391bca37a45ce8ca12daa19241bf86e91e3d11863d08167037e119c28383fb0d160f6c2828465016e146c2cb8db10cc2165c3c58f1715b2120c49641678cee36545d6859702ce30ec40b4167893e2eb46ca86771a2a100c27984eb07f6165c6cb8db10cc259843cd84610a8e059c0b581ad1d2e150466a866d07ae165c2be86c3114600bc08680390a12051c8e893f90dd251dc5c08b6d2d8d365e28e849e9a2b165c2358c3b883e36c2451c5cd0bbe1afa33bc4371b2a2eb424f83fb07da19dc45187070e2e30ec21583d907f610dc1f685970cc229e46f28e59111e3452451c43707f60fb433b8d95175a165c08d8d970cc259846fa8de50a56228a6cbcbad0cee127c23784f11875365628d849e9877396461d8d919cfe111c7424d159eda14ac6fa91bb19673d5c79984bf007e3af261dc5950f5614c477843ed8bee0fb25dac5f7238600642f14bad9a2a127a59cc5f30d7d2296334840108dd2226345927a893f127c2cc859724ea3772289cf331eca132c2588ebd255e3d5a24fc513102e107c44483ed0a2a144c40b841f1112127c22388a4893f11bc20088170852107c1ec83fb0b2a165c59c8a630bc6127c34381c10a052ce61ec868b0a56178c2da8a92914b205c20f83ed1dad22261fd85970bee17cc33e851511123cc433a92751bc922261fd85f70a2a17cc2cb84472ef236c433a85b51ec614ac2588f548a2b3ccc7b284b109863d5c2958f6c8a270fec2cb86610a2a144c2fb85f31112107c29585b51bca36c4451c88f114a3cca447c4470cea3cc2289c3fb0a2a1a2c3d095eb0cca19a428985e291130fec2fb85f30f163bf443e8f2311123cc243ecedf10fa22144518ef68f170fec2fb86779b2a3d1c21c8f328a2b1e847568e9c8a27144c21b8515281e49acb3b45158b2e29e2289c59714c63a8453c449f8e861eac40b86db0852178a24cc1a70f063a0a1fdc49f07f649d424f83fb2eca0fec447849f0a2a1f1c3e8924b0a261e2c2ce81a10aee15ec24c8d911c42387c5d68df10c8e2ce224cc88f093e15dc28a87c70fa21f34781859d093238c433b86470c9632ca33bc59d1e06127c3e687c70a2a1f4471883fb2496144c5da8d971c7a30ec3c581a1061e19da5dac59d1e06127c3e687c70a2a223c2bb84990fa238c42bd83fb2496144c5da4e319c761a8471c4d95887a111c7914bb58f1616740d086a10c8e36545da8b3986ee5aaa28ac51507f6223c59c87912bd638fc24f87d10f9a189c7184e3f8ba217542008eb89c63145424f87d1111e3a843e38f030a260fec59c87930f9a38c47b98b5d9ba22d746d54e319cda11a420083ed0c4e38fa59cc49f111e0fec781859d0b3638c472187930f9a1f443e38e271cd239947508e090906191c59c81e708da16dc2958f571c8a3d92721c3fb24ea127a718c49f111e0fec28a8f030b3a166c7218e4b0d4238c42da91dd0af206c47148e6d102d38c67818e4b0d42390c24f888f07f614542ce859b0fa21f1c7148ea11c1638c42368e6d9d623aea725c59b1b8d390e373849f111e0fec781859b0f2616d4a0785770af239b472586611c8638c637386a11c62120c7334eb5864a09ca758c41f10e2010cbcf97a10a563ac426684c11e993ac675a84b31d613b960b3802e9d773aec26484c509663cbc2958f269d773cac25e84cf1e9a14ac7b04ea98646053271fce3f1ec5127e2ce85971b7e223c1fd85151e0616543c185971d520f6c71a849f14f2372c78b8eb909ee10043a185e30852475440b8cdd0372071405b85450f562c6c75d8de5090636c4bba93331bd21a846f387cf1b06567cb8588570c8a20ac92d4ebb8b2a165c47a87cb1bd21a846f34eb99e2e11a42378429037e5d6c2f14ea98b36165c6ea888f07f63a7475487a11d5b1e6c23094290a053aa608d83fb1d3a10041eb888f0a2a165c28187990db63a9440b842914f2178a752c1b908c6151a74fc62d0cf93a7628084ff037e1e8423745bd83c616f2749d7270bc53a463e392749d070ddc355488f8b323c0c1fd8df724ea1f343e3888e9c7f132479843fb9c7e16642cb83fb1bb939e6234846b0f4237ce0df850691df06e42a343fb9d260fec71f88ef1be60f6c28a85971c6a29e47414df38b36165c23484eb1ba923be7488e931c7e0fec28a85971c6a23bc1eb8e79102e37cc0dc8adf0e7e151a73cce9307f638fc74885410a2614542cb86611bd215f41f68db12c3a39e2748ce3f0b36165c6ea8f031d221a8471f85970a3a379a74dc46908d61e6c9dd45418a7e15043cd93c29d2f05b49af4e939c7e5df2748ce3f08493a0e24f8f169c7f578c71f4e4b8b3a166c7254e799e8a10e47984e43965a120c7214e3f8a36166c71f8e2d0af2371c7418f030d42) (ReplayFast.packedGroup 6 0xac228ac7d30cf9144e421884d2a2d13e62b481cf27a1119e2aa88fc88c30e1495044258f021dfc24884e70a4e0fee454889c87730b1c161814a8343073c98e41758c1210120b3c1750342146c2cd859d02ce36ea0d0c1670b3a16646de817503c606840ba81670b3a16dc2bb8da90b8e059c644878a834305d427c84612496059c1fd87870b3a06843c1859b084a119c6c983b9175d13e62bd950e877338a470c869b0ade0ddcaf186c31c4e4e341dc83051a8d119e1fd8687111110960ba83fb03c61092230c7c70af216d2212d1dd0b6e040c3b586be82d705ac77243ed80725e220e2c11b034f075c0a44175aefa059e0d387830b2e059c3c7846107da10940ba87c50fa6360c0e293c70f1615246d8936b173a567c35541c587f610942f98175038a059c28986710bee11843c8841f2ef23a04295927a82eb071421283fb0be617dc1f684610b2e37940ba841f1b62223c28a8dca82eb071421283ed02ce165c6f283fb0bee11843c7869b0f0e069c0d08783278e1e2c2a4876b1b62372c2338de926d63d943ad8f33173a241c265880b02e910960e281670f22144caf583ed08c216cc3c985971c7e13e42128a790bc610a440b80b710f910960b385b3084a0fea27cc1670a260fb423085b30f261e3c1fd85972792107c9b5876b08d2205c59686bf0d8e13e40dc81b10f9e1c546e58de90b2e0fb40b38b9d0f1e0fec34d8787034e06843c1875501ea0afc163935506a22e023aac1c50295144e2cd83ed1c5d10963e587c50d7d07161f684610b66059c3c9878f07f61e242cd85970a121c4c0e293c9083e4dac3b586c308d2205c59686bf036206fc05d84eb289e17147208bc31cc2398c94d946d002e233c9fc82fb11ce367a0e2c59707da36c41fd81670e260fb423085b30b2a144c3b58ce10d7e1e2c29585210f261e440e284248a273a040b38461278e36541fd43ed8b66059c1fd87cd0f8e0fb42d785131d0217dc35f451388c20fb428d8ea119650fb62308ea10b360fb46d683ed08c2059c3ea87c70fa21f342d983fb0b361afc2fb85f30f163a042bd85131c8e399c44785148a270fec740852b0d361e1c0d381a10f06166c72585150c8e111c5e28da11e4e3cac1bb84b526a90fb62308ea102ce1f1c3e887cd0b660fec35f83ed0a26373c6f58db51bde191c28a878a8a27144c1fd85b302ce1f1c3e684610f221afc75087d50d361e1c0d087832eca49ec2a4857b0a561e2c5c98d791b6e0ddc1dc451387f6059c3e387cd08c21e4445195eb0f2e165417d811b03c65d949b7927b02961284297976f01762242230c1671bee1f5423087550b6616642cd8b9905f621ca230c5990b2e37743aa859b02ce1f442cc85131cb61f546ce846107f62cec2f98f730c363112289c1670fa216646ef851b02ce1f543aa85b307f616646c08b3b0bee11842898dc888c30fec34d878903421e0c33a84609677059c3e387550dce16cc35f83fa90e71e4428d811b03c656a40a547558b3237dcaf18de08ddb079c2db45b382ce0fec34d868d0b661d543e687c70faa21cc284851b0f221e242cc81a10f06166c72f8d9d1cba2cec376859b0b322e9c6ce487382ce1d543ea87c70f9a16cc1fd868d0f221a6c3c3859903421e0c2cd88731cbe367472e97650a922cec1dc8ba785f60c149ad8d50967716642cd835706ee0d7c5e091ab1ae50ee63ae9373077121ce0b383fb0d161e4493d47558b2e16cc2cc8ddc8b671d540b3878f0f260fec3458b2d083e16cc1f68e808eab1d540b3878f0f260fec3458b2d083e21ca3aac1670f1e1e4c1fd868b165a107c2d995110a8606b43e687c70faa16dc361850907da3a0428d87890b3637e47058e09174e36346c8938d1a8516ce2cd85970eaa37540b385af0b652cb62348ea5102d16ce3aa816707f61dac2a4868b0f26069c3c1859b0fa21f54750857b0b6611a423780b716762cb46d08e8317892cb61fd869b0f0e06843c1859b165a2e9c6c6837718064dcc93e4b2d87f6166c2418647175a2cb259dcb3b1cce120c70545b382ce0fec2d987550d1617443cb87930f1e165475288170a665c8c0e34bad8a2a3d947ab8881096a3af23aac16707f61a2c3c9878f0f2216542128ea5102e14cc20f927b038b1dac3cb85af038a164a212cdf308dd07160eb875482cf07140b3842489330c6c54f41c58b36059c6e3851b24d6492c998854902ce16645cb8dc91afa15e424c8dd082cf2eb49988bad038a059c2cc859b0af2374a5cccd9d061e31120e2c59b038a059c6ed41c5975a059c2cd8df1264a07145cc449f91e657ea0e2cbad24ea2eb424f856f07f6071437386bf0d86059c34d87890f0e069c0d087830b3614249c68d3b1b2235fc18f926106ae365e9e0875c9b230c144734cb38b3636b224fcbad02ce16642cd85c7093e4cb49928e0524561e2a24fcd9707f617cc92781c50dce228c5d681670b3637c475081e31bb636b42cd878b085614ac299849f0c8e375a24fc3fb0bee36442e5849f196646dc7a94df182ce38b26cbd331175936562fb91989a2b05b43a5835098770c940f083c8976b24244308c02838b07145d6c1671c6919dea2f8454838b388c0b3c1c50b32165c0b38ddc8a8317cc33e416782ce06c4b5041c582ce06c4b5081c4893f32cc04e4461877a037437d41c588c2059c24f85410cee))))) (q (q (q (ReplayFast.packedGroup 6 0x25944f4847d13ed259616a85cb0bba00b414a8193032e297c2c486c71d6246941928ac120f5251e014809e928709949468f4712860e34190831f1435250e795894312a524e648d8ae31e6224e47a38f6312ca251c1c6831f04ca498450b848514253d8e946893892cb246c7988ae31e8e3cac4b2891b062a0c841c685dd0b961afcb3e4a1b8bba172c0c986bf05a524e67a389391fae3d8c1df8a1a9ecb0b9c10a4a1b9eca0c642ee85cb143e27641bd8c3b0d82286c7eec6a320f53d9618c89969ec73d1c79585dd0b9617642e982651fba49847b18f651fce3f841bd976a9fcf12145704fe18c9241e27eec1db04ca3d1c79585dd005a061c1c182971fba281c23e8a169fbb0ec408c935b259e1e8c12b81c69faf3cac4b2c95304ca250e23e8962927300a42ec8fd712ca3f744a3894303c20c64132929d1272258ca82838504765b8449e4fdd8052006c2c4809e92cb3f5c50d896506323d327ebc5dd005a3dcc4a38c3b2b6a45727b9c39118753db61eb83db0a36140253bc3d907b6289474b8a769e6305c47984f6b863e49827b2c48513653d8e557847b15b53d865098849158d3d5e4248a049e8f3cac014801b124a3d1c49782651266026c2c2847512413d561c28c3a8ebf19243af4f51835a0f227a3cf2b124a099423c893295c73d1c48d4add9ea22b743de8ae29ea31edc3dc8ada9e9b076c1c8929c9e8f0994795941528653d16570855115ad3cee1ec83db1a4d296e240847715552946528855d0ad22b3a528c95f0a9e256a526ca4d0ade15a455e4a4d92ae15844af491b9e56294448d8a5b1499297e014801b013d293623b8a4c94b73cac528891b14be3ccc23d8a5a9e734e6404d4f33a7323cc6014801b01353cbe2bd8f028a331b5c28c95ea94bf246c52f8f2b08fa2942795c66d07ae0f6406084709e4f0f541ed918322ca12f48c74f23a0ea3c6e8e290ba9e33115454a4f0382c64f3a77ec56b0aa62b5a52aca5512ad3b161b489a89aef19842344a5585fa06e452a8abd07aa0f5c1ec846b154211cc22a8a8c94ab0bf40b08a311d8a025c54689a914aa0f541ec835b1aed3b1617e81b9124e0f5c1ec93b708d62afc23e8aa094ab505452a42bf9d8a1d0415f877685fb0bf477889ea9def03048e94ef183ae042c0cc478985061e22775ca0910922ad217ec2fd15863bac1bd89a89dd7177414d85cb05fa1b1c9e78eeb157a0774b6e9719158244e2775c2fd15864f3c55c854f20e90bf614d85dd0b960bf4362877a85fb0a6c9e78ab90bba00b47758a09052a363c518873904f20f6c61d81d71bf22954b8c8ab505fa0d6455e86d105b6218a775c29b0bba00b4011915d052e1d047388c811b293b96a30924d01da478a76fc73325f21ebc35088a72c051a4e34984a49dbb0c749d24ed7ab160b4a75ec1d727593aee1af96968e6f046c28e87369d73005c00a818702dd3ac67588fcd054a3eda758c2a3055e415229bc7ab0a6e367a756d74909153a76ab5834324d13a36ad88b509d0f1844371946a9d0b0c649674e8386324d62740cc07056230a273fc563034139b623c8c1a9cd3146c9254e6786be1d7a5dcc54d0ace157c5dc4e658cc25942730d7592115040e0f381029cbf591caed4e5d85d6569a72dc7c30e5933261cd82d29963064ca874aff95fe32c46644e59888e10f483f4e558b8e520a725c0f123d1391684190a7097e3f12721c7c30d8d390634584aa9c7f1e843c9872c9c7b446484485e7210d38e635886b70bc538d685986f1216d2f063e78bc09c634ecc7188fe109923f9a718c4cb099a44ca5bcc7c916f138be7f984c51fe138b611c82350c820d42714c195021d389e0f9805507ae00e4bc14e23888e10f48ac4e1f9f920a8c8284e199d1a0b22705c03707cd09fe341827e9c1317ac2ff8e869c0b1984b374e01816e10826fcc11b0dae14742814df78c1637d2671c30719c511b633680c110860ec42d2846d27ee017c76a851b1122046c8ee808924461e44a0d80ef0a0537d608c9582824b1b8c0924df3a50a54926f8c52b2d0d37560f097029ba71d241aa4dbd8c7e14c42194dbb8c4a5cd26d0c08b0c8608e26cfd7550955189e2e885c90c4d3676345852b0955310614d8c409b2b1b64b984d938a1a1c026c6d421050645726b9c15706d605e26b7c661080611ba61dc7cf187535462e385d70d8d351ea32819887e3114c1f84d43806e2392690c5a3270d34369c2829899a346946814ccf84ae084a659c33b053132be0f3808108da1e4c3d486692b46503a073c03b01cd32061288d2101c531163da81590aba1aaa025cea700963c125fbc5c50ba21b1a5e2c211041e173ca9942b186ca0ac224cc7cf09312f0e11a80832c752f0618d8baf8db21cb25d6cfdd097e442a5d3cf7d1fad2e66b7c8c1897032fdc5fd4b3b9c02572c6864b2d81be5dca473c7a1201e0bda451c8a3059523464688caf06be3202468c37506b635ba454c6491db922762f785eb0be24652447c64b0c9a3952444ccd1199e193473b487d8baa173431448738b9e171c313484383e65c5241fc5cf08651e2e1d887d10cc61eaa3c4c6d905e91e1e14282f08f071c5c98a475582320ebc3d5875524251e0608c83af0dc64d643d5875585f20c5c1a491f68d0f168c2d281748b6701049bb451391a247d2158c30104f21cd43518513107e) (q (ReplayFast.packedGroup 6 0x23fc426941704ee0b3a4e8c73515061ebc1b586a10eba241c40580f502f526fe73c8ab2934b20f44d28735137e2a724d2c83d134a271e4e385710ada2b0a4e3ca9d0ade2a324d2c83d150626fc54e8a8d0f5e0dac350875d11fe242442688612676246c4e3937d134926fe0b892e8907b20f479883db236a57e2497ca5b125e11cc492496f937e27640fc896e8f1b1e3447e49b786ba1aaa4b1ca8307ae0f6c7754953954259a4241892692671edc1eb83db2232231c36686cf1eae2a3a41ec83d0052006c98693c1014520f65418933107a2b3c4d787b911be0f541ec89531522250c553847b1256025c22a895b0a92055c1b381a092a7254c240892a92a70f5ca968473154d20f6499883d12a6258c5248269107a297a4b1c9b711be435c45a88a713a24d8c4a1896293a326dc54188df07ae0f6c5469227151e21249f38a04936f152c2a68a8c92c72a0c46f8aa1244e51b24a9c83d12662a544a98a830f762af42a985dd0b9617642e9894315564d8ca0d88af0cb621844e889b32e7a496a4a9ca9514924dac8fb483d92662a0c41e843702b60ca41ea83d908aa152491b858912a61eec96e86aa92a70f641ea84550b1200a400d8a4904d2026a41eca8311be20f49e389571e86154445b8809262626a241ec3d507b220f42c48454907b253c46f883d1ffa246a41ec54b039e237c5418f43116e20249339227128650a441e928d137d20f654187b9074a237c4a98a070cb6498c946883c92a7237c3dc83a50d9e498c32d928d13d124ce54183d707b20f6c56e93cd12a62afc56d8ad3244e152c5648849142e24cc4b1891b13a6196c73c8aae92c7237c182922906b626da499c3d707b6489c5648849142e1b3c39c85970a960e9446f92631186258c45a890d03a6025c4994953a79a254c5678479154e2b8c242892aa907237c7fe495392a629ea9e8c4912b75254e54188df090a4f4457189530cae196455089c9244e152c48d946d940e4f9e18294c692a72b7424293d108f2254a775c6cd0d9e3baa4a9cae3074a2a0c46f8aa1244e281c3679263012e254a9e8ca8307ae0f641ed8927244e24a423c8e7912494f369f393cd152a2a642428920a79b2a0c1eb83d907b64f449e6946d157e2b6c56992271cf22b22a36c47f090624ba9e8c47527a150a67fe8a48a7cf2b8c9e6942927ce51b4a38c6570cb6274aa36cadd283611cc567527d87ae0f6c36686cf24f950a654a847915314f9e57193cd0b3a2b741d28a8307ae0f6c48d93e7151a2a5454c91191522489c0ea854b0e722a3c4868849116a534450253e795c64f3456e93e728362b3c23f8ad2a83711cc1d28a831ec2585455e53e78cae4f462398adaa79b2aac557847f151133861ec83db0a8e338429f53c78b125bf27f4c4591fd13ccea168f329fd30f541eb8ff7097a3fa27fac3d707b20f6c7fc84591fe94f0e26a81931ff14f06014801b261a4d9c04d53bba30e45ac25e9192a76749644bd53a5923e11ec2428a69128629fa7a1c7b91e8527361eb83db0d9a27329c3c38323054dd611f90c2907b0f5c1ed86cd0d9e20f29b9c30f2b614dae4a18a5a9ec30f5c1ed86cd0d9e3d829afc3872799166e2cd8599158917861d183a90bc14ba621b95f895470dac9744a0787ae0f6c503884915453d1e74b8a44939b1b3c7a349c187ae0f6c4e08849139926061eb83db130221244b953558f1e0f228acc8df22b149f65628849141d47de134892e91bf47dc539927d11bd4cce1eb83d908f259a453448df91be29ea98ec37718894b76b75895ea50b06dc0a5527d8a1629b2935c6570cb22aac79589d091bf237c536850d2bc62a0a46fc50911be29ca92dc267125d48de4af85891529488e1ba89a8a3ef142446f51e38cb22aba8e9c7b5076d47160e6815902ed46ee39987b50eb946ae13495da91bf0f5c1ed88dea32b099c03948eb837a1eaa41ec9d9109227b2356c5f10d062cb441e88eb0d59462e36c82f2a30705841a651598566008c00d94f69e0301cc1594e2984ce4bba4a3c01b086e251a420c7b3246d178648d89c485670acc71485e11f263c042e585d30c5a3e4c19188409e0342cc4bd8e45843a4082714cf9305660c5c420d06112f6172c2e983d707b2087c84e9091216618ac4a196be85670f5484189e10bba00b41ea83d907b6427485382b314060a54826827914ee289429290b1108241cc7148e4514d938a6016801b1c51210682682a5272a456485b42b39f2627841598841061225ea420d21f14910ace1ed90a7056612f453642b3a0c20f6c85383d9213a2784159897b1e020d64420852514ed3c062e585d312362924977831b204218b410e90b2908327841d98371298e59345428f0114f50ace83083db214e278483983bf1492460c15988412316216c48f93ed26ea29eca158a7ea3170f5c1ed884914e60c74b458a82a30712fc53651598bba00b42e5801b0d8e363c08751398bde556288cc6590cae271c7958a88a017482c1f44ff18f321e3c3944fe7876609d27ebc3d507b63f448b48f6da01612fc8c24f638f321dd27a3ca1f10922b2a7a2c54b12193cc62be8f3a95c70f5c1ec966894a314248c54a1b8a46162a0d4c369035127de2c296fc92cb046c7b6494387ae0f646bb493994a23d144b4491b9236098c524491b9e56246c5718f471e6224e44a18265129e) (ReplayFast.packedGroup 6 0xf541ed819728a64b047e7836512dd0cae2b586a10f5e1cd41ea83d707b20f6c36686cf24fa282c0ad832b22a639e450343a59e5e0ca401685dd053215ac35087af0e6a237c1ec819b14921f54b96838d05f657ec47b88f1112e23743ad82d101ea064c26c844122f9066e2b586a10f5e237caef890511e657ec1828a0f12ca066c505419d822206741d28f03129d0e960ce8111074a3cbc4a743a5833a0f5c1ed884902ee0cb42b58a830d4210dc3d7883d11be00b42c98ce1074a29242a395df158e241447993fd061e261a1d2c78f09d10cae21c9335114e23fc223875a833b05dc196856b15061a842ee85cb107a1afc1ea83d9033a45f48b68441232506761eb83db10920cb454186a102ee10dc3d785dd0b9620f435f88df07aa16442c5819703263f5c96085af06be0d945248a9f062a27b44f8819b8ad61cd41ea83d907b61244233916322f2229c22088ff0eb505de541832d0f5e1cd42ee85cb107a1afc1d288df07ae0f6c0bb819b1e5e06745468a910d4216641958849151e1b34b82849108ce461445588550b5e23cc49988c70df22a6432a932686570674546832d02ee066c54188df1e5e2a4450286cf084a2594547419d82ee27dc0cdc111129d05de0bb811115060cb44af89570d4229343d78735033a24f41b496970eba066c60a419d82222a0c196895f12ae151c48d893f044e24f20bbca7b02ee3c0c19681111506237c1958a551572153c22f8a09056206744f5838d14910cae7818a83065a17742e5883d0d7e0ca401680290bb20f541ed86a10ac2151c86d845f12360a6411e90f721da0cac0c8914682ef0f641ed883d02ee162c66a878f15060cb45468a950a8e2924016845b09d3046419a831927b5116e1ec83db107a05dc2c58cd50f1e2a0c1968a8d152a151c5248a0505620cd44f2417794da15242bf817715060cb41eb83db14f6116c365939088b7151c48d857f0a9213a422d89cf0cb61964553894315a513a62a38a490b2e1a843d78735074a237c1eb83d907b6231446194b511e623fcafd875d0eb60bec1ab83690cea39e454f87d3012e2bfa22dc54712360f5c1ec83db08b639e4a3891e31391116e0ad85471492152439a894309d2116c1b283691325116e35087af2d2e1d740e9890710aa4cd422d82691249151e39a81d51d7513a652487d3066906761af8305245105de22f832d1506237c0bb819d158e3d845678a13084b4f441fd8466833b0cb4541845f02ee1a8439a85dd0b9620f435f83d507b610944d58a0b06d20ac4b4b89ed03aa042c524838d258105de2cd8a83065a1ebc39a83a511be258c55e8ab9156a28242a3815b1542067442f88c70cb6272c48d835f02ed117e541832d0f5e1cd41d288df07ae0f6c424859b08be258c55e8ab9156a056c2a38aa1033a231c32d89cb12360d7c95e419d9176228442a85ad266a067422c84e88a8f2b8c4a18927090a2afa22fc3d707b621242cd8a83065a1ebc39a85dd0b9620f435f83a507b21a842a38ac71ec22b3c233849110aa45e48b988c708be49ac555894315b5151e1968a830d420f5c1ed884905aa1ebc39a8425158a056c4d583692d2e1d740ea88ff123621349b889c0884b166c1968a83244e10941b489ae884b489c36686a10f5e1cd4b4b875d03a6075447f892b123650d457189cf0cb62a9a1ccc5491e063bf2197d6fd15390cb641e8a8482ef0c1443141118bba172c41e86bf06522a0c46f802d004600a42ec83d50ba60f6c0ab8399158624240888ae10f72073c2d688b5116e22fc4048861084a167448d823d13aa151c14c8a1f042e0cb40bb80f51f9e07e44c7432d87aa0f6c197832d21c2439425e90e28a8f0e6441e859d123627545248a8302222b840e788df0f722b0c48485ad116a22fc43084250e620f641ed873915ae151c0dc81ad116e202493389fb10560c544c08357065e0f248d39383156526061cc883d15062b0c484811115c2073c46f87b90b5a22dc40483d707b621240ab85dd0b961afc0bb80f50a423f5a2ceca83107a0e640888ae1039e237c3dc8ac3121216b445f886106ba218c187898e884b073c3dc8597139a0e94461842513aa246c1ae8c02884b196c32c8ab312862b9a088ca83107a26941cc8ac31212055c0b88329005a00a42cf89810b3a1edc3dd8ae7123629244a18f3303d215dc0b78ad712e60eac46f80230052109408891aa93030f641ed87310e722b5c3c6c5770a7d167654183a5107a26941cc8ac3121227341eb83d907b616745598f2b12863a844ea8ae71cf2166c56b86590f1a2b2a2ceca83107a26941cc8ac3121227340ab89d115ce3ccc2bb8ad70b3a27544db891a8b3b16741d2865b118e21544c049d18b3a2a0c1d2883d134a0e645618909139a195c46388552dfa15dc56b898191fa25ce4b28aca92130f641ed85490aae158c56b890915c10e660b883d907b60e642a48a4d0aba15bc55c8909a79e14fc0d6878f0b750e6653685dd0b9620f435f873515061ebc1b586a10eba23fc4269417120a23cc0b8832907aa0f6c4e892c112120e641d9891b13020f541ed8ba704ee4bbc9678fcf12de0b5c186897293030ecc48d88df1fae0f541ed82fb028a1bf437f93fd1ef64bbc367861915022602484c7af06d61cd4350875d121221844e982fb063e565c52449d386d61a843d787350eba))) (q (ReplayFast.packedGroup 6 0x4bf443b90ea88b70f5c1ed917308b2008c1ea918d24ae21943ed91cd18e252c443b8c371f9e33b487544258bba172c35f83db0746064c80243a3874610442c2839905fa17742e586bf097e117c22d84910849117e1eb845903263fda208c17714c90e8e0bb811107b20f6c1d1439982ee04441ec83db073210441d1841107320bf42ee85cb0d7e05dc54183d507ae0f6c22f86a115822a7456b858515c2119c8a7845915662b8c24fc943126a121457344678d420f5c1ec83db098212445658e7902163fa4559445f88220e642ee85cb0d7e05dc1ea83d707b20f6c8a9916308b6124422f8a891cf22a3a22fc5dd0b961afc1ea83db22c60e6420883d907ae454c22d84910b0a1096212894314d1109653483d707b20f6c5718e7912521094563445b82ee0f5c1ec83db15222a9c2c28ae3128639e4567892b084b1214b4d441187320bf42ee85cb0d7e05dc1ea83db1e0610441f0916d22c61494b7e8a9087c3058456083871de10e6617e85dd0b961afc54183d507ae0f641ed839907c2104421286a112d258ac2ab915f22a2124422c89bf159510961ea83db22da458c292895b0ade58aa208c5dd0b961afc0888a8307aa291451b86a10aaa45b21f0c5dd0b961afc0888a8307aa0f5c1ec83db1d2e3a6c5228a2d0d42454a1ccc5dd0b961afc54183d507b60e641ef9162873317742e586bf02220f541eb83d907b60e648a983a50b1e3a5c5168a3b15c6250c1e5c917090a28fa1d2c11107490e660888a8307b20f6c3508a451d2e2b5c2c7849112e50bf62ee85cb0d7e044454183d507b20f6c17e915522b61a8425c8ac1098229141cc8feb1d2e2b5c2488acb021625942c743a38afe3a5c51442fd8bba172c35f83d907960bf41ed9179096e0e8c1cc43cb85fa0f641ed8ac1097a13540858ff885fb2a0c1ef82fd0bba172c35f811107b20f6c8bc84b70732163c1d2c965065b29cc2488a7685fb04440cd4177822205dc0cdc52314ed05de0bb819b0bba172c17e86bf074a0f2c21b8a8307b20f6c2c8832d07c210441d1917888230f641ed84bd27850f861ea83d922b60f7e3508a84865b0bf40bb819b0bba172c35f894315060f5421c843d065a1a848b743cb886e00a400d942d276e027217ec19b128610dc08883d907b60f2c17e83df1d2e16349c5892f00521764133823887bf28ec2398a2c8797066c21b802900360e94986942d01390e960cd8943086e594a1d1c4bf03263fea1ccc3d507b20f6c8ab9177097a45f2196cad708222aca17ec2fd0b0e4ba217ed3a903350afe36783050df9066e53f84370052006c04f82bf0336172c08884370bb20f5c1ec80d12cd257e417e938b1b1e038ca8c95052765066e21b80290036028c46f811103360afc4a380d105660f5c1ec966907b6161c0cb82fd0e821dd4195c7910ea10bf623a8a2c857f05dc54185dd0b960f541ec86bf057e1a843239181087245ba15fc4370052006c1eb83d908ea2accb34809e833705dc54185dd0b960afc35f832b03360bf432589bc865710dc4e3856b073225a215fc32b0e823cec0bb8437150617742e583a30ef64e2492e87790d8a29243e382bf07960e9419643cb91be2b3ca6382fb060a58d450743a586561d0421b83d507b20e8c3bc87c724ba29240bb855309220e94325916b087245ea1d2ca8311be17742e585d90ba626ccb0993e7132d0e8e1c595f886573cec0bb8111146e154c195832d87aa0f641ed917722be11048c3432b82ee044479d8a370aa61244519832b0c96266a195c3d922f60f5c1ec83db082239e451642bf87120f6c1ec8e970aa615b4195895b0f8e07740b082bf03310cae2af8553159d0bf61ea83db2775066e350967082ef066c55f81771586044451892e9071605c452a858708fe2af20cdc9a91506066c3dd817715860f6c1ec811114623a5c55c88df047a255c0b0838b05fa15242c38abd12fe0c3ca63423d82b2156c0cec3730d55066e5248269124e250c23b8aa082ef10dc014801b02ee066c5248269013d066e0888a3112c62a0c3d7823d02ee250c550819b08ee249a0cdc3a312862a841ed83d91d2e2ae42ac87330b32099c4e5865b118623fc91193de82ef2afc1eb83d908ea254a088c32d02ee066c11e8177065a066c088819d15061ebc4ab8f2f1572156419583a5032e0f544d4836922610e961ea916a8657255c7978ab90ab21cd421c9351114e23fc76293de833b066c088895702ee10dc541832d0f5e17742e5883d0d7e237c55e8565033a2b0411e832b14920e3452a858b19c21e3c19a432b9cce4a0486b419d87aa067411e916e833b10e40ce823d8c9a26a20cec3d92301066e0bb832d0bba172c41e86bf06522a0c0168023005217641e583d50ba60f5c1ec83db0d4215ac0ce829903360e9448d823d042e0f7c541832d02ee15ac0ce819b074a292448d8329005a177414c84370b9620f435f859307c20caa1d2c5471ec20e921f0c38d03260b421d2c7af11be151caef8a13120a0c1424f432b833605dc21b883d0b2606741968a830d4217742e586bf0849066e541883d065a05dc0ce92e91e5e0ca401685dd053215ac35085cb0d7e008c01485d907960f542e983d707b20f6c195819b074a246c11e8217084a0f7e8be918922da45d487b90ed21ba1a1406f83df07c2180c31c87e6884b008c2e98217005a) (q (ReplayFast.packedGroup 6 0x1ddc4e187632d451efe3df87fb0eee270c3b188a10fce24b2450c77713861d8c242847d15511fee4e187bf0eee1d8c4988aad08f62b623f3c47912451efe3bb89c304c61efc1ed87e70ff62b6404b883d94ba1f045728a3d12c215a48cf47fb93861ddc3b187fb107a269c23c89b0907b270c3bb87630c922ac423c8ade8ff7098c3fd9079012e20f23fdc3db012e0e6a3f3c7bf0afa270c05a884309460f6c3cd879304c61de404b83948f7f270c13187770ec6025c41e87890f7e1f9a3c4c7fb159a1e244ae47fb8ff625642a589548ff715442b18ab68f7f1ddc3df8ad912c22b440ac8e9513691efe3bb89c30ec61efc3fd93ed10be11e440589510a2e2a923fdcacd116625723f3ca4f14ba11e452c47898aae2aea3bbc9c30eee1f9c3fd826326ce079c05a88430f264c3c99691dd0a9215dc41e88a101a21e244548a5d133a192453048a9915225845728c4515a122a63df88a912ce2b54459c1590d5522a6324893b188a26b2450c937131225dc4b5898d13060734454483d86ae20f444b899d12960d9c5104897912e24ec1ae8998912f0d6c1b9894890c726745308369144120f60fa81f3069a0d3c0dc879b10851fee4e187fb0eed20be92582748ff71d8c3f38a67123a11f453e47e7804e00641338f388eef270c53197610ec6099c05a88430f265b24068930d281e1ddc3c487e7136a193457247e78c96191c4dd47898b9a07c42ea959318721c8c3144777931211d44be4763818219b442143fb87f623f23b0c55d23751d7e0fa810b071a0b223adc87d0c3641da3a4c7b10ebd0f6e0b683da8e73006c046934e8da31d8c3bf87608d3f0c54b9646558036093493746178f321e441c08f5106a1178614583548bbb006c049938e8bb319b4b2745d3872249722e5c4eb1da916b61a8834d0b3b1904a75459b84a209b22ccc7070e261eaa2c3d20b07cd156e6f48b9d0aba37722acced51d0e484a2a3c4d1097e444a28cc6d50c2d13a601b80db0c020fa2273cfd1122229447b644d98f6a4cdc1db449f80361d143a4976288cf155c2b785631cdd117e0e781cd03962c3a1edc1f503e61d2c1aa43cb81820f2a1ebc0c1064a0f2e05b826a8747006c0df80bb017e053c073814a856730fc5aa8c132b62310a014d05b08b2417200dc0292bc6006c53d9333274900b65408f7a803729fc00d897b005a0acc1e5802907ae280c48f952d04ce29a44e280af0cb607e4127882f1056211442b940d116629cc28c8a7a85672924134891e80470c9413a401b91be006c01180c500e60acc014851f07450cb615e86c6805b00a446f80230036365453f802d056638a4039402d80521b6418e915d1b2a117c1eb83db10920f2c46f85dd005a147c977866314f629b4233849f052e278419495c5065a2a1478a872e893f00a418e8d950232117c3c4967f144a520c4a744678052365497780230036465222fc91b25dd116e28f8d8c884b1b449e844118ac6499a1e5c0292bc6104417d80290046006c1ed891f00e617844bd8a7b1bf2074c2cb8a7314da109448d8a4925de27143e78c3b1b2a280c17f811313c24a34b968381150a253c4d08a250ac2055c1e544258052237c53682fb06120c0c4f08a0322ba0464141967f144a3ff44a74411884a10444bd8a7b14060c0c5248269266629fa212c0230ba6104410a802911be172c4bd96210a3e18acb5e441185f600a42e585d30db210443e696210a3e18ac3964411805229ec6ca92ef1e5629a4133847914fd0f863e196ac87bf1e6c3bb43d98f9e1f2c13843d58f6616b21e5c0a726ae5d121d2c383153d0e66352830b2d150bf60f0831905f90cbe0f082fd8f920e141e4402987320bf40148a7e85fb0bf49998a7a80530bf41eb83db00521e843a89158805300a43e2832e87474e9453d439985fa237c011801b07321484780439987320bf453d891f090a29fa1ccc3d707b6046c28387a10f220cbe2e585d31d3d0bf601493c10821066e2b094c682ef124427381a32595044634f869d0ff500a653682fd074a00a40bb81110336163a17ec3a3005205dc17e85dd0b961afc08883d707b20f6c8b98459065e163c74b8a3b145a250cb3483ca865f2a0c54287af07ae0e8c2ee85cb0d7e0f6c8b982fd08b23d6c0bb811107b2259453b8a69129e29cc23486cd0caa5802014c17707320bf42ee85cb0d7e2a0c01483d707b20f6c197845907aa0f841ef86a1097a13545598fff2cd24ef21efc1770bba172c35f83d507c20f6c1ef918887c304441ec83db127229347a343df87320bf42ee85cb0d7e0cbc22c83d511be12dc79383d707b20f6c2908e7914d10f562ee85cb0d7e04441ed896507462a1453b970514e50e8e1ef8a82865f0f5c1ed832f099e12f48b8432f87ae0f6c1ea417787320bf42ee85cb0d7e0f5c1ec83db07460f8419781dd0b761e4c234817708b20f568b984b722e905de0bb96fd15110cbe0bb83a307aa0f6478c817707460cbc1f08f0305fa17742e586bf07ae0f641ed856122ea462422c8a69128659a473c969b090a5bf449043e18746044454186a107c229121d1c399150610442c283a30d422b0425e84d515c2042c7fa8ab3012e127a1d1c39905fa17742e586bf02ee0e8c212803701ea0f6c46f918508b63ec409781d707ae0f6c8b984591eba3d7c2ec8185231a071c92b8865239a) (ReplayFast.packedGroup 6 0x25d44fe81f9202208fc813419f833e056c46f93672d9106ae9f69239049d067e18d819f03ea07cc0ad92d91152225c946899c833f0c6c4d8893b039e07d40f9815b25b226640ab819f03ea07cc0ad92d91332410c199876303e2405c124824b06ca26540d5892f133906ae2cb8763075207d40f887c127da217c42b81ab1212230a1b2c3650ec5145ebc687628637067c0fa81f302b64b643b18227147214a40fa81f302b64b643b182271292009c00c809b2d92145c9f68a2104d20c6a28bc1f503e6056c96c885f1016145c51a873f0afa1de43e293c9147a11e4515431b83ea07cc0ad92d9147a07c480b876312ea07e44fe831b0eb62902294c1f503e6056c96c8763044e25241b988a9251a288216cc92f1329067e0cf82d903ea07cc0ad92d90ec6091c0f8899d136225ac135826d112e1f0486288bf03f2215c4ca882b024a4e0c492952d134d0b660fa81f302b64b6416c819f1442225c48d419f83ea07cc0ad92d9033e246a16cc2d906ce246a16cc1f503e6056c96c891b06b622a4946894a833f4a34454415b8ec6091c16c826b033e056c2a487f1126a249c3b18529285a1d2411388af12911d26493819f0fe2218c49a82d903e643a43248a3d12c229749bd93f1267514a60cf815b0fe224d449382d90ec620c441e82270a521d2241ec9490ad228e2418c94b0ad22962294c935033e056c49b88310fe2218c29489269063067cb644749833e1fc44318935124e0b640f990e90c9220f456c45298ec61ed445f8857105621349c1931714564df44a8419f833e056c3f889350a52289c2b58a2e8a531d8c16c87f1126a056c123809704e24e6451c8561145d056e3f88935124e0b643b1824702b6067c294864d144e025c135419f924e218c496415b8fe2218c493876302b624ac4a4415b8fe2218c49a892705b21d8c0f9815b1442089c0ab937d21ce214c428884d101620c447f97450e92246452e819f1271056e0ad87f110c624d449387632676217c42b880b109a4df40bd96c920ea15dc2298a39145e41ac26592bc8a53218c83c419f80324c44700415b85b2249c49a88630fe224443b1894b12b22524399822726a6056c0cf885310a221344b088551062215c2949383122a103c700895092231fc449a82d91222295c51a87b5233d24463f88863126a249c16c87630e6605644888a21044e4df44298851109a202c42a883111fe5d1429487491232103c52e8e0112734e0c527491182b2218c49a87b50d551fc6431893503ea07cc1ed834d0fe2058449c8911141a31144a24911928207d40f9834f0f1e0d340b083db126a24442a4930f126f24fc2b4893c922307d40f9834d02c21d8c49c89350f6a054c43181f10d56244449b494183ea07cc1a6816111bd24fe4ac854f12b924f62ae8acc92730b643f889ff10c607c480b82d90ec607e44bb4863926a249c16c81f503e60dd41bf88632306252a49ac92705b207d40f98a61126a0d6c1b98a432306259a49ac9270ec6263449a81f9143a1fc44958a42926b07c480b49158f6a5c2c99d891492671d8c498c24704d5249e2ef85cd0bb61754b0f492580421754205491d82320be2484c6cb2c5923c62b288c78ac22a2a45fc1f503e20edc9f682fb117e2612457c56f145d20ce41988ae86cb07e44b542d983ea07cc16c896b06ca0d3c3c788f086cb0b643b1892512d607e40fa81f1133224241b2899104f2431a16cc925124e1d8c0f882d90c9241e446381f9204d0b6616c89250ec607c40f9898d148607e4451c22720210b6649289270ec607c416c898d03f2405c3b18925114609a449382d9131a07e40f981f101a230ec491887d2b261cc611f96f685b307d40f9834f0e624e1c1ed82d50ec619640f887b10c920b6448e902685b31d8c1d481f503e23c7c86990f103f20b644c189371186157447f93de924b249c0fa81f3124a4e1c3f88945143a26541bf8fe0924b249c4978a1d132a24947f0431b83ea07c418d4927914609a43b181f313122b944da892703f228543f88a3d044e0da481647f183ea07c40f9834f069a1e643f8492783ea07c40f98927147a4e1c4b0837f202d249e3b181f103e6089c1b490c4922f06bc1e448a38ec6091c13787d3114623c44b5431b8636462a451c1f5004e07cc00c8927114624bc496891f122d24be0fa81f11d0924b63b1892b83e624a6113902c914707d40f8892112ea228c742897091471d8c0fa81f3044e437c13c8c3b114625b2493c92112120d92492ca1d06d227f2491c1f11f0124860fa802703e6006448fd387013524763b188c706fe07e44a2491b83e640b248bc76303e227f4488c1f9202d242661d88a291e31d8c2ef85cd03e226ec0f08c3b11460f244dc86c113220c64351899503f240a246fc019004e026a463c1f503e625ac1bf836912ea4e1c49b48c583c24a7245fc303259e2842459c2192041228e0fa831f251a228a454c8a9116626641bc894891670d841b1893a915326444ed836712810d961b2899113b60da44fc436591520d941bd8998915326ec1b08a4280db046c03647bf9f960a7c829476393861efc133876312391fee28895b28eef0e4c778476393861ddc3b187fb14f12286ba183948ff711ec53347e78f8a19f23dfc7bf0eee270c3b187e715262a1c23c8a968fcf1ddc4e187630fce2ab42398ad88fcf)))) (q (q (ReplayFast.packedGroup 6 0xf6a4a3c15925965654acb49459efe4754baf49438bea466236dc4ff27aa1b6c14a40ff889e48bc2e391988003000400580fe893b036c24e4941805625da49fc5d50c161824030802e927b189424f874302dd1e060de878092771cfc3ba49398f760ccc18286cf2a9d24de03e9638926b508c6448e9692671e843c987269263182c0f885f30e22479c3448641049124be01980688c1b1834b8d43fb87f6109200dc01b1c7124b600d8dba81cf006c073446d803611b21f6c01b07d91d0e00d87428ae7006c2b9416b803605aa495c01b247524a600d938e849b006c126492380365cd2490c01b2e2d247e00d93609237006cbb4491980365d8a48ac01b2de5244600d95ae9213006cb0248ff80365aa2478c01b2c3123b600d8f1691d7006ca8548df80365072463c01b283d230e00d92209153006c9a748a38036384244bc01b250521f600d93b4907b006c8cb47ff80364b423afc01b24a51d7600d92148e6f006c91845e3803646e21edc01b236d00be00d802e8493006c2f142418dae1cdc28e82c70e51067e2bb88ec805700644cf40278d4e15843ae401982b60d5c3b18247005609243af82fb06460efc16082c3062e09b40cf80d1003207e41ed8a1913fe1eec12083b68033009c00c80a30ec617342ea87ff044e18b443e47ff83ea07c48098fb320523e0401987ff09a6549c22990228ebf1d8c0f8883d044e092401580d118721d7c3b1824702b609b41c0838f147a1924521475f83e21d8c3af81f9049240541818269148d20f63b1875f03f207c40f990108ebf07d40f892cf14010f6e0ad8763044e27f4454838707b60e044a28a0d263a27fa124c02b0ec6091c013801904d61d7c04d402b8ec6091c0fa802703e207cc00c802b259e20f41358897123e092244bc7630042006449089fd044e01cc451483d83ea07c401592cf02b60d5c3b18247004e07cc00c883d01a230e44518227118627f41ed8a0d112e09b44ff819f073e028c4a29743283249cc50885092d81225e134889691871d8c0f881f905fe405244bc15b13fa28541c28896907b07d40f8802b259e275c41e89dd04d222fc0689258917f17342efc5d50c5500ae4ef81f303ea056c1df8763048e09ac136819f072a0e7cba181bd0e820eb42e685d5005619e438f862c863717bc904402b803607cc0fa815b077e1d8c123826b04da067c1ca839f2e8606f40dc81b70f8a0f6c1d681df0bbe00ac2e6802703e2006406880a30cfa50649208327117e142409e851d0e3612b469991c30f122a0418d48bfaa3e0522124c76303f207c40f9901520220bfc12448a383e207cc4519010915f154474a48a982b627f41c48a1c83ff036434181fe914707cc815821923bd225e3248a1c90fb07c40f98863adee3e0a429c4a30fcd20f63b181f103f20c0c80a431b82b60d5c55d92bd14a509e67608ef504363b320cfc0d1033d093e0dd88ea833f09a40cf81f104f21f2c127867d24b21e6c191883c84f3067c04b827902b6065c0f888512bae564c224831a90a317342ea862c849f067c12782789083073c420476186ee1d82208c1cf0821213e1ba91d2907b54ac0ad475f863e1d7a2f0c1650bc120c605f8d6e905b03b465947f1863237523c5c1172ed91e1e2cf878a8eff04743c3475b8a3e5082369c6d316651d2603f93e08d3f006c123876325e118c631e92008a531ed4aef45178d1639f21b2c56d1f850d860e6863086671eecaa2424f82b6173400c8333012e21c40c8814d038a093c2ef802b2536139c535433384d200842ea85090a3a102ca9680970b4e056c1ab95c72b9e23c495e431b918e2a6a13cc927033e056c0cb8097285a2a4c56f864d04f2209c42e831b04d2296218dc15b06ae1ed445f427982b60d5c122424f82b6177c2e682c30e321b020cfc763033e093cb18972504f2089c4d889a708e6025c4d14279849e07d46c797252c62025c1b2424f82b60e44499424b8bde193a124c76313b6089c4c8419f82b60e443b1824704d607d46c7815b07260e441ab87632c625c94124824b033e26749f189a6833f056c1c881f51b1e58c4b9283930492092c3b181f103e640440fc819e8497056c1ab8763147229645548309270620b4415884f10ae22fc1da877f2685067eb92815b0722177c0fa802b0042009c2ed81f10baa07cc12589ff149e0494206903108b240cc0cf84348497056c1ab93208493056c1ab876313e627749f189e682b71d8c0f9815b0a2e24a4493419fa53646d20adc19f03ea07cc0ad92d904924c344cf809704960d6c13c972506c9092e1278249033e025c0ad930d04962964525972508e6293a127c01b0492067c04b899f02b64c340fa81f325b21d8c2ef85cd004e176c0f885d504d21f2413c9207245a089c1b08e93049e128c61d82d910fa30ac18d96f70666248a28bc15b03ea07cc96c8a2286cb28e45158473144d0cce0ad87c9133e067c0fa81f325b21d8c51e898906c207e44fa869f14290c6eb518a9308f22a1a16cc0b7102d09e651e8a2708fe28e2127c9f513e611fc4f1424b94ba292c23f8a5884931d8c498815b033e145c3e28249049625ac1b0833512d9092e0cf815b0a2e1f14124876303e207cc12581f911461d8c0fc81f503e20cd44c882792025092e16c8361066a24bc4eb42499266056c0fa81f325b21d8c0f8892f1332) (q (ReplayFast.packedGroup 6 0xa6cb0d8ea692170bec0e181b51216052a4bec97d1321264e3ca87a30d862564396499185f623a40268ef3131a1dc42cf85a1131f065c2c7498d9e0a0ab4753497d85f61e8c0e181f705ee242c46cc8d912e70134779829b2c363b2a487c03b021d242e0268ef3235e511c765829d1da524161538fd291d33b3c75382a91da523362d185a5119923661508f04919b182420647e589ba18843f294488eaf0e4413a46f585aa0a52340d4c31bc1196ea748ea68c43137490843b98b42168c02591f91dcd092e340868303573b9ca088eca820324145d140ad9a8647b2026c6f5049601340a281ab0cb5013612581ab001a3be43ab83b91e22092c0d5800d1df218840568437009a3a3c10e9424809b06ac77c83b91e220f3412592551e2a1bd400681eb0c420404a3e813b1e263a9c982804d006e036c43287d900ea54ba3abc21b0ead1bd637a88b1921e3bb237ac1ab0c421b9c77c94cb077202b421b8ed90bd60f8c43387df0c3a19d477f465b801a3be43fb8756835722c412581ab0a921e743ca87790cb61bd416392b48deb1e740d587950a921de432d88b10772070c0da86f5029d196e12585f30e32196c16186c49163152405683b902021154040952e8cb70ee405685490cb51d5e31081010b3e16843ab487992e638723fbc21d1d151d5e5aa8c3f0aa230f2310c24b0eae188425d88cc8eaf188425b8ed88deb092c05685490be61c5c362865b8bae538c22a462184964954056843707723ca426884c31d663d3c09e8f1502763a642f685759df20034292d48b2a490ee62d9824b835615243ce87950ee506ae080824b035651ba125c59f0b42119c125854b0aaa2f3a125c5a10b3e119c5e48561178d06ae080859f0b4206ac7778bba8357167c2d093b8820302b42a481010f2a1e743b986f5012e3bfc7828753131a092a080c1ab0fee495408084bb09a23cfca708f2882030ee412581ab0fee040405684371dc23bfca7194e10b8e175c76c86c50b5200dc2f786e71dda0fac38b871b10ce3be40068ecf0fbe532c10d8620849706ac056809702e210dc2cf85a5166238742ba88b111b211f47708eff29c65384319824b1db10ee60d581010e9e354443c41ab8a4a1d5c08080ad012e16940d58881077106ae2928757081e02b404b85a10b4a25f40d545258eae103c08085490f3a1e542cf85a11a323924292865b11023d7ca6f87730ea6394a3abc7f70976541c37a465b881e49544be43b99a1e11ec58141ab8cb6386a080c1010eae070c0da83b903561d5c08082bd24aa0b0c1c985ed1d4e00340e187a305ea167c2d08ecb1dce3b3c25d82d71a9e35242a78d4a8bdb1c5c96a410183563a9c78281010dea0a6c0da81ab02e202b421b81c30f2a167c2d187a30b421484373832301fa051c3938801287621ac16785ed23da47e43408f288deb06aca818ebf0972133c75986f51d5504060d581012a023afc2628eb682030a6c4c78757056a04043fb8f0502e20a6c07e927111d226444858f67121f167c2d186668fef06ac753410183563a9c3ca87a30e4a1b9c7768f050fee131c0b889910bda040448780371d1650ec76c45eda4e223a42f68efe8fef168c2d080d7094e1fda4c8c67f0d021a0c9548f0c931f06d40d581c30295196e23d8b2e835706443ab40af815e196c0d5497f997a153c65b47a78ac2152c663475792fe15240da81bd0332491c05680970f2a167c4c6898f1e3a264c3d38cb91ca60dec1ba87571a3226446cc49938f2a167c2d08cc31cde0dec1ba87571a3e368c4c8cf5f058a5cb23d3c59f0b4a155471b8ccd168611f473989911e7e116479b87a70f2a1a1c33e4991a8ce3c2c11f8f58931f25fc0568097131a167c6e5898d131e167c2d085a50aaa544a4c7c59f0b4616847318e6f0922394a4c6c5a5131a152c2a78e2108f62cda4c6c5a10b4a262423d94e693132cbc2b08b3e92ff15243ce87950ef102b62a4879d0f2a02b43b9898e815b16842d196f50b3e16844bf80ad1c1a169491f897d9dc2149477344e189c23bb2056c97f0a9206f42d0897d131a1ddc2d0897f132626342d280ad110248fc4c848818b46168492394112dea012a056c97f0a921e743ca85a1015a3b843b9925511023b9c4c48ea6932b034401c94ad00e5264e684854b1a0d263e4bf859f0b4226344c78e0c932316847738ed91a4a3b824c7ce130aaa37f24c6c98d0ac2152c707498d9c06153c6fd49898a4a12ec6fd497d92fe16844be8987930e158cb7149879752152c5d24985808e0124a644983802652b24c0c5e91e0925fe4bf844908763d224bfc5a10b4a48fa4bec59f0b4225f45dd8bab0aa62f1a4bec59f0b4252e41b28dfc92f71444963497785ee0be418b829692eb15e498749178f421e4c3348665120f1acc3944905ace62e1a0bbc90710aa241444f81768c2f0c5430b963305ea1e3c48b47e18d721f0c3f0497388f611f472746b38d761acc124496f831647824b5c299052a0af477146db85320a5415a8ee2823f1b6c08f850092d31144aa4496782da1d2c77183511b42485c74b49658e7e55da4a3c55d128d258e015897892c3072c2b88d7292bf089cb67937c92bb1f54996495b87b605224acc5f30d8d255e02e93ae92ab1574ac749538f1e1e6c24f867c92a341ec1539042929f02fc017494b83a65a5a4a4c08d0126) (ReplayFast.packedGroup 6 0x168e00092fe8b430004bb3459f8002547a2cac00123dd15d600092fa89c300049c044df8002546a25ec00124dd12ce000872e896300049c2449d80024eb224dc001114503ae00080ea892f000443e449580023512028c00100a1097e000825e883300049014413800223d21fec001254d0fe6000871e87cb00043af43e38002479a1e9c0012439038600080e084fb00043d541c78002071a0dec7af2bb906ae0ab87351b2d06560e6836f2e6e0d8207dc30f0a22531a03ad1d5168101360008957081100366d0932a800300340008ea700ea04ec000804d082612c4776400d809a126c0de8001009a01d40068ef91d4e532c92380fb1dc20f8c43287db032a532422c83f911b204ec7764195809a03ec1f188650fb606f4770807529b2535a006c5a500ea55040de804d001a014c07d8edb1dc20f8c22c8865239a21dc6408ec6801b169403a95411d863b6c0de804d01f63b841f1920b29b100060de804d0002111c21c8f488003003402680370002036c25f800991ca0f92000c1ab0b4a01d40009541009a00dc1ee800d07a609f42f7925710ca1f6c8e681bd0012495479b8f3f08b2536431a84191e0e003ca8e8195092a321a004c1bd009a00dc13e925710ca06ac1e98f4b1ebe002424b427d835612747ba400981b206ac2d280750002550479e8459001a1f6c41a91cd29b2002478483fd04f9127692a8f58801317042df800887fb0b5495543d3809a111c21c81bd1eea495479f41ab809a012c0d54009883200241fe41ab835601342f883d2800306f400043d3801a5002000cee100ea535c02680371df203eca69886f100a21943ed94cb001a3dc422c800107f906567b492551e9d03ee02684471dfd013607d804d1de6114c07d93b100e903ee03a81951e5a0f4c07d804d1de6051401c80d100e6007409d82d3032e54ba1e9c3d300ea51f47908459037a3c921e9c00d0b4a343c6888f29248e3dc475543b98ba21724315424b99fe143c67d41b59a7a07e466e4195832a06d20e1c603102506d607d85090f2a167c2d187a30e52199a0cac0fb0772065207dc6211db101d603a82fb038606d40a7807505f6070c0da80fb093a1b9c745800d1d4e104c1e98ef90e2e50fc7828ed9049612f47d5449d8b3e1e8c24e8ef90d0e12cc75392470ea112ce03a82fb29e1127603a82fb038606d40a383d39d1601d410f94cb0c320134779949707a63b6421b8df30aea1bc4782449b8bde3bfa1f4cc65245231b21e9c04d1de6167c2d094f280eb01d477081bd809a3bcc2d085a5296501d60268ef3292e01d477c94cb1d163b6401a83d3087217ac1f3886510ce1f6c3ef81bd08fa116430f87f7299106f674594cb18e253243fb91f51dfd01d60268ef3292e3b647458ecf07d21a1c76d8eff08b210e43ce81bd0c6a44e443287db239a536443b84191d863b1c03a8251251e09ac11a82df077e0d421f4c0c5009a3bcca4b849b07d23b6224dc04d1de6525c76c86871dfe03147458edb087a0fc6024831a87d33be474583d38bd6532c21c9525130a2194a9f87db0fee476ca6443b9892a0ee479a8ebf0962491c7af43b9892a132425994bd1d550656006859f0b4633e4191866681f703d40a3404b8be22412008c5d10d8900360ca8011027a004407d800d06ae06541dc804b1e0a3a9c1e986e70e463be44c094cb01b6130473d824b07e23b64982886510d6219c44688c90fbe127424d86a90c3a137c1f443f1809a3bcc2d294591b72116477043e98f621ccc02685950ce619d495f43d380960fdc00888810b3e1e8c3a8404b81f60ee41e985a30b4a3c141258edb29923a9c343947d09823be474589810096219447d8ed929de1714a4d404ba99607ac1f84011809a3bcc0e181b50022052414d961b00963b2a008c19502723a9c44085a51dce3bb41f495410022137476d401191023b9c25a801087d31e5407d87a30e4a22c207dc04d1de6168400687710b3e263a006c19509c2196c0258ecb0bda03ec440800d1df20fa4310c04d28ca3bca1f4ceff0bce3b9c0a28eed096a532c76c8621006e0fa492888670b8a1f7ca8c86e70cea1872310cee71db63bfc76c86210bde00dc805465b8cb613840ca948f1dd9196e2f684e1032a510c07d45ed89c223a40ca44e19e0a3b4c1578ea7009625ca24bd4111e1d07be012823a832b17b4767404b8bda012c15282a31e0a3b3ca7a80fb0e3222c207dc04d1de649542cf85a11df23a9c0068ee7027a3bb4a3281931db216342588139086e3a2c3fb9424809709dc0ca80fb0bda3b3c0ca80d901ea09dc0268ef30b3e16840f78ef900961ba492a8771001a3bb477384b50fca535c74587f70066011c49787f51002125a1f8c81311823bfa0f7c0f504ee01340f78ef2832b3b4c0ca8ea683df5d1c02541958bda3b3c0268ef3288e07bc78284e1009a3bcc09c81951db217d41f841959d16013477992471dce12cc0ca80352a422194437888d0ff229bca648edb008e2334032801d018a4ef20f7c5ed1d9e013477994471df22604a65924703de3b9c78283d30d0a138437784b30cb61d3c3548eff11c6230440944e18bda1382474c29b0e3252ac9cf48d99dce1374a6445ed8bda23644c645ed92fa00342f6804d1de60bec14d81c30f46242c17a868d132203d447487711325264617d87a30386242c17a804d1de6))) (q (ReplayFast.packedGroup 6 0x357a565d4a300d52b2631094fc958f28a417a4ac5a3ae0522561c1b1037e02f40a7814b007601ca560c0872a992afe19c8abd8526175c7124aa5a56e5c0c5524abb83c20eac90f9273154902b626a80ac95230e7c548839a9573021c11d49f783b2060c04984e113ed2ade99f802f156b29ac2f04ab3a5a6504a558c03f02992abe311899907ca0e6a556c7b90f5e39ca555c095011e2442554c5f12c96430a360c5f30b821b02553ca2d2019119ea0384671c91244e3528912954b182c2d24aa1821a23c249bc03f126d2a76141839a953702043224a9980fe5614a224a9794c6581cb524a958f421e4c3944a8d9c9647ca525c3ad04fa0f4c5254a278f322a32067c0c9019e00e446f808d144d27ee4fd8754952743bc43b917e8a6b0d0c29a8eb895230ad41aa4a8fa5ee1c9c36c8216925702344954a7f8c8229fa546c64514512a2e0e38a8981d226c2543c74b2ae92a1653385a0950718840514a4d811e025c017839b02ca2932540c1c705d30ba413e4a7f868208da53ec5ed253529ee1aa839a94f3108c40b4a779b1233bc3518d86948b359c69e8a4519fd118e27e8463038d21ae3e7886a94e700042054a6f804a030a536c8c1041d29ae3cc833d05f129a63678d9094771da451d4a678f320cf417a4a6580ae0852531c39b09460e52153d06920820a9c7dc4a61988e303c6148e8d1845297e12387630306024c37b4a5d8f86168252dc31726b529661fe821494af09f41fe8a2904292956173827c823f485c08f4a5389a2135485e4a5189a22202527c88109aa436a526c28906a9292e3a282489493348436f82488e073f1438190b6948f074c4a587851d9129161588de694872cdc5818b35160e0ac458549899312152c2a78b369483006c4994a1f8b9e287a51fcb2708f22cc251ec0eb253528ee3b7827c94730cfc0c1839a946f28dc26884d3221928de88384d5223d28d62678fd89467394472b8569177928c65e88561179928be26a84d322c928b626584cd098e45b2515c60d081128a637086dd0491289e1ed81c6944b05ac2a24a238476175c14c4a218c7e09f250fc5d70dc928763db87b91bc92866384871504f9285e8418a159f8a13448584a1384fa0d5425886e494230cfc1ca49fb867e071a47dc70f0e4209f237bc3b107b623d2379c1b1037e23ec0a346f182b61cdc4fd44fd80ba13f2377c6ef0de2452c37991408de31bc437b9142941f00d42f59296941b372cb318b969417248c3934a09825604dc0e346efa20243f437790fa87c327ec3cc83e0940f01fc7164a0580fa026a501c6131ec9280604084310146173c91e89fc93ff01f4af349fd83ee3b040e385e30b4927ee35c89f98f861dd24fbc2151252178c0e349f58bde111c4f9cead117927c60dc81b1033127b63cc878f0e4d274e4f589d3170d27ae1ba8373174527a60c68185038d279e4f3837506e62efa4f3cd9b06fe2e2249ac07f0c864a2449a843493cb2e7c1b98d8493c754d41b9837516b5278622c89df98e227767a0848a93b7075c44849d987b61e8a4ebcaed06fe2c824ead06f08b241b24e9c37f1b1127462798406939f04fc0968620939b04fc4e5c12d038d272602385ff2949271e0978141038d2716156907a9173188404f45279252071a272c0e5005d138e06980cb038d068e45c88b5113e229c27184e50f0a068c29349c382b21ccc6cb40f3837206fc07949c18e6e1dca4dfc743135526f61d682890c4200ba4ddc3db240926d64da8afc93730e7cac482ce936f1e6c34cc699112d26d664c847b1941092e1258d0292a31b3c4a849b389be18b24d8c4b1052924f69098d950c0e18b2010c01f00420074311893c935f14f44d549ad8cf258724d5c63f086926a629d824e934f2c246b0847b1acd26961a5823a934714f421a49a188f6306a4cfcb0508f634da111c30303f2088a4ced6951619266e39f816e93330eb424f827c932f0c943e78728932705a4017499187561f4c26f498f89660e7a4c6cd0119ee11e467f4985994a32742878ca0930315a42a78b9a92fb05a44b9c165005d13f627e93aa91cb00fc09381330c42239404e817f00a1255e37395cb0a2215848c7495183f20c1c8f2493183b224be4a48148924306c49b2490b875e04640e349059dc65a1a47dc107021a1a7a47ac1df016a071a40dc9511f75088e111881b244923be62596e88e8f309457b8c23189639b2238c4290e8e23bc23848e9862e59fa30bc2830702185a472c9630c4200fc454809c8b731f1c2bc85b8837b15bc0de48e383c6046cb4448d987023daa466c69f04c123261288da09183016c02b81c681e303c434b8b709163012410f892e9147167c0bf81c6911b1b5c28e8728910322044469005099e3fb2446c4b709723fca440d6c3201921f604381c690d71b64adb44f98e6a0dac27c46479026328c64b8647194d204eabc8db30c9a37b2400cbfd17de340c1828bf2800300044ab47f7800224c2306c0010c19195600086548b3300042cc47f5800257423f2c0011cbd14de00085368f5700046cf47a380023af23cec0011cb91e5600091d88ebf0004674475580022f0a397c0011a191c7e00087548dd30004bc346a980025b2a344c0012ea51a1e0008f6e8ce70004aec465b80022482310c0012c8d17b600097548b83000434445bf80025c722d2c0012339) (q (ReplayFast.packedGroup 6 0x31446a8a010f3218fc4df874312a60934915845715b6025c55789f520d523564a1800316fa034431286230f963e0c11f8f8914021e6431f8743155e025c91547f780ce1fbc3128e012522004c8e180670f962df43f786231c02101436b89992522011406980d104d218940628003009a12f41f2802115b6060c0c28f8920d641e4aa1831a8fdf019c31286232a5a235477d80d10cf2034c5be87ef01022ac23f7c8d5212e03447cc867900ce189433880c521461fbca2f90888fdf116477d843913e621dc3f785f1207a409c3fb90c291ab19e403388d51286000c040952d0c4a188c06880d316fa2ac64df83f90f2a284e558891491ab19e4033862528be23524eec0c51f1a3e3c3f7882a91ab019c3e58b7d01a209a413386250c4619c4062800313ba396450987990e86254c1268adb11aa2abc04b930b1599284e72c85a1251e54ec00349dd81a6032c068952d04ce19c40628f8b1f1a3ebc7c784590fde27746d48f810062025c04789fc940312f41fc879509fa4a524fec6230f964a3c99f89fd004216824eec4471d5a495a43bc45909165e6c43b49a383e2113c50040078636001a46acf8920d627544fa428189165e6c20b4005800a0a02299c08108a214cc217482d812a00ba27ac4e309ea2062415c0d11f0120765c4858e9033138c1aa82ef14250c4e04a83128fdf536422c89dc80cf4c240334313811e0f6a033c2672eae0314033934b25a63dfc99f85e52a5a011418990890fe63e62189cb8504ce019c3058269267e015c02d801d00263dfca9692d30be6000c4289757062640bc83e84e3047e054c835955513ee2e9483f845508b215246bd8dc30d5e2e52189c447170a099c033933f008a4b4c2f2928f03ee2144bab86190ce2031418982fb05ce1fbc4fa9127117a08844338819103a2214415885d091a344c9128cd68fdf099c99f805700b600740098f7f2a5a4d2c30580031f0619e427184bd047e268c5c88f888627111c0338b8504ce4cfc0228f7f2a5a4b4c2f9934b2eae19c4062831b088e3e347c18f9b1f0e18dc5e48f9519123e3c22c8d7b18360c3c6e1406780065d5c06283132112409c0688f99008e019c304862d0bca1fbc3f9d209086e554a3f7c0d11f32034c33c8671018a115cbc08e0113e610dc2228433217614c47198b3280cf0c4c84480d11f3200d433d8269204e2e1481e800304ce5d5c062952d212e180c03387ef214648bc0408c89086a26cc04b84272dce41e23f7c4390f0318e45e14067a04e3e640238c3920ce309c6078067060a52fc3f7431380062e1413397570ce2031406882690cf219ec0698313205e3e2c31b823f20d620b4304862d0bca47045cd878108ae5e0470087f311aa10dc2248433210a14cc2988b3388c612f246ac8d509151fce3a78753210a065c2288b8908651e0617d86090c5a47042f2906b2032011c0698003018a10140268b33030610dc3c09509237e00cc3f98064973741649248d4117d64d641138a73180e0cec967482d970a0c4c817823f20d618dc80c80d11f1619ec1348003018a54b483e8603105a26cc83f843d178526cebab922f010210d404b8b8912ca1d9c2f989b297130e7c1cd82b5150d20b680c804720b249246a082d5040653b40354313800619c406284470bde2f3c18989f5006a2ea445e43138c1218b42f9867b0cf209a4068800304ce5d5c3388f831f3618dc11f8bc91f123e540cb8bbf173620b4700931108a20c4c01f8b8923d22e62416c0d10c1218b42f98f9b01a652ac02687812a1220b41608f8500963dda5dfc40b177e10125e7c5ef088e19ec33c826901a219c4062952d179e54ec9044bd1a02208fc80b4bcf888e5d5c7c68f831f0218dc11f8bc31f123e3c9178081191210d404b8f9517923e6c2f9862d0c0e137c90c8bcd8ece0e6a5e4c5ef099e1d4c8ff4bc380ee1164a4e94d8977f57fc2288e00977b111c9044b9183ee3b044fb8b912aa92ea622b886f25221fe40228064974b322421a89a311ae57ca5cdcf8726b235025c8c34308aa28ec1cd47f38fde1fcc41a91fd0c9e1d3c1cf839b05360ad4194953720892e26304956909c6060c06986210cf619e459995ff1c02102c21984f10a7a09f25c2d75704ce53aa5bec01912f12b861ed802f01c2052a1adcae106b62df41b48b9096e31eec4a84b3fa7aa199a59bc46304f9001e83f907d08b2122c441888b239a1fe40038064966b190413e4a9999fe4af467740a38f9600fc1608191058e3fc439496c901462a6c4964a81a9d61904a228a99007e2a02599d2912aba0132597c70b0f9607cca2b89990f2a19047124a8b875a0d1454549d1800227440e34a81875a0ce41f183f9059d29fe8a691311fca012c87842e985d20ebc53f833f15010ba61d782370eaa19041744b27a166087c7c94b0f8422083c2e2947a8a7706dc283853b09552c2e4008d03061e338a583cc05182e0c1462a4b03a4b209e45814adf95be0cfc0264b0387fa084257fd60d2acd2b9e30386e495cb077c55092da95c7081c017435b86b60dd45c24ae186e60dfc1b38d5c95bf08dc11a85cf2c5d2b6e56d8d8906d2355256ec7c50ee92b6e1ba835b1ad92b66b7789d3051207640498ad7918e127256ac5c109620b42569c36d06f20dec5c84ad18d2a0b2a567cde71a7a5b6c5ce4acd9b5e33646d88d79263e) (ReplayFast.packedGroup 6 0xffc003877d04520d5c4fb955514c6472421b8453067605b44f09033213e41242ed888311a6123432785a90ac2210477745db8bfa0f3c3ed947528a219fc34284db095a426a003c0c50ce2019c06880190cfa099cb0382692a5a197c065865d01fe3eb4ac88121003a1ea406988c107fe0114003922f2952025c0b68a632dce2b621ffc1f10f52031443389f714c605b4a54897084ff19c4033826704d254b400c867d0cba034407f87a901a63eb4460801d2b220484b0380cb0cbe3e5c0f887a9018a268c13f89f7295205b453140ff818a03fc2f385fd07fe08a44ee861d13c240721ffc0ff0bfa179cb0380d3019603145be83ff0bb6187610e8aca8bb703142f3901917a240444f08447141e22f431b901d24b221a4040922f295247f404b864f0e9e2e221ffd6070f363e2c433844713ba3e0c0408c89245e52a431b8f95012e02545e48a9714c600bc7cd816d06aa597493c896a81ff581c0628f9701fe08a413fc9df214108a6227922e81ff3e5c02480c5137e421a00cd52d00ce09a413386710f5a1e443c787970f8a1f44068827f212e031430e8f9904521d6485f903d003203fc83c90a30c72116443b807718e210dc21d88751e3621fc50d83fe8033031481e869d0082176c55890a3003221dc3ef84372aaa138a3acd0bf0bfa419c81e821f0d3a187c46580ff0fb6589a34ec0410bca466443890a3086e21da114c0c50eb20f3c0628e3d217e17f4844903d141e564c34e84e304522e6c83c422985f60d5ca7481830c6609147e5839f0736414c413829b05860ca442e90c303fe0edc1148cd68eb342fc83389432111187606980cb0c3a511411283bb2b261a744fd849d13a641e230ed4eb0b9e5114112879d2b260eea13fc06701a21f443e587c50f2e1e3c3c8952d04d2099c338861d04fd122e01a89c884ff122c0628f8d0eb20104818909503da08fc2f3906d110a53a42ed8fbf211a00cc1e880771392406c0f8869d09c6060c3199555073e0e6c8238a4d05360b0c19480d9008a42643f1883904fd221684a85e70082034c062905b1282087c5c2862109c618cc17a88f1042217ec56547599f1a38f45be903120fa08fc22388bd20da219441a875929d21f7c7df84e3030618cc1cf839b208e0a6c161832901b209fc84c47598eb2416a30ec67100ce099c134952d0f221e3c3cb87c50f961f44068848b018a0f3c442861d0efa53a42ed89712392277c8508fc10bce17f4019929700321f7c27181830c660e7c1cd904905360b0c19481ff214925c67c1843d1f1d176e020844f2aaa48bc27185db0fbd1df607f886713be1df2433cf83047e3e2221ec43d10ed1876338806704ce09a4a96878f0f8a1f2c3e880d10f221e5c24588850c3a031471e89df10ce1df4040897117362b6602489bf20d5268eb6f903a92e32df406284e306a61a741ed8adb202e00c44e4907690cf0314338806704ce09a43c887970f8a1f2c3e880d12a5a1e3c24588850c3a38f44ef8b7d079e034ca7487df0c42138c0c1863317120e7c1cd829b05860ca443385fd12e22e9491f85cf012a2934b338317042125c68e490a5209207fc7e04867a076421c85090c10c6e111c2998bc921711f7e0db894915211a760db82e5166518761e780c51f1638f42238f831f2e18dc11f88770bfa3e247c794e91eee00dc92b886510ce21a4a3a87df23fa1874327869d1f360b0c72a839f012e48ba442c48b12e222145c289a309c5277e21e887708b2277c81d49a38082034c06580c516fa2b648159065172208fc92c905713465554014843713bd2b660208d4105ee0bd44d18633176e2b6456d4bb7a0ee275410f8c1a970b06dc02080d301962df45c28b9124b2268c536802920ba23fc21e8da89723306c611802908e6113c60c4885891625c45be8049018a034c71e8b9109c622145cdc9d302c22b6a442cb9b20b240ac82b844713ea22f431b81830052219c434839b0a6622148fe816d20c62ea624689810c9d2e6e6a082f5177a18cc8354b91818a01240db8b8520b2419422389f5141e22f4014925910ca016c53682130fb623fca3f4b85823235024b8cb85047e3e0a4a0c9410032262cb04830512e12e167c48f870eb3350408c84e305ea18ce0c1833b0735122e06980cb018a07cc03f94eb288a173c5c2848b212a3e342f3863313f612744e9906c8c67555c1ed901b00622722245d445065253ac2eb86331b4201fc0f980d3019603142458049172201041ed84e313f612745418345086e114c3ac85e70bfa277c22c89d520922b4ca6d95a121351d6621b90a120ee42e422c87590502501c5db4b919b420314003ce59000d122e0628f971f1e27742fe843d08b2320424580452942220a5c2d4eb0b9e5114112879d24b20eee60d8beb181e308c1dd8c2893bb3e3c21e89dc8f3b08443ce961091e3200447883db2ccd272610e89c89667077c53649e1887a2782566d5ad1f1d2ac62fe8aca94f70aec53d4a0183e601bc09681c70eaa021c4b949f380de237c4be839a937f111c18d4943843e283a46ad2131a811fde2e285d10d7d0eee9c1923907751fbe04389c680cf19e403387ef0c4a188c3e5826901a22df43fb89430006235450087990c7e1d0c4a9824d24562b6c04b8aaf20f123563f787f71286000c03382671b4202043e58b7d01a209a431286230ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d7a3ecc555198518e66548cb9191a18e495e43fb980e2ffc6108c1f07f630723d4c43b20e91e766148c230ad22d423cbc97d138d1df6a048b548bbb056c2ee819886b70d4c1ad4759af02284a3a7cc2906ea303a398c2d10952139a35fc93714111abe1a480ed05311a761a9816513620d3a342c6db05a11a0e2b48b968c9b060c4a484e28c734fb42b2885b1a9e391c44f935c8c670e7c1cd85db8506296a2adc5630ac22d6a246c48b1c1a37f42ab8baa89172ee44c344598a1248cc62343ff8426004caaa88c0845b108c70040af83f202ba114c663201d03fe4f9890a81a7248c4cc4067875a071a02ecbfd16150016033826700ba1f2c33e960701a200147bf8671018a034c07f806704d200141338f7f01a201743e5867d0cbe581c069879b0cba0484ac9907913c639c456d412182b6006c3ba40d380ce01743e5867d0cbe493c13f80d30196034400c80050452138c0c1822d029204840ff422d8a3a597a090c725058638fa02ec06704fe034413380051efe09a402e815b0242010413d822d2b2641e44f1808d07b62e6c271422d80ba019c0688267000a3dfc33880c5045a03fe5e888671346179c07f427b8f8a19f43cd93fa824301740ad806701a6032c0688267000a3dfc33880c51c7a0484046809307b61274a22848b07fd04860338e3d00ba034413380051efe09a433880c5024209ec246959313c63e9c8a4845921a512360338e3d00ba034413380051efe19c4062822d09172f44433848b0e622db2245c9a308b317fc565427b80ce38f402e827f01a6032c068801904ce00147bf82690ce203143e28413249e19f4a75879b0cbe128c3bc8229064e322417c8da728a609ec1ffd593217e409c2ff8acb1f3109ee5e88867008e39642ed412180ce38f402e80d30196034400c8267000a3dfc1348671018a484c92c827b0242278c83c886708b201ac58387f90c9a21bc45e906a84f709fc06980cb01a21f14927867d0cbe128c11492db03ff00fc2cf40d981a6032c2718891299d0176033827f00ba0234049818309c62df41ed405d80ce09a400280d1019601741338f7f2b26034c13f81ff04f6122c17d835707fe12340a980d8891b09fc0008a911c0a4fca245c06704ce00147bf805d003209a49098d4120cd0eee5ac8b4d060a2d3a13dc06704ce001406580d304fe07fc7bf80d100ba564c00c82690f8a493c33e865f094608a4271818304f6484c400906683ff01fca7589fb1682173c114405d86ae019c13f80d301a2006413380051efe09a411683bb00ba138c0a9818303fe0104aaa8453285a122c319839b05f22a1c24682fb29d2052428480d92bae156c4c095631bdd12360a9806701a2099c0028f7f04d249646a080d88917019c13f84e30306548c70080052cbe1f9a0ffc06704fe0174271818304d212341cf848b058653a41cd816506520a6c1168633150e38f406986210776034413380051efe19c40628b7d03fe18e40098095080e102c41f8e008c7355540178437008a176e18d8fbd006640644e4908683ff20ac7cb8f8b1f0617fc1e686371f0a3ddc0ff8f9a81b309a406c8a610a9250b2245c06704fe01742718269091a18cc00c8267000a3dfc17c80d10ce2122a246c06704fe01742718183045a034400c8267000a3dfc1348671018a1f1413d867d2426496422c84a3100101761dd822d00ce034413380051efe09a4338805d1c0a19f43c787c5091a01042ed461d832229ec1cf45db96fa533cbc083da891b04642458b7d0fbd122e0628d4108b338f47c3901520b2122c83243bb845a019c13f80d30196034413380051efe09a408d889103060eec13d83ff85f6046ca748b890292142428d858f07fe575c21dc55b1302598c5d143ff96a2308c60792ed05650eee0a9811b24b24b6c9b78b511846309c07a921b183909fe3cb87a90cf909ee03380d30196099c0028f7f04d21f9c4298a6315fe0c9a116c06701a6032c068801904ce00147bf8269044a515c03f94eb288a2d042e7841307a61f4411489fb09c60eec5cd8b6c8453017408d840c824353ac2eb85c70b9e01fc5a0944528ae2b7c03f81f3142610244e8956900264adc1a288a30d7e0b2a06fc21d0bfe20545bb40d9984e303c3578b5080331e44694400787360e7c1418354800b001484b806701a2001400c867d04ce581c069865d0f5254b433880c5000e0104114903d1f3242fc2fe90a308b221dc21d8c71086e42ec3ed89ff28ca232c86185e90c3e564c4608fac800f019c0688005003219f432e952d018a38f47cc80490fe64222002c067003219f4133960701a6032c068865f0f5254b41348671018a001c7c690950bce09fc0f881f72b223eb416a81210026011400e88c102a640c40f68637047e41b44fb955514c60ca419d816d208e52a484683d100ee037c2299093045a09ec41a800501b109ee21b888311a62ea206cc33b208e0ca406980cb106a1f6413d80d90536228c7df422d8cfe1a0c3ff85f72131037e846807707a210dc31b81ed0bce41f422a803513ea54942a4886510d220848e687d923fa08b4a3480df0c9e344c41992ca84ff019c00390950bce03447c68671018a406c07fc5ff0c39001e03380d1003219f4133960701a6032c32f865d0f5254b41348671018a03fc0f895911f5a0484009801d003e23040a9827f0bce) (ReplayFast.packedGroup 6 0x249c06a943b045650fc55540d581460034002892704d20354068858d0b56025c55582bb095a47cc290942d283215dc2a488688b1b034406a80a300de18640068005124e09a42c688ff0b56025c55585090576232c17a458d81a20354037861901460034002892704d2099c94781df0b56025c555812b021a041c463808f154224fcb33858d285a146c5df458d8a121632256d4c119260c0c63d40d580de028c0068005124e09a413381df01a203541d781192e064a540868107118e1afa06acd2d251e035461c8447192d03fe2238c3881ab49247cf406f80de12b40378853000a249c13480d5019a01c407f44ad90a609a400c811911d218ca06cc5c510e101be006800504d2099c0378bdb01b2077c429809707360eb492c8a6d02da205206cc005001a01bc5ed826701b2079c31840d980de0364284800d04d2099c00284ad03be18c692c8279041e557453644ad97c62f74b0b85650ace2fa41c98b4880df036413f812f00e201bc06680d5000a249c13481c70f2e27cc46f8a630fcd03660068005124e18c406c800d04ce00149d88b0f05d349645ed40d981460034002892701b216ac06680d510a650ac002892704d201c44f982e9130a350483042e984fe224206cc85301b10906251867c81b3003406c866105d2077c3c592332cde0902174c6610cbe54e412040d9801a001449382e903be1e2c94a9273029a070455082412f020362174c0a3000a249c13480d5019a0ba413f807113e6224412087f728d50ba606680d52856028c0068005124e09a413f878b00e227cc57088910b2a00944c28241237a0fdca358e010856174425684e70c710906a15800507d1028e1748679001a001449382410d720934b9580a30fc61e54a2d80028fc700144938630814709041748005124e093433c800d01465ca43ca4241ac420ba433c87cb000a249c13482410e1626641cd80970482147413482e90f9619e4002892704821c2c4cc839b03b2188c006810b0fc620864a481468fc70014a3583e8848300340028927048218c606885ab8f16077c0a6808f1541088e6458bdb18b232841118c7484830ba431187cb001a00140ef878b0482102c1f4d52d2b85028e33c826701a22a04051814c85d30014493800d045b1f2c33e865d0cbe1acc499400d8fc6003413482e90c620fa433c822d072a0c9c37184b2845b0fa430c822d0c62146c174850905f609a41338005062e16362d5858d10410fa611686310a360ba409885090fc600343e282fb000a09a442e8395064e1b8c33e924f07a60fa468e95c3106601f40b68095086a4ddc22a4833875a138a1f4c5490ee20fa441995c28c630ba411687e3001a0bec318883e91971b2c6458ca52b4a2d8241fc00504d21f14290897519162d846338c9b032a327a419c965126224049148c8d16be5594647463185d20034251831710ba52ac5738631285a5064b948a3a8c630ba4290822c8b57324462e8be318f2332c0fc89388b1b16ac6458ca52cf631d2287c1f704220ff676083fc85d308b428487e3001a0bec13480052c420c8c387871b072a12cc41f8d1c845b077ca1587e3001a1f1417d8005124e09a41338833045a0e5419383ad0e820464465858d0c3219e425e86cb0dc618c40a488d30a1e436406582e90be626cc513450f8a9215f428783e9120223c464895a516cd23c69148c8d12262d7a287c8f11202143c498cc9116ce330c0ca8cb88a1f14442878cb49203324c5b48cbb032a3312478cc6b1a06143463448d3816e07fa318c119075a077c066806f00e228040e38169156d163608c8269072a1d040ef87c504ce19f431885e10b1a466c0a448cb84d20014493800d0fc620cc1168327072a1d041d6942b0f8a0bec46584bd09be1b8c31689850be620fc3b948cb800a0034a1587c5249e570a2c6c0cd201e2bfa116c005124e077c160822d01a20c4c0a4422d845a0014a1595c2845b09a40028927001a1f8c419885d05820b0cbab81df1c02163446b873f245608b4068809512b516361348005124e00343f1883310ba54b470080b709465d5c0ef942b0f8a1da42288e330b1a3ba459b458d930a046c44887a50b1a140a42ec853001920ce3e28323072a2004369867d1a561adc3ff458d8a5616323f1c00d04d20e4c3f18327075e046441a47e38fc61c6c391800d2c625c9400295c32c161f9a3f1c005124e03440c88930801b1f8c0988269000a20cc1cf832303be0034a1687d10a36152442e8868910b173c2eb86e507a521a66538ca516c2327464d8edf193d2176134839b075a099c5c489012c7a08e43efd7570cf900363f1850904d220cc1cf831706460e6c17d8267000a21743ef854916ca00345c4485d999a324463c8b67199629a465c47e383be20cca668269000a249c1cd83ad10ba052418981df106653341348005124e0e6c1d6885d073e0c8ca15942704ce0c5c4c2839b05f6164c3f187df0916570c5c4932b085253aa42ec1df019a01c44f989ca90831a8c39984d89067025c419483f8a92208241cc7d1261520ce4198131106a4da400148358306138a419c005124e0344a748930904f183453948219916531c6504815994e322c5b0931d193d20063e586790e1a26623f9ce650cf914c6298858a8fc733346488ccb197e31e465c8b670d9a36423efd4c718e6324c64a8c8d2c6e)) (q (ReplayFast.packedGroup 6 0x5d5c3cb96e686b3001400680af285a0c6c06e819b875e06140cd431b815e0014133800d0fa250acb1085090a3609a425683590636186431c435981ba25d41ac87bb16c207341de885b113e326c63a8c9d084a327a1accc5f1976330463d8cc503f24c04212431b815e50b4002892704fe0c6a145c7b90d4a4b244bd419b8232138a057c269000a322c006800504d2099c14585ab0c3219e433d86f10fe61c7c0cd80af0e820d64318872c86b331b41ac8c84815f1c7c1ab877915ba1524a638c5d015e20662e0939e8fe71bc42d5867b0c320a2c006800504d2099cbab819b0c620d5c650872d095a0c3c5c18797850644da396c1d5298e15243cb45ab851600341ab800503361bc440c871f0b561fcc0cd4631ae4a1cb22d5c6310b552066429819a8de30a2c0028427993632842888ca483370034002842701ba0a2c006826904ce0014378819b0e3f0c241878d028de30a2c0ef800d000a249c134826701a2042c4a491d1095a1bc462e8ccd015e0d7c642816109c51bc6a6385490e3e4d7c04b88d0884f003400280dd0a12003400289271032077c068810b125d0a2e0068357000a249c41986790c4a188c145824d0de2297456e84270e323b341f14833800a00344198357051620fc42ecc6706de2d8241fc32307c120ce14587f3ae4a0014396442786120c0c630428b801a0014493826904ce03740ef80d10fe6109c0cd82fb06120c0c6378c6106be4574b81811918c60a2c0848ad6884f0c8c4a4967e83370d5c0cd8ccd197a31bca6395d518fa152421387a683370dc4636819b18d11fce28487f31033329c1b88c668fe703440858ea88fc71d0456e479786ae1de43bd87410d365a4c5c1472d812e570a38fc565194d18c631894c68e031ac435b864d8ffe19f2318c5490b1b1f142c645ab98da0dbc5b3458dad5e1de218dc08d012606141ed84e284831f4412042239f26391485940dd994e0ddc5b040cd86e20dbc5b540af875e3b040fc8c78809b1b343dd83b701ba364a006c00517b600341348267000a031402680af01a2077c11180cd0b5612b4318970302324cfc94a8045016650fc35f84371f1241ac18d9078844703442c640af809a0034002892704ce1f2c05786790446077c06685ab0c624a3c99f8aa50db24574009801d003e02cc4cc8687021627f2318cf890432405a2d5c04d001a415a111c00504ce09a403180af0c325884026934b0c4a24f411140af815e1636006804d016d02be3e5804d001a099c057900f0cf902de82b9077043e3e22057d057202e086c83b404d809a0bec1348267000a02dc026858d295619ec33c800d015e0ebc08c8317273e16ac38f84e28b571e6456e83ff95d241ea057c04d04d20c9c2c686790c3203440068267000a3b442d58509027a04c41ff84bd0c6254b4057851b0c7332946458c5918ea2dc464e4631a956077c304862d0f060b44318801f00020d2414c463183be4a447008f532f0214f496683492ca90ffea55800504d2099c30386e509e2146c1ff45ab801a3b440ef8005124e09a4133942b20e6261408d9427021a041c310802f2cce100c057458d809a0bec1348267000a02dc068800d16d902de0fb8f7f2a5a02da27ac4d5098244a21f4c7bb076d09e60868107005d02de6528c8b18b232643dd8d1324720eda026c00d04d2099c002831d2c420134391814509e90136b10831d001a0014493826904ce0fa42c686791da20ffc1fc862303be02dc2028409009a509c0bf8020816f3b44bc08e01016e188c312832303be0fe413c8097012a167c4ad458d801a09a4133800509eb2db47bf83fe87d3588418e800504d2099c03183e90c32088a1f4c2672c42001413483e907ff54b405743e98f961fca057cc8b18b231d465080af193109e63a1863f245501c600c921280df00145ed400d800a2f6c037800d000a249c06880cd00e22aac04b81df019602542cf407183be003406880cd00e20464b81893709c501c6006806f04f20344066867b0cf201c4002892704d2099c065864d073e0e54aff84b30e82181c1f486bf25b64adc08d84f5110a53aa1f4c0cb03be49cc0a6923309362062198c90b2b364b3a13cc06f001a0014493826904ce077c068827924b20fa41988aab02320ffc3f387a11f5a025c9ad88c114c60a34acd43ff873e0e5c39c80b30f450fa692c827903be0014493826904ce18c41ff81192e0617142e785d10cbe1b841068739158e263ca5d433184d2099c107959100b61f9c1cf839702c21382051c8a1073d01c6037800d00e2034406680a30c4a19e43e58005124e09a45558097073e2abc385870521b24a5408a94528147588431186250cf2001449380a32b8609341f2952d2e4a0f8c36b8bbf21b1033676083311d99028e31186790f9600144938269073e0e5c0ec8161093e26643ca86d7285629cc1f440718f9601bc006826704f2077c038925901461b648ae87270d1a566c46080d480e301c406687cb000a249c13480190cfa1c9c396865d0cbe271c00d89f28147099c05140d59f5a19f2051c7cb2d5e2c0a037c00501aa0034051806f0c32077c5f3826917b21eec49380d10b1a16ac1828bd5023223a4b818b4901ea043408381cd118e300c485885f02a65ad22d5c7bb076e216c479870106661b2caa88bd48b1b077c284942b08b10356037800d000a) (q (ReplayFast.packedGroup 6 0x4ef4040919b058e3fc454a864504c223441374851a576053237bd3f728650d6e54a85f32c3903664288b27116609ac43d825904a200ac136814d24e6272c021842701b21bdc13a91ad00325abc3f3863306b602da37bc14d1396010c459887b04d600ac136927301b22cfc0eb8915012251ca06cc2670dee023c06c4b3f80865104b878214939722cc4e58119252a09ac43d8851164e095c136814d083202044a28b3e8e3f1c7c6c3830d19dd272e939826d10a222cc135887b04ae2c9c8d98c3104b230544e54c3193b6199a60ac14d007e00ac93980050dee023c0408c4b1a5a416421c8a00939721ec42891b3164e510410a861327a6199a459c851246a199c593487ba4b221464e588510c1637d40a781d725a617d4136814d0c5e22cc1358251000a2b0c20c8081014225149ea84370bca199c84190911f2640dc84e803510f60f9a4e5c8510c1637d40a781d70c5e00145f748518c5e053433c800510a222cc1358ac304c2272c5fec1d7021201fc48a49cb8c5e053433c8005116609ac56192bb04c122ce91a82651396199c4594befa8825d325e7c08f14252f2624d8b72846708cc1304bc58c92394a5e1c66d1dee0304b884bbf8f86293c5b94bbd88de02fc99f4bbb89be0922459c8b320c12ee60c880a0976f309457b848518452ebe3368ba89757306457b848118452c9e593906096672ccc85a4ba9818209824d0caf71342308a4a0c2271281244e1288b8f04d6185c11b891304692e96130826a92730864924901f1f66036c49c4b9b810226aa5c8c58f08aa02825c7c25117892e1613e860d0dc92e0e00e816f11812df61c0826328892dce1358275016a09825b8c03500c92dae11f902a96d300d401b8f7896cf11a48ea959096cb03a414c4b6382de00025afc08108a9255632487b112a92d661328f7e96ab3d343614b4f8fa60e925a6cf4d04e908c6118826a968f01fc59bc2552c792cce81b823f20e52c2e388870516152cae27f8ed4961f001458044ffa3d246cc27f85010c26560a585c3e50b822562136c3ab04d92c1e3e78b06916722cc7c94b078f9609d2581d073055642da57fc7d3153d2b86074829695972b2c0508adf8f9e2a7a565c1e50f9e0f22476c8ed08d125ce1a78351045e25ca1d8cacb1b9509b61d8826b84da09aa28cc6d90a3124be49788f095b34a248ea4ad78e8205ba28cc8970a312b4e6c3861b1b092b3e6d894c71af12ac6558840a9597531c6be4ac799d65c1c682494799fa34146778cfb16de12444a34abb8a9615846f14a718cfa493cb274881986229c223cc88108f22d0c23e8e3688f311e42428b2a86cb0d945dd45198a320f9255bcd8b1c060dc46834ab384d64d0413a426d800a09b240dceb11035279e4f38cbd191a0ddc5b14ab1a4d21832557ccf323a91e1e00c96af0f0e09aa0c7c18f030e071a556c46b189619947194aa78ece137a54ec18b0306071a513c7a1144d237e2e2930291032d1c739847b1c7503a607488de8e5b2ffc7408c2688931cb444084d308912a5e3e687c70d852a263e68bae950317142e88e4293532f6c652861b1945146610485188c7326a431c40edacd61a34033c0ed01d2019c1494a7b9a062fd430d8d0090e72884219463f8c7618fc1fc887294c31f0c3934a5f8036163a510c63b1441294631d863f11f5293e2d08a58945f28bc6d04a4d81ba322a525cdbd04f929261a29495053129162e785c70c5528be9fb91ca945b0b4c54e82ce9437459c80484d52321283e2b1856117451c963cc878f0e492806af68db093ff3a8c5ce49fd86ee35524fbc8ed08dd27d660c8db50c3636ca4f9c5770b5e278693483fc93bf28a448049dda2863f8c269913e93974d2c55d49998f9626624bbc11912ed0e66286839882ef15540bb44e9897e13a2013c7b3004d0e8e0d883a28dd301ec374465b83ae196a066cad3019927262668a2e937f070454449b3811a297a15fc7bb057d25ae346896a88db056c4a441e783ce11b24a0c5711281263e3db8aac88e31994238445d8d1a117247ac3b111e923a608c88e892eb1f1c4ba497b8f7225ea357c6950d5d0ff60fb83fc930f0014135498182ca4b8a4bec5571dbd25c6077977092870dacba5494186d64efa49dc21d2ae1230eb0488c29213056c4844439888e10e4888492f898624ba478c8f1145a38ba004c037001123c68b2916909a63fba222c44511e124e681396ed1f6524c618b9212925f1324553491f956618b2224c4bb14a2458a222c4450892442a489c5cf003a084a483c6972b424932480d609123d23fe220910e91e34474223910691bf03b40e348d392f2284a468c6230f9624b448348cb82b6231a450cb5118520ddc607489f8f961c9a438cb8f060e2dca434cacf1b05217667a8db51abe36dc1588d3485130a241a64853a72a41ca41fca451bd120ce0018ad48637191418d435d86ba35b23f9c93b02dd1e5e1268adc8e5b436c52792e711011bc65b78cef06ee341231cc0eb0f5518c66528c8b060a31d22d5c6d71cb512b61b88be886b31ffc13e431b949209f2134c24d07f1033606695f51929099e6fa81df118223d410942418cc656420cdca4b053102be460821280df1a2c168400d8a5a162a002c06f000a09a464580af285a0034002831b033621740578359001a0d5ca16831b0336588413482670482) (ReplayFast.packedGroup 6 0x30e45a4964b11a60c3417f8d4c97bf026404883da959303640f088d10756001429096d502362b225eec12b17b318849de4bd581ca1a1a5e7ca871b423a5a5e4ccdf044e35c2526cadb191631fc1af8ca68e9f1d3c5ed49d393a629325d6c4a9174d2ea60e8967a8e7310dc3e8800501424c94119873919e619845d4826a956f1c7c3d582d3174e2cec55b910096d713b429b4b6995ce0cf425e4b5789be1e0a5a4cba71ef608647e74b3f8f962cd60028ab2964f48ac21f492d925a12ca520c7670b3112b692c826b095a091c49c492d92c6197432f8a40895b24b45e984ad17b11c063e589630e012c0e38380d895a33714590847b1bd12b0e68a858a845b258c1164aa396c20dac63f486790ce3e62546c7cb12c6266434346f18e2e0362091c1230de10f560e983d4946f2b4430e46f1817e59e2066c0cd0de128d651b8fd5146a3f7a540d457166a38924e5c29111d526760428432931726746c14939a1fa43e42f58938925b24b460b836d17f524ee5ee8c1106ea30d247fcb5706fe3142225d12321a208747d14443a2123e7c49d90cc887f10fc221844b11fd2526890910b219e2da4704443fa216447421f9110928f43f47ce90f9219600d47044939a1fa3e7449d90ca925b0dec1ba8bf2924f304ca638c3e91a724e47bb8f8b28023e42459cbad222d1e0682d902b202a1e0482e4851a0ce2dac82b461fa532187a421cfa1219e08748904443a20e110c881409d8c420272409c94719f11ce691f82328bdb17b4252471f8b822ce2356d0450542422a318cf9b05423e1216bc2d70d591876165948505a50c2e38f8c0f17ea0c2c6134439962a372c23d8db882eb5b5c0ba423388725acc88541c1803e2e0a06cc23301b2204c13a810310260b6493980d903c6242c0e086310466204c39c8275029a49cc0e0892701b2503cbce8cb10f1e234c30e89a91916037487e47398382249c06c924b0e7107060e095e301b1204e92580d88eb3309c60f850d1839195e6128649185102be1fe80ae89f713ec51e41c183820364925826b048e1d8c939814d11a649d43c787c70c3908ce2de80d88383056c06c926124e607040f182d9038e242c3ac8005129208ccbce8d410cad1d662de82748e7309ac93981c101b2078c16c81c7022e242cba6873911a6098239cc79324e9195e06c926113a6204c87f456981d20a5222cc26b04cf1f449a0423383be2f3a0a7c0430b3d0366119814d0322036411981d7029e045c0a6885102b61ce206cc233029a258c0c882331e9a053408582d9038249cc4ed80d918761b0c623826717a62c0c830426791a62cca119c23304ce38fc16c84590ad209ac421885101b2077c5099781011e30aa2b4c14d0466099c3959295022a30ec163919a88b3214413a823304ce38fc16c81c124e649fc3e7923510a203640f088271259099e133826b048e1d8c428827503be03645098081011e4754615426784ce4a340a681c103c20b640ff426783c2195c91a845910a203641338c4f1316314c509847f011e30ca133c14d0466099c2b48e3520c1195e428826f12c60784459866d0eb115a616386c288b3214416c89cb0ad2116413a8d2f252a2dcc08c91b308dd11664e580d903c211622b4c9cb10a203642b4827503be116622c859796662f6a2b4c85101b2053407a927303c2487c91a83c9253a1eb43c783530ad203646238b328ad32f8c5f38be517be2d245ea8be917ae165c32b81cf0d9e15a4ae48aa29397056c469c2d9029a106403f81df142523460f087d3079122ce06c89a090a3258c0a688510cc222cc0eb875891671984002978127791e2e43d846e86b70644236423386b6077c11980d911a6023cb2d435b8f1608cc45982d904ea09bc0f0921f029e045cba6835b04c11e2e0e082d9029a23443c581df09352346468823303820b6406c927304ea09bc0f0825510f624b623788e091a308cc08d9235252a09d20e0c1b30382053a20cc1f3007e01fca2b83db083122ce317823385b203640028679046622cc13582610c1637d40a781d717de234476a846f1341234633c867b04da2a3437191e927aa14dc4a248b385b219e4939826d246a078443d846f10a303642bac0051341127e6138bff06022fd216cc1b12525099e06c8c468467258c0a68bfd000a214206cc0d904da08cc395927f24b2099c0a69273235a075c085814f0aea2a04ac1426785b209ac119814d01b21cac92c825124fe38fc136927304ce09d4af2878b235e293c1aa87c307365b9c05b42678466036492c927f1c7e09b400287cb2882293a119c14d05b200ac06c826d24e608cc30592c304ce37d413a814f03ae51043e5974d149e45747f8849f296d08ce0a682d904d600ac06c826d1166094c12a88d103ae0424085814f07b6045c119892d0e731ce413a492d8f961894311892d16161ca2459c8b3000a0d6c5b948b384d609d456188b291a309b40a680d905b209ac01f88d1000a1e2c0ef80b506b62f22468c26b04ea2b0c8f088b38cf2098216cc0d904da49cc0f0921f0f9e0b6493f857524b10b660a6943f01b230ec0a6819105b121ee3048a728c8b11bc4da42d983c2053c08b921f2e9a06fc91a802b04da49cc61c8645000a284c047808110f60b64235860514e521ee72c8a008c8b07840a78117243e5d340a68115037e036461d802b10a2)))) (q (q (ReplayFast.packedGroup 6 0x11f46e2485d93c2084a25bc85d096e2212459cdd1172e15746e4456b8ad615bc2b68c348ad72d6c2b58b52910b5d44845435d86ba362242ed0bd2e9e42123becd170a9a341a2afc55f1a12152c685448d8efa30fa1b2c48b06ca1232421c54f1b91130e42184c3098a44ca421d143099e44aa411d13f228e132489646c9862e1b241684553891a154c2b68bc68cdf520433746c9856e191422446399efe084453695910c2606dc0dc86390a0d157e2af85531a3d1a763648295022a0522337c21114da1abc1fe45399dc64f72077c0ef0a7112de26784b7215d15a62b482930cde1fd22b4c3530d3a06e433785688f03485c40d42a5a16e0a94826406780ce0a523a1d3f723662eba349cae90d86033421d858f228d1916482882280df5a1c03784aa8aeb081c08c865b254912b60fb8ec1031a061446084448897062445c4445831a06143f2444384220ff43a081f71d8208441078a6d07fa007400f899a887f087c85c418186ce0dfc6b640b983024ada001c0b900061f2c06c851f000a493c4424347870230ea0f7c087134902f6320834703de1cba05cc00308860364002896304da09ac21f81b1037e248405c80bd11522f62221c00301b21c5c385851f0a3a1894311800512c60eac0f08c3b097a195433c87430d26110c0cb81910892191421c44438cf207841d580050f022e443228b9a887f19e41358b2f04c106ce33c899880f331045c08d028007000c03c81b31e9a15d21ddc69f04d506ce03c8003077606cc08580192426234a0d9c0790776042c36181090366000c002843f086e2ba4221443f888a3a2421f44458d862cec221c44b224a443489190d11f46179c01a804729110eee03c81d700065c0c1dd88d303660eec03c81d725665c0c1c68d40877706cc221896300f24a940eb8bdf2e0611141dd8b4f10b9110e03c81b325660e341ddc00512c601e495281d7256e2f7ca3189211122053428480030ce24edc2228dad162236dc6bc8db5159e5a2c3a98843129106ce1dd807903ae064cb818d41077606cc03c819328c6075c49081851122065c06c85090a92000c0028671156609ac3e882471272496471e84ad05a624ec2218517088e22cc49341b380f2065c00189630ce206cc25648d3a4b2127a1ddc079032e2342181c30307751e2e3c58d4090e32e7423d8b948c3f011c2ff861e8f0f1f149a0430390e20c3c1818b7a8e9f2ac400e801f16c501e60028079007e4ef4502807b01b209fe1368a0880f3000c13f80790aeb1f1459a407984fe053428480050142000c559826b0fa249645ed89e30aea4cbc03c8c2684ff09fc0f087d326625b5213fc74f000609fc3c0c03f000a28149de80d900f628223a7c0050e9e55243c087870006006446a478780064adca31874f12420d5c0f088912daa50642bb925916a2309c60f8c1d185225f4610407996a2308c03c8c208f03001400187810f0e000c228892108420014442d25913411e0600192b728c6114449096af086e07843e982651122209c33e96070f011d3e3a780030032484c4688d408e9f000c3a7487d846630623a7c8d1256e001433880a1086e5abc43e96e706a601fc59b92590fce1d3a43ed623128d20ce55387829027078cb8148118e6e1dd2030c3db00c11e2e51492128e7318243c146f3981e309c5ff8c2916a229a460e41b397be59fa001c0030cf606cc99886f31022000c0d98005102606cc0f197030cf619e43798147137e0454a31881900064cc400280a1032e4c9493091a51a061e2c5a487388f17340c3c58ab690274c34050478b99e20c14673471f87360aec54346f38cf206cc33d8003000a4cc40508197261a042c4198b3905a5191695b89210f15000e0d993990cf649d40f18005000606cc9b7867b266215dc00293990392129c379941903c619e4a3197030e3e1914469849e8de706cc9cc867b24ea078c00280032e061bca001c12b00062f62379c1b326de19ec9988577000a4e640e4944128961144a0c84370cf2518c38f864513621bcc1cf839d04ca2214a7587808de749848d288128c8b19ec33c82d3059e12c45b482988833158ca634341810621f20d9c341000a028433c81b30212027cbc09680836706ccb6a434183660d0420c800512c65b540488a131152148441889b488330d0437981b30cf200145738147256e2484a31811b10f619121a0c341036600144b196d5179a2b240c880910326284c22a852126b2106402e8850883310641298da086832f3433c8ac9000a2d5c1a0892117492d5e0d98b56979b06cc379810b2da91bce0d98ac90cf22d5c13586f304c12d5e00292bb2da92d26a1b8ce495cf00141a0d19b0393005caa341b383ae06cc0d88ac90cf619e406c826b2956142409b8261169207241ca839f28062f341a084b311ae4b3c573854900ba13b45d383b083932d24564830b036603645a497570cf206c4564826b04c238945ab81d7000a478400b94410a1252ac0e4867b0c322f9414a834726b2484c26f8add0d96102c23789b520d229dcb77956f27d12f9609b81d7036606b48d28d152542163c3d58be3889233e25abc67b0cf21e0c360860709652d2633c81b1159209ac13080d9026e5d5c0d9867b16ae2d225e6c78309be0d045e64b579c4a1d245ab8ed6969306c41358261026e5d5c0d98e2505a60b241a38b5691a7) (q (ReplayFast.packedGroup 6 0x1da43b7831a81df0d5c0a985090aa627fca0296b708aa36941f486ab10be22ec233839b01de43643a8435d848e1d8c275975f09e226dc1304169969e0efc1ab826d09c6054c29080cb0a1200141938169072a1b8c0098017012a05b41a1835d06ca23d43d696e5257a1aac5ce416b826209b427181df0c42148409e80cb000a548c020945f2afe17142e485cd0bee1a4c18f8319077e098c10880670ef6206c53d898d0246205c0b5802f2cca5a948a295d706cd1a4ea2f85f70b9255fc0209523026209b4271813d019614240ef800504d64754416877b13a61a4c18b82d101d21b6c3d4469391aa1a4c074816d052d20b613591d502a60bec00280c506ae05a418b96b713fe501405589f5039a0fa4355885f1176119c1cd8a6317ce5d7c3a3878910d259ec9768d388f131bac30d96b088cf05b41c489af08cd144e433901700d6490c2ff87f90a2644c21b2c789105a0d92600cb6f18ce33bc67f92ed19f1238692c88e08f4b00143174087810e0cfc508816f0f4a0e6a5fed1070a8e3f624c9c12b03e6038450489930ea916960fb8ec12e064adc2d24bfb8e2e18ba21fc43f20c514f629e843297e705b40c04bf1a6b236542904bef97ea30746138c2325c22d425f3c005251a128c5b94bbf84da4a345df4be58bae10c2008c5c500212f2eb8192b701da028a5a4d703256e019c051471f94761c7c2c74169848e1d8c0b44a75873e0e541a18772941b28341d84a5594ea3dec0168b491f9d288e04380e9068a288a145cc9b051632823f9c5dd0fe523d612c8a548d33021c1a28d3115c10f7e5ab82470ec623d40ef82612cce0f7c0b580cd0d522db42248c1c85670494130890707be11240668b6d05650da63548698809322741b44035809200d25d8cbb1179527d66d296568acf596c37589f515a64af42b38b9f173a11fc5c9433186324b3c90987910d220cc41e44bcd839a4e4a4a8cd0314f6339467d8bf519a6092c4a84bc796da048c4704b9186da2d841b7c36f19152e06b7392a113a52dfe32b8bda92a328744a847bd8c5e2db46118b512c4a1ef40d04b7b97b60de45a8436d86da0de45c34b798cea268a4bcc00512f12dc695b83ab03be00141318a6d24b225e6b2d8979155500d65b8803529192a8e67f8cef19fa319c4578b6e86d339849218d3283032a8c0c08ba306d22dfa551caa3194d036e31789f51802036a5b4ca2d073d1bae3758c2281b7442489191151fb6036c0564b67984a11fc6114b639c3e41da0b4c169064d2d6e2eb8b8496af3b541308baf2cbd0fc68a49135225e0fc47d24ae38422110c46f4169872a0cfc0b2816906762b8c9bf4b5393fe0de40554b4f877e09aa0ddc7a3169e06640dd815d15c20c5c14c4b4f856a060c485829281e7017c202965f0b9e08ec07945e98bd2179c861456983be001418c8263078e15a25a5c26d150526be7a1960e8ad326bc35785688ab7156c34e4b49ab3201aa4d7c1c701d226ba5a1c11902911bae3758de48aa330842a88b50967b48641718d14967719ec5104863ab26218c11f8b6c959b1104566411fa7aa047a3c0c781089128ce2758448936328cc4d8444b814200fc2254b31863e09d2158cc77197632f463482b119052a9603d80c2949312ec882420d841a230a51fc7351ae927de0e89323018d27ae8a1913b09823f8a4e1ce1905a510fe21f8f9481e7098407988cc937b02144fb40d38c4a034a451d34b114524be284892e935f021c52447bd8b4e1ef22eec38516f1097631e825c89cb02244d743cd83ea1392088c3cd0221034e3e580d28a771e6429d41d983b21772451d463154921e62ae89c28fdf07d44de47e1807e228a3d2c57d0fc10a2e288828a82431f0c090465981061fba06ec9eb01b9118e3d28462817b2cdc05e4493892621e451f41a98cb206a243cc48510f10df61bc837d19792cbe59b827c96530394aa588d305212bae946827495cf52bc050938b053102f605e827c955f2abc5d749c5818209c21b3cb4b17a60d9c5f8425d84ba574a3bec25b04e1157e2af877d1a311b76a5d954b02321e8a157c5d10dba5842155c2af055627147dd42ab85560aa47e642afa0ae41a41578fb8959f074c5754ac981d20a4255bd0732bc23f12558c81708d619a4205493992723402553d1b316cd0d8e8ea8f7f06c527f625a84cd227926264c489fc94f30a5440d489d913a422c2f4908694df0b8c19e827c9497253c2374a33875a0a42518c02f129e29e2514c7c7261d28060e082128ae715cc9e9455b85221a541a9406180c200ba246c55b091927f65988b430aaa2cf24f1ca331462158c2b78e74928f251c8d0848308fe2c6a37ec7b90df927861038326821f49142cf8a6f021d26962d78a4a933700d401b8f769087210c6e8468983ee3b042e8949f0d11154eb5c8a0108fe5c22245c1d71152256a1b2c48b0aa60d921b1c46b08d202fc7d6435d836e0cec17c42e185c20b8c1a4824f038d0ca6a1883292cea2e8a194c37d06c635b2080c10106ba27f4194836b0201263e23c86a316511ef64c787b30f7a39da4a7c0bb129d252602b846e928f468c6d943df8f260f7a49dc0e90e5d247648e832692732c042428cfe924f4144809821d1f0924166808b01090633d246ac81b1319208e2418b148987130c41148d38d2a39c21a4c1c706922b82442cb211bda) (ReplayFast.packedGroup 6 0x3fa035c0ef00564da4b6488032bfe09b428f851b0196077c00282fb02621d7c310806b152e0044361930f081625d49368aad02de4b6407682df0ad20d9c03b8b6d10c60dbcb244077981e2d4460e8195184101ae13681df000a17e40358319077e098c1e39415041e1fcc2c8816d15920ca403b406b84da09ac193806b012a1f1c3ba88110e760d249324095819a2ba4323914c80d70e7c1ca87c7068607c2015c0ef0a3e077c062808f012a4e6c361806b028e0f34555969d005601244b6406b81de147c0ef939b0d8610dc13685a701960014098875f03020c641df8263078e5054228806b0cde206c574831a80d700141df86c304da0314574831b103615a422b84891106222c8e687f9152626a4433886300d50606361839f019a0ffa07fcdab1afa34e46e78305046501260248e61088e59b486140ef81de4c2406581df000a031407f803f025604f40c086e70a3a1c5c0a883690536041c21e83ab04c630ec1a386bf141218841dc82bb02de10dc49f92a322ba148c315928f0b9a2a8402283df24123e1c4158f9b1f220b5c7c243dfa0324164ac383de887b077c06580ef261203fc09e81810a3a1c5c1b4870b025600fc136826b16962824310824716ae4fdc3b18aa12cce4b0c10387950d5e1394165871f08a90f7e21b9081205e4114596883b11261fa42e19469096e114483f43d19f0e482482c436984da07fa0c0c7a501dd03fe07793090196077c00283692e06051c08a81170302098cba683d10e2e0ee41ef80ff059e0d1c14c40ff83be518c0a3811b147a5c0c03380ff07c3220467c40ff83be5c0c730897901fe2e621efc1df000a023c04a8aab119e177a1e8c1df2da6051a0a8caa902a100d67308d33006a55f20c0c1df06d2051c08b970301de0014ba6826b175e091c0c0436981de0b1e002958c856702acb5b837313fd07c619d81f085032db45f741f191ea4dfa02fc1f100be00ba014d06520ce00a48e4905d0cea0a0203bc81b16da29fc5e98b7917f100ce8508fc920763e5c82883d100ee00cc0f687dd00c905ce0b984d31f6a3efc43b8fc082e740fc852843d213105ae33a9039212621dc84f40ef83be03bc1368173058e30ec13582b302325c0c8ae8d95040e05aa159c173058e30ec135851d01962d5c0ad826d01de077c1b4812b0fc218841f08ae52cce09644e982b2858f05cc13680ef0196077c16381192e06457415d87e0858f05cc28e826d01de032c0ef8005018a0f7c09587e1020e1afc50482c70c42054c49989ed08ce123413187cf068e143c393816f24b21b548d884050e8d123607a835704d61d0c0b4446784da077c00287c307122f9c4b28b83177d0f7e077836916e209aa1b4c00506d10f369b4945f0b9a2aaa1b4c2470e8606063b18aab0aa505ce13680ef0196077cb6a8521007e04ac3f0862102e647cc9ac86e32b7e230c15d820704d64a341e4879303020f320b9c26d019603bc0ef96d5141204ac31087e1000a05cc131928d06d2056c1e48aa10f221e4c2908005079a0f7c7bf82110ea217443fb95a10c390f7e2909259024630bc47f848d1e362fcc2c743cd800a031405b8bc71efe1d1a1b4c1532daa041c290850906ae0f0c195925916a2309c60e8c23143a39fa195cf7f2b22143c344853a844f089c4a1417382e609ac3a180ef000a350442880aa856702dc1ae417384d61d0c13680cb01de077cb6a8a0902a603d4002835702d203bc0ef96d504da04ac06587e1058e0d5c310826b048e1d8c55087431412054c35f810701ea00141c48be7170625943d68d412d6e27fc5e683b682d7188401f83cc82d35adc4ff81cd02e6202442c93ed26764ca473940ef8196077c002813d026203bc28e8721063a1c6c192832304da09ac271874302d2235407480670d5e0a442a989b10b9227e40b6809504b2470c2c783de82d3091c3b1871b0e421c3c53a9641073e0e54abf8a3b0ed205b4ab0836881df14240b580ef02d20c5c18f832b05720acc1bec9d325b25b9a159c26b0e86001406282b304b246cc1ae96b70aa627fca0280ab086e1e241f8435d800a03143a3432b81de05a418f8317026209b4271813d05a21914357835d13a62f9c3ba91b306550d760b48317026209b427180ef027a0b4435786450196077c0748509063e0acc8d987510f221a443ba86db0876163c83a42b397ce0a2e5b686f282d303bc0b581310a420bec28481df000a05a436182b30632098c1e38ae306ba0a2c1b3cbf510c6319a145cb7b10c626a4652828b16c10d965a9898c86bb38f400280c516da2d9c5ed851320ed0ace13684e30196001413582b323aa2ebca7f92d92dce41dc3758567265e114483a85512d9a1a02159c3270dc63004135800505660b7c483826116a621245e394a6856709ac00280c505f24b6412c975f2dce41dcb5b89ff280a02ac3c4874682d303bc0ad816b026209b4271815303be1884290813d0196142400285f902d20c6413183c70c720acc452812310222ba418d881b01d226c4017835d012a164a1aec81b000a1e0429c8b9706fa0d943de431b94f64302159c26d000a15a446a416982a6148417d850904d60c9c600881b05be2ebc13082b316a615243de40ef82d604c413684e303be188429082fb019600141df8b4f048e1d8c0b4831705860ad43a185f906ba03bc299881d0946))) (q (ReplayFast.packedGroup 6 0x52408c8327284e045493b80052df600cc0778731057252645c0907120e612d47dd40ef8586139c51e86a90ba216e4aab86472b2503ae306840a81c31b4c34e402b943600aa01ac03519f10256313939e810f4bac6074075811214f4127406b89520b3a024c2ab180100a60688028808b2b643a14033812a36aa014c1df000a032c01494570066126c09e81ff008a147428d87a51226048c470404583be032c0149457006607fc50480e10d7e04f403f8b37122601140358d9514460b2c5be8086808b00cc01494570196077c0ff89130d7e04f411280050a424e6c3d29259184e2d445ed8c1d1852195c1bf856f0d421b444148242806700a403f8b3728ae032c0ef80050092312c019851d0236146c44892db008a56340a98075063e0c641df8b8f06ca0a0203ac07f166e312c96d9457019600141ae826b0b3621b4123807501b70acc5b6407583be0014062833f14222b0416192890bae29542a980eb095614bc22a4033805201fc59b945703be00ccb81807504c653ac2ce80db0a3e1e545b840db8bae173c372827d0faa148203ac02900fe07cc0198aab166e0124625800503e201d203bd4eb140e175c0334075805201fc0f98033122201040248aab145e077cb8180050f4a166c6a0925910f900ce014807f166e515c065875f00ee00cc18c8263033e287ca754033805201fc59b80cb28ae1d7c03b81530092312c28481df000a011403a803323a2166c5118207126a03bcac681df23a2001406d94191452152409295ef2b2659240b589a91c46325a0b5c9e506e6192c6bc412596da303c5a886531849036e4e9828a8067077c065802900fe2cdca2b875f00ee011403a82fb0092312c00280c501de56342cd80db0f2216ec2998125283225d40198b6d2c92564c0b58a7b1c4633d20b5c36d06dd04964e9804681df00a4a2b80cb0ebe01fc59b80770a4101d6a2b8a11158247442e785d7147a1b9403a4049805201fc59b94570196077c00280450092147408d851b112213c427592db2b1a067c3f5807501de57fc0b9965b16da5b9c2a9816d155d03be08d92db0196515c0ef8891033e001403f8b3703521f5c03a87eb01de4744511816a81df032ca2b81df11221a6409280ee82d705ac16840ef833e0c9a03ad45700fe28e4077880303010126014807f166e07cc06581df0092051c5558074809300a403f8b3728ae032c3af807700920c6413183c729d616745ad42078a2e0b42024c02900fe2cdc06594570ebe01dc3f580450a12077c00280c52b1a148402489d31472011c8e8828a808f515c57486c30d32452c7d490d5226617ac0239209088e29fa035d4570e0e1c4c035859883e3147c2a940758236045c08a945700fe3b54a67956909fa05cc03a8aaf0ba24a2494d94232432269429087c30b2506a6035824e833f01fc59b8263078e16741274181867e28ec9448d2702dd05ce03f94eb1682173c204416bad221af407f8455126a22946ad40ff8ed61d9412740ef867e28ec9ce40db8d32247203bd4570e1e1c8447d806b86962a02024d39b12ea57fc679806a808b00a403f8b3728ae07cc06595230082517c1e6881707b617142e385f70ebe3894a7580e315820d2c1a2897304c623ec1689667064e2474371840480530014077851f0c5e00a2015cd7d1a722e5cb6d8dce8053032c077851b03be00ac095803f169609b40ff939b009210dc31080e1027a147c062802912c600bcb33804504c6505446c819f13e62802022c04504d6081c6a08e3d07a1012613681df16ae09ac3ea88d9033e1d3a014c02b019609b4504815303be03bc095803f16964e6c21b862101c204f428f851b000a0314a91945f2afe17242e685bb282a00bc3d6878f0f2609acad58b7316ae081c6a089d30092418c01485570aaa2e8a035cab1080d00ce03b8bf4805703bc28f851b005600cc1e6806b12c62aac95b81df23a209b400280db04c6505494688d914da15243239259184e30945ed8beb1852301c3db81a881b7077c0a3811723a20014062826b1a82091c9fb80db01fe191c3fb9583189903fe1368a290f8e2f9c3b28a5881b7350414d82cf09522e9c06d80959b9a11d46dc406b83be051c08b826d0a36032c5ab94cf2ad213f41358caf0cd22ac42ea941515562692019c1df0056474413680ef0a3e146c0658509000a04c43af831f0c42054c01995ff10064da404a86f30c8e564c10a85d10fee274c0358b890d09025613687c712ea2f9c56b8a58806700ac18f80ef03be4e6c28d80cb04d62d5c01989d30a3e09b43af8153053638f404a8517058641c47dd940120d5025618f81df2736274c21b8005018a01ac2bb8b890d920fc4335907880d71aa44408d7d1b9e1eec024403383be03bc9cd84370a36032c015831f04d62d5c136875f02a6474428f8509000a548ca2f957f0b8a17242fb85bb147a1eb43c787930a7e2dcc10a80450066274c0248fbb20ea12ec8384033863e0bec0ef91d1018a0d5c15a86f3102a01240198005018a2b4c1db8859104a09140b5867502e501266be8b9711661aaa015c26d01de147c28d80cb03be0014062802b26d201acb8192b7012a098c930941514da49b492c849f17ea01245d68c1c812b5c0c9b4826b00ba2d5c9fb809510a226a464b9109088e448204ad2b72e064da45e58b490146175c254922f174e) (q (ReplayFast.packedGroup 6 0x119e0ad86b90f2d115e93f8e3f149d016e1288c8104d6015c02d83c113f5038e12880e312262e3c2ce96071aa229749d1444b8f964d0221ec1bf089622e401c934c87ff2c546d584771b710fc64c18445014105ae76a93f702d50f7e0d8934687a316f4333409d805204dc095809c879b18bc9698002876f00a401c96d086df04dc1b743ab8db229821bec029020a07221b7c02917b90db6014826e86d319e452543678072556c8f888ad0b450d963c887d312390d76460974c86b717cc38b831316710d3e13e859927461d721a2c00304e50cae08294dc86531e447b1431b8ed61d9435c867286271dac3b285c11775031e0e880c6860b52bc14b42e18e82567216bc4f1104d0b2e2e785c727462702163c8cd04dd0ade01a81c6856750e4957873b0ee50a2e38d951882f306940bc428192321c92131c03b0295021e0dc8161010d093e093865a848b0b840334243a42e508c9ee423392c61c341348999072d085e0148274840f006cb9542039bca531c6c241ffa7c22cba0f9c26b169e3d320f8c3b304d5079e35092c92b65077e13e82e30fe906060f983db0301067e0958109020a075c0f98181003a020c32d8992830308ec11c869f0f4500b61d8802d134105aea3b8949042d05a66d98b1108fa36a2092cca315fa121465041239b7211f458a4073802e007c03940f3809e030a06dc4010a09033e17382108197244c11140c98b121dea05ec0bd1c5902d6320823881672b2403381610e8a01dc1a940b188a61dea04bc7531ba1024e65092291915023e3c295fa811b2e846c38de1263a37ba037c88f1bfd017e4448e170c92385201ac4ef147900ce2ff820280571c5c04a402984da00a40ef80930056042c047402b806600a40468093005600d40ad80cf122100ae0198029011a024c0158005117e26ea01ac029030600d406489c6806b00a4019802b011a024c00288bf122100ce015802903be0014b99805f006a04e4082835b241e1f840ad8032806b017c014808d0126077c01a815b019e256a02fc2c70055011e454814a806700a405880b311524d32015c0d1005200ac0858123000a00ac014810b11d20c7c0498097011a4da40ef8047024a00d4135813101961e8c4f484e302ba058c0ad892923662abc191803300be117403780f30a36154a02fc19f0892146c253404780560c7c014810b012e4da4002803508da032c271826b13d205740b193f7006601bc96b4035816a00a2015c02903be036c01a802b0212023a015c029254a053401585d52ad100d601481df008e042408281290069011e06d802903be00140498097011a04940b4815b008e1c6c361930d0a42032c0b5892a808f05a40ad81df0052024c06d808d024a04c406584e30f4627a40ae81631252011c28e8325063a129c1358ac9008a03ca023c029012602340ae805f02b624a40b180cb03be049404b9369000a03140c08263155e067c986851b2de2011c5ab419f8a4228cc436418184d65054290816b8806154a0b4c1df0052024c06d808d02d6049206dc02903be024c06d8123011f0414047412392c600aa06dc029011a025c04980db020a0d6c49b920f027a13840ad848a81b7036c01481df0262060438d86c3261a14840b4815b019624ac0919666830304c401481df000a06040cf851f064a0c7413580cb27ee1e8c56488d4833f06040ad80290262024c06584e313d205744949667033e0c641319415078e0cac290419f93c209aa0c0c02902d704c441a4169906a00a2092c95b284e2492091c0110206098c4f0410384d60c6410840ef9b1e2b0a06dc02903be05340a4846d016b26cc5a7408f86b600d63f0920f119500ae01481df104100a613680d1011e091c3b180b5005600a40ef8005018a03641dc862f2e66579438c869d03fe0524189822b0069023e068802901b200ac04780052e66077c0c0408f805200140a6958104d5021e55c82608057034401480d90052077c0028103063e00ac0ad808700824da4a2f952308a6023c18985f70dda1dec4ad80f5020e231c0e3826b02a647544e98168810f00ac0ad81df02060c7c18b8323005200140778129007e0b1408382b70c422a0c463802f038e054c043979d281e5d942bb89d30f1e15240b781250b360d3a043c26b0052001404380db0b3646cc3a1886d06fa41cc261866712e213fa06dc0052cce036c11184030ccd021e5a88c1d18465c04af7808681df00a4015815b03be040c18f831706460bec002942702924d3493b831304d6048cbce80ef0c8e079cac9816b181d048e333965b040e088cb7389d30b3655ca015c1df02060c7c18b832300520014062835705820b0ca138149269a045c13582470ec60c4c9b4802b2f3a5d9407786470b22079c55895930a56295460e402b8cce159c015410383e200a40ef800502060c64192924b04c60604091410383be06040f8815b0052077c002814924ee045408c8313064e040cb2d820717020334979819e840f09ac5b6859b0e86154a0f8c3bf03be0e541cf87410302067e014979d03be0014a13814924ee0464193826b12c61f0c189882727ee154a0c0c0cb03fd05ce3958e5b0d8d05ae60e8b51184a30a461395f1183100d6a13934d24ee21ec51e84e719f2371c01a87031cc255f426e85f1215d048ea13814912a2199c08a8ab708ba214a077c02903be) (ReplayFast.packedGroup 6 0x358a32dc159033a32f2091c65728325b740148dd1172e37340918ea11b92255464d465780522c52329d43d0b92513a325c7650ed60ff231fc4eb293118ee7e5823f1f6916e62dc908888d7253c23544338bae10ca31ccaf5000a302a315d6250fcd18768d9826b033e1d0cb1f460d808a09aa27ac4f5258117c601496d112e2168a0fdc1cd03f5177e47889c9125e13448c744c793ba133426391468bb3273c90345cd99e6345494443cf805247820e1c3cf0385170e1728a6c8b7340bc11f906a8b3b30a46038c1b12be2d422cdc7370ef10cb634687710659165615e94608b231604b43458b805202822b4c0292a91159e13687e086df09b41b7433183c20cc22a9c10b0db90d263cf834889f706bc27d451384da2392244c26d0dd10d663e3851286571e842444115822a0caa144c057199d036e36f80da82cb059414441f792c607dc76087c506b115460ea8029159d14662f98b0a875f0ebc28c453f96d629f229ec76d10650d2634a83488a7709b45ec41758c1205d229cc15b102113ee0df84fa8a67160c4f9452b890611dc6e04517a49e198440c45138e7e5a121a0ccff19ee263423d8b0e84730d0411c44ff8e5a2fd2277c433137a10b2239cbb108fe11cc5d944e78f6e1ec46f741e583ca09aa249c4930f721eec6c144939bce1f046c34479892611e42b08555131238ac23e8e6a89cb355c46d88bc89c317d496944dd967618fa261c029298912ee3ca83f901b112de0dc91a915610fb61f68002896b102c23744ad8e2e1b0224dc68b0069122e0df82f514c911c676a8baf2e1a2d5a232c21f134642fa1ecc7d304ca2172179d2b905e50eb60c9877a869b1f2c39442c7a7124ab41f24231833e2a7c57f8793058d067e13a826b0cc60982079c7a70fb23332077c1d708e2052a070ca3f09b1034e61d8274801b075c01483ad02c2003407780e101a605243d1814b00a20c94386821712c62664330866323e2030a069c0e1001a03bc4b180d3029a2004077800d01a603cc0a640d3801a0d3407080ef037e067c0eb8edd02c200a409692ab1fe22a54069835504c20f644df40d3801a067c0968ff108ca0e0c54a80e10052258c13a823101a51196014896308ca39c21a6c19f01de0e1c19182d2833f0384077800d02c20eb40eb80290e320d340a640e183ae00340778edd01c21cac93f814b037e067c238c14d0052258c232c03917be54f20cfc1612e42067a215c253169d0386070802903ae05841d6834d8072168a12ec25304d505ae2c494ae81c30c8c00681d701de3b740b580e11b1d05ae00680ef034e045408b934d064a0c8c0eb8edd02c205ac22e825d06aa1e6c5fb821517490976079816b0e2a0c9413582550cf905ae192802904ea003469540f3864a085a077c105021203bc192812907761e8a077c3ad02c203bc2ca81d7001a0414084807b00cd03be00680d880cf258c24b8914805b0584594834c801b00b428f802912c600340828161075a2824084894f2d010036016851d0a3e05841d681d7005203cc245800d02d6019c6c780ef0b160e0c3a58e97179e10ac2ec93f70b3223ec23181b3913e09d2033c029091606cc9fb83d9005a147c0b581d7091606cc12e858b0e9600a428e800d1d2e11c49fb80f302c20eb42328067063a0464b8188e70b4111964b185c90d1a12c450584650ebd019e1d6802d0a3e05ac0eb848b036609742c5874b005214740068e97145e5c8423880f312c6019c14a8465002e166447d83ef0bf2282a12ec161071616049c5974104b906ce0b5802d0a3a147c0b083ad03ae06cc2c587c30e82209a0d9c48b0a3a05840eb83ad14e619a42e88ed51b2a00a428f802d001a1d2c752859911f6019c1c382d282d700a40eb851f0a3a00b4245800d02c20eb49af819926d252bca1183830716126c0b58ed514e63654a3c416b8052260c0eb94af0a3a258c9fb84ad24560fb42e78a510c765c0c0b581b2895b260c55884691aee1df224dd423093612b4679825c895b54a46e9879b245611a224dd423075a258c76a8a73155e173ca75952912a609ba006c161075a12a46c7800d295e129c94d874b150e4ce42e88a73145d003625483ad001a162c295835523aa097453980010b9e574c558425d88d20974235448b805a147c1a2c0292d0103ce014871d091603ca0d9c029068900b60eb8963005a2f7c24e40f392c603cc13a419f81da0d52016c029005a03041ec8029033e00b4060848b04e1067e01687cb091603044c3402d833e05841d681d7005a06641c181b3167e00a43918367124106ce01481d7033e05840168199070609d2016c02d0706258c10b87cb166a03ce38581b2805b03cc12b819f013203cc34f81bf0a3a2604254957f18761524016802903ae067c0b08099075a126a016c51f0a1200a417d8145005903ce0cf8161012255fc61d8549037e147428f8509005212b42d680f30952248417d802d8e461c6c016419f821205841d68a09020a1a7c0148963129e0644085812b03ae1f942d680571b2a2ca4aa585d7033d127e8f880f28937168c490448d864a00a46ca915d0fe2014c4518a8f0d1a01cc14b448b864a0e9220ac3bf01b107963e481e5079109162588244855f0a6c20a82aa850f0a1c15740cf8f321e441fe80ce89131e4417189b088db234413741a38a1612442a581a321ad))))) (q (q (q (ReplayFast.packedGroup 6 0x16f4417404783ae258c0df804f0176011a3a3c001080d1d160e588788a4f00e450942638236075c293826324651cde00092908e6319042cc472f8c1e195204ac0950e5b1f14339472980f601f43434517a17e086c813426d84da145a2f8c26d0be1170e13685c28e4f09b44e6472584da2d9224dc26d093512b613684ac80cf09b403344dd84da1372163c26d058d1c8613689ce813b09b404e43f184da0fc221ec26d08790d3e136834e862709b418942d784da0b5a1adc26d06b50c6e136831a88af09b422b423384da08ca1aec26d06b907fe13681fe817b09b405e41df84da077a075c26d01d509161368244816709b4059471f84da288a34cc26d0d31053e136814e806b09b401a471584da23d2388c26d15911c3e1368a6e8e1b09b44d2410f84da043a381c26d127514fe136853e8de709b45ea45ed84da17b229ec26d0a79111613684448ddb09b44f446eb84da22e227dc26d09f502be13680ae8dd309b45c2451984da146236fc26d14f91b761368ae08db709b443d41c184da070236ac26d10e503a613680e8831f09b40c746d384da2a72368c26d144109a613682688cb309b432c46c784da2b52360c26d13a11aa61368a3a8d2b09b4539469184da1b02343c26d138d19de1368a2a8cab09b452c464d84da2862319c26d14d9188613689da8c1f09b446044e384da138a000c26d0001166613685988c1709b43fa453784da14da2e0c26d0f5516fe13687948b4709b43af459f84da1d522bac26d0e5d137e13686a8899f09b434344bd84da1882258c26d0b81125e13685be891b09b42d1445b84da167a209c26d11210fe613684de87cb09b425e43e384da12c2028c26d00a10f4e13683f8877309b41f243af84da0f8a13ec26d04f9071e13681c687570964807436782b222ba1a6c7d10aee4cc21a4c26d14ad0ade13682b6867709b43e2873f09bd0a36a558b38851300a45db420789a2133a05cc6a51f99029613680a50a0e071cb4c8408814b06fcb414023805202940118a60814b00a4011826d0052396c05289630d6e1ac444b836c814b2904069404980920c7436c80b914c21adc8ae868d12c6365472d851d1daa0ebc0528c3b04d502e61368963009202946ca86d90c16081c126841302410126024915d01720d9ca308017003e04646ca802912c62fdc14485270391081e05281b39876085a024c0a518760c7436c8029036609b41b380a5187602e422d8d9522ba0c740148963040e142438e828d258609ac5ea857500910a361368073052e1a1c11483b8840f029461d831d0db200a41a682748173081c0528c3b063a1b6401481b31b2a029461d86d90052258c96180b8840f457414683670d8e081c2e385c506ce029461d800d019a116c36c802912c609d43e5921914be1ea2103c0a518763654072c25904d502e64cc8274814b0d9c6ca80a50f9e039410385a107fa02e412c93490fe249147d6420783c21f3c08c8d9522ba1a541a48257091902e613681e10f9e365418e85a107fa09649a480b9015d039613680a503c21f3c08c8d9522ba0c7419d8a67038e0ff414440a581ca04646ca915d063a1b64103800d051a299c3198a5d014a4b0c1d540a58c1e258c3b886b7123607dc44b80a50ced081e1368367023236548ae831d00520e5c1ca87c30b12075c1e981b900ae081c3cd86910d0e01ccb81420784da1f0c36c89630b420ff412f82070cca1f921e9c26d0f862b841a495f681cb09b41b381191b2a457418e86550d1a566c072871307a607844858257091a299c057448d83c24574a5d848c87a74574346836700520c1438b831d0db200a40068633125a09d2072c367063a1b640728e5b17821b42072c26d06ce457432a868d2b3600a44b1871107a60784326921f01ca47c424b43d3a2ba1954346836700520c1436c86550e223654305915d0d1a00a44b185f304920f4c13a465586ce0c7436c83ab0caa265c39487c30da10eae1b3831d0db20eac43586d18c661b2600683968cab36541b3811922ba0c7436c80290e3a195407286910d920964137469184da2a145ea46558e3a0d9c6ca864d258609b41b3915d0052168419e94af0d0d19366ca860b0232457418e81e111460a2412c83490b410d9e136811922ba00a43268c3b05760d9c9fc464d8d220c746ca864d29f60532104c20904d5193632a82171b2a1a449ff87170f96258c9c686bb0c991a4636c831d042e1f2c8ae85db296e042c1b787288cab09b48ae82bd0db2176c18e802912c609d444f865507361a44474445ba2ba0c7436c87cd08b6147c3ad872915120a344ac420d8c26083225dc26d09751b26136867915191afe35a86bd0491149e13681d70a4d1abe9d8955e8d3b09b41b34693807a5e12264c4c909963f32348c62529f624f2344c66127ee2ef2342c44f1d1119ce1368818899f133c7e645d984da1762337c029239d07960f2826e8cd7096499f42a99722319c677837316dd016e136805a847309b411c429d853a0aa47db465ba832078caf1812326f215242bb866b0cde19cc6cd8e571c9a1eec32d46738cde19ac0f1812326f215dc2a48d7d1b921ed40ac819d193505d633081751aed19beb6e8b968cd75b745cb812304ca078c9bc85770a92578ca0c80291ba2336c58a8dcf1b92326c0e587af02b20dfcba28879100e2ba442688d926fa) (q (ReplayFast.packedGroup 6 0x1a222cbc24d0b7d14f60d6928481174754238808b03fe4a2419f846287fb0ff4aab42058c060812259c64b17ed039e0148963023648cc93d814b00aa47c4073446799fa2a8c0ac8b6e865b0cb432243f59f8e0ab485e43ed8d3a23421dcc43b087d0da65668d52869f01ec25b43298aea0b420cdc9630ffe066a177cfc509aa42da171c96314610b8697a858e859b4cc429042cbaa3a051400287170be604ec3c194ab00e60a3432f8607002224f429e84b305320b22163c72d0d8509be0c484cf004a0634074424f80fe4f9211acbc304dd019e033814d046a093c9c484670661097e1b489aa849f019c0a6893112121f1413e800500e64bcc1644235800a01cc11a406780ce0ca456e87e3126228da033c107021a042c23389090be6019c198938880cf1f1400284b304fa1cfc8e18003026647c40b78066846b0b341948add12624bca109cbd1204d077e01481de841313c437441df83be0e1413a80e503be0724a2083850eda1d9c1048ab2841721c457642098d1a0af414a833903ea17cc33c83e50e1e0bb4513952307d9077e34682bd01ca072414b416b87fa084a072c68d03ea01440b583910ece0e4c3b6877107163b9414b8293004a007c08e80e5295e1b4c22782090ace077c17682352e5e082a11ac69d0005082e165843481cb05ac346839307160a5c149801f004a1db43b3839101ca539417181df03fe067c104c25b04161df2072c68d02d60e4c1c58293052e04741c882090ace039417b420982d60e2c3468393052e0094149811d0da60634a57877103ea289c2fb8454831b094c11a416b8d1a063435e8209052e0574a5b81d702d60662105c661018508260b0938b031a1af42e381d725fa242c07641e585da184c10a801f0ae9063634681e50f8a0634170820928aa0ae42cb4209831a07943e282e1296e4ac434681f52712166c10580510d8a0ae410482f6831b1a340fa81e50ffe1f140288765031a0fd4a8c86c504fa093c177828505da1bb425e8003009e00e4017424f831a06142c487c50e5e000c01c953d15cd082e02881db0f9254641e441e580a254645a640518d621adc02881e5041508c64b187fe841701441c887670ace1f0c35c825f0032085a0f2c1f303b3091c3b1889683130954b144051801a16bc0ad81d903264e240c4817f1e9a0794028824f04d5079606c87170b49076611894fb0b5e3d341a782c70b5e00140ad86b10d6e1f0c0f280d9112e1c1c13e83b90eca082c0ec4231858e16bc7a6815b0d621adc118834f000a079444b8b72869f1bc4380827484630b1c2d780d11e9a08c42c489f1033d08c60688039240e52bc03d8230858f16bc0ad86b10d6e1ae43e194451c4a01fc44b85cf0e7a0d3c16380d90b12481a2d7c7090e3216963808022825704a4093812b01b1165e08581d707264e2495889f126be4acc25e87250072230c02982f68af70b84540416782ce203a2b3c76d0ece09f227fd0bb09a23f2a12fc3af0ce502be12f80ae89d34aac56243ad83220eb226fd11d0cea446a103c92f11e2177c1039006815726d400280aa898f131c6f48b9d0ade372a263ca0f0d063742111c2230b2d12de09481350acd0dd61ba898a893f1b4c1cd4497877e30ea203c245103510162f984b104910ffe0f0942687f30fe4316433583220dba15bc52f056d0cc6bab94ab02b62ce42f9939f129a0c4a139c05129f109c62f9949284533eec4fe89ea8377131c7dd412f966a085a08bd6af11ad040e0b083830331016608180bb0a3e18bc08180590176146cb6e8029022e15ec0b19325282a1e3cb478543010252bc138929b27ee2f9208bc0bb0a365b740148117295e129a08bc0bb261a147c08b86c30eaa040c10b4117adba4c3405d851f04e6040c9b481710052191c08b875504e9045e44e8ae903764634274916e8207040c22c95152dba02ec28f80590fa2045c28d86790bda4c34146822b04e600a444083fe82071f44a8a80590176147cb6e8103022f19846bb924f08de5d5c4ce410381764c3428f87d1066a1b0c1329515276e09cc28d96dd03ae00a44b18331080a19e40818117025e01cc35784a7139504be05d827304ca1f4419a81d7261a147c28d9515276e0cc42028103022e19e4b6e8029025e496427f41038cbe08a408185a4880b099433e975729561d3413e89910dca1fc49a48116866302ecb6e8029074a04be09883f0822f00a43f8849f0661016605d851b261a075c02c857b0b5e045c09786db0d2a19a4bc780bb2dba075c28d80590b5e4c342bd8ed5022e09fe557836c83772ba47e6412f830a016208bc747080a125c0b0926880b35b7408b936900b1045e05d96dd03ae00a408b812f00721baa02cc0bb0262075c2dd87930f224edc28d8ed504e6147c98696dd005209fc00f800100b205840b1818309be101c40b91a90bae07f40dd897708920b445218dab09063732203c0bb04fe016428d81d70002060c09885bb0f22505476a82730a3e4c3420285d10fee06ec168891c84ff02ec28d96dd080e102c2e784b70176146c203813103ae4edca0a8029138a071a08bc1d70b761e3c13980bb0a365b740a38921256e045cab494cf0b9e174455880350a8648aa139c17f032600a405d8105021209fc34f9415276e09ca3add31b034d1d563ea833487a70f4cbab474f8072061424640bb8052) (ReplayFast.packedGroup 6 0x58c000819880f301e485e422380fe07fa0d4c029035a06dc29d92b6826b00a409a8129825214ea0c8c2cb090e0b4a0bfc539032e270209cc05111ae093408b412baeae4b4c3c5410b8fde16b2084c00100520e4c1c887c512121ddc9c489f10352067a082c49d0e2102f63468724812b340c67c8511107d020e9b4800280030644000402da7b2484a000c12b03ae0414084817f038e1a7c29b85f1063200b4000816108c1000608584b70be20c640858029077e0f1c0eb802d245a0c9409c813d02560414084896303721a7c4a780830c66064c1d68aa5255a0acc9c48001012a141c2628222805b17c41e38319064a0efc09e810b020a042402c85c328a61a7c0dc834f054a00b42d6832b01790a96a2293d7054a3c8ca228b330b5220fa152c6c32eba0ac483d8695084e0a922f8c105021209ac34f85c3821612da29bc13f04d510f66f48de30a963742171c66311990b6633082e283cb1e440f24047808e0b620f5c1b70b85070e0f581c2871700a421e42d78f320b5a03ac6d100e906361c585368107020c0c6457b837215ea2b2c1b90ac900d60df8034889b001422644fb8d1e13ea2d7c5eb0ca1169e54587028b0b145c833443d836210f21e8c50907a10c4e2f9831285af1e4416b4179839605e224dc1bf0935027601f809c8af706b438f4565835a1a6201ac1af00690bc614182f0867b26c4176833c85430a841568fb68aa7107c1b145419f9a415414f82a688ff129c5d344298e4a0b42124c02908fe169c1a2854912c6251c33085530e7e1f149e2842911ae12c42a0824906761f9a2a9c553090236dc2b08daa8aa7154c2b28b208aa72c942b08b228a9b51ac76a800288ff11fc6d7854b1b5511fe240847f0a9a2c640028dde8887110c2d7405f80be32b22a7d0030cea4002260d6a7238a13043b045379b1e001407287e2817b07fc05e450183c25b5227ec32703c62d0a26ec07f2c8913169868666872309d43e4839127124ab44f8857b04c111b61568fca85eb1e6453382f505761bca230c5dd235e1182087d643021d118e1eb8420880b19e420243d3898a025a1b3c02903b23ad2103cde9298e36220e2c0050d3a07141038415000a03641618ab30f8a1f2c3614207a62a1c6406c41c5800a25a4bbd85f7010253f41ab820707a61eb43e987c50f96326c6e88dcb162a373c6be81d32e16120442f8dab117611ec6dc841f1b92153c1b396bb172e071433343d3800a17dc04094fd12d2081cbbd83d3249e10e21e9c081000a53f44b485f707a6081cbbd867901b20efc5a7846d09ba436423144ddaf162d3c1df808103fe0984238861d05ca140c36981c90a6d11b69fb843888c717dc04094fd12d2081cbc584fd0da65104948841f086337446be8b97263a37221e9c005010252bc050898314e2060c0c5867901b22d3c236879914060f4c8fd843108c628ba236cb4f09ba07fc29b8431175e2cac9fb40d5a67e03521f7c1d107dd11ae3d88744889b198c33095c087e71c5c59c43ef8f6a2ed48dd422983ba16140cc41bb8c06206a0adcf7f2b2211ba09fc02908d9048e0149432824300a40ad81210aa600f48e185c907de0fcc096813f028a1a4ca7b848d009e048c16883170e4a5684280845302da05843bd97650cce10ec89f41238d2604840a2815b0aa600f41f783f3045206ec226881b023e048a226c77b1a3641ec83a875320f108a601e86930242051409f812d02b6154c1f783f30be214041148cf902472adc1e881230ccd056e349855307e60484191831d007a470c2e48073052a206c1f7815b0e02113423595e306811c06090803d23860c742a983f306461724039829510360c8c0a281bb19f1048683c957f0aa63eec1f982ab05a650ec38089ed007a470c2e385c5024241ec83a875309a6346a380c3f320f60fcc01e83ef0aa60b4c0588ae88ddf0aac63345538aa600f41f783f32876114c058813902761bbc395976513c641d22a9c3f3007a470c2e4943b29ee013c09c813b0216154c377872b19a10b2e1658bfa8def1c4c3b5945c8a4f3eec82b829f208500760f083c90f262344930815b0a4e0074a7c81e10792056c293879311a2498401489152f0250ca293c0150a4d0076014801d122a5ba4a19412580520492073c11b01ce1412378c14d02b600e44dd46078e2e1e0c1468e41067618ba115c71704561e0c30486070fee50643a846e98c1255a236fc64b0fed1b7601486f706d91abe6148c2300522bdc17d8c27148e307234acd0318de255c6364685975e58fa341d3f51bd50aa61548a988cd338cc0e3464f8aa2117c5c64647955e09443a14417882e21d2322c073121d151e5fe8547149112868e3841a822b128408a45bf8b7e0fe231acd7b08ee2c32309cb1f16422c6c586937315d9180e14888d305290cf613e833d099d101e14d8407055503ce079897f197117de02086848bdb07248f088cc8bbf147494d448781a21a7220bc635110e21fc8fe8487082e153c327459380522c1a271c0d90be61c5c1e6410383b6040a08ec3391c4a01fc55f85d7031a0a5cacd86dd002e0474271896e83cf14440f342e185c2164a2e7c449081a081a2b3c7090ace1ac435b88968b5f08443198e9d0a1d16967c3950d1eed001e4dc8006881b5134275801f0dbe1c7429042f3a3e6103430882f282cf4e9c0b3459b9daa))) (q (ReplayFast.packedGroup 6 0x15f42e083e0802b005c00a87d300ee15f40578331002211741368e4100324b6405240af8fa6206c2ee82f480ef1b0c2c7881b12ce0bd2017c041007e005c18f8325005200bc02c80a1069a56f425386c300d3220432d406582ea5dda017c03f04ca0c6400b83bf063e0c940f085210cce49dc9a680770ab62ccc01740618cfa12b401ac81b068100ce33c866110c626d2017c98510a6319a015c00112c60acc4f8815d00c1003e3418b1e8017201407e8037083a003c265904d0016201407e84d5006e1074007905501f2035c25f83910056412c16594990c7e136c0178d9d006e0f7471e90132092411c82984410b0e4842017c03721ea432487992110fb61052015c0d720961a2ca4c8e41006a13b4827852d0a5e05040a28687015e122c2e286f68017201407e8037083a003c25f904b0ff200dc402841d072203f426584bf01f2002c06b800f09aa4154826802b0c0e249c1d4402b900a03f401b80f901ae135420e800f20aa52642658391209e3904296904d01ea00ac38d87130b3247cc12c850e80571a2c720852d209a526427680350a5e00ac36187f7005e296c5328620805f3abc2bb8ba1173a2e8c52d93f916ea35042a8956c8057160401586bd16dd00ae3b5827d0ee21b140fb81d90592128cac8831504e9003e01b880501f2035c00580fd07221fe407a8427005e003c0158065016e4a7c034868d29323904276873f006610fc38b85f303ee4b12034c0691f2902de34684bf07e602dc21f83a8816f0ae41d040658056003c0178427006e201407c80d7001603f425f83910ff201942f995d70751019601b880501f2035c213800f01ea03f41c884bf005e00ac145929f00161fe4032860707510196303843e8057003c213868d006e201407c80d700ca526472084ed0a5a03c405b802b07e617cc0fb40b78ff220141c880fd097e00dc07c800b01ae109c017800f00ca03140788e410a5a5264276868d03ea03d41d480e3249a02dc35e876b0b22192c35f857d0af207dc13e866508e62e4a05bc2df01c6165405b924d0d1a00d407f93f9020103fe01a967e81c73904346828301c6177c36140e38a5e077c071928a81e31fe4402839101fa12fc01b80f90016035c213802f001e0194062949909964d6415c82a8818b390429683dd08ba25ac07f82512b2208442cc86de80cb003c0178427006e201407c80d7001603f425f83910ff21fb4078845d023e46cc34680371f22417c84788b100ca42ac062802b07e61c5c94780e504ca0c0a08fc3dd01ff03fc92c83a881e30f7416a80f101fe3e4480f8b77215503fe01585f30516000a078c68d05da0b7c7c8905f00d2087c855802b07e61d941f2400f900a03f425f84cb214e00bc2138037100a03e406b800f01fa390429184cb01ea28546ce909d1f2642d42f784410836473443288bc80670ae4078402f884e00dc40280f901ae002c00780fd099603d41ee803301fe285ca7d9499023e00e46ce8e410a4607d484e9021216617fc09f93d300aa389c017896b0e424d6209fc4db09ee424485a83a70882128208fc0d1007217ccbc2811f27aa0ae419693d307be093c27d86ec81ff109c16583dd1c7a00dc40280f901ae00cc31f80fd2932136c005839101ea03fc84990b909fe17f41d387db10ca111c70540ff900a00dc07c80d7084e00cc720852f028209ca019c427006e201407c80d7001603f425f84cb07221fb485390a9028a0b2c855905f043603fc80f82010066091c16a826b2cd60af409f421b859642ac10d901f01ff0eac11f966b28c212cc9a4804905da094493686c301fe4a2a11fc2cb215642b41ec82bd122641c481a823f0c6e16ba213c037100a03e400780fd01ea0f7444096870a461354861803714a637c485284410836473420ac86524ad0aa62548697006a0a5c14a80f11d06146c1358341055203043d143d9888e42b21d6c0d1049d0ea601b80691f2e3e547c885eb1b3a526431f84db1f1a17f41d387db10ca3ebc705439189a203f21bbc029128d0b363c886d905990d3e000810285eb0bd4305431b9b0e0ddc5d04301833a329a069c48701a509c62b781aa805717cc015831b04e10bd6148844d0e210b767bf868885771c849f241a78002069a0f7c64103dd01aea4c806a854f00040148644807700040998127007600a425e809a84e31c5c3fb82708543146c748422780024d7a10ec7c30d7222320e0c21f043a0b720b3d5491035053e15382a10a81017e444805e821f49840f487d50117022c9fb40a7a4c2121c02c80a7021e56f41a6834f24c207a417a838103820f62087c0050141029e9308265021e0e3c1c080a70fe2043408382bb14b64b3c3708b59107a497c5ed859d17d5029e1329261082a147c0878381071e309c28d80050ce20d5c0a7830116a2029c57c8cdb188630244a08c2c814f15ac11386a115f62fb46028c49181a072c1d480a70226055c0b34301a4c21054284851b021e0e041a694150a920fea113c56b06022bcc57d82270c710c0661481cb0f5e06ac603414f800a2d845788be117d22f5c0e5856f0f5e1a840d5410f83d20994930841505ea000c08787f10a3e309c5fa8b5117fe0c047dc80f71839043e002814f287e5ddc08742f5a4c207a413287d508861fc408c92451f5a0bd40b5434f80060cae9849258856700049d042a583b6) (q (ReplayFast.packedGroup 6 0x194bab899d0cd108be3dd830f18322d44610823d17b508ae57b830f163d08861108ad0816709f427880b284430dd44da421f808e098a10dc527053a3ee4151904081ff00a407f4213864a2cfa01ad3f7006908460eb86210db5083e27a8fba831f1aa40c7858e840300a4a20413382660bbc84141ff819a058456341fd845e07fa0fdc2b7095507e61be920e83ef00acac040b580fe02d20fac7212a5d02d65a3826b016a0f1c13e41b587d2216c47982be83371ca49f241938b6a16dc3c8940a826713247de84cd2115023e04781bc824f1efc833411f80522bac1534109805201ca069d5e920d1019e0cb8193059100860148077025217cc010814d0a7a00e4a7d8073091a26b449e869d03c209d433d80d3051a019c33940d38cf612c44b180770be61c14311819b05921462010c0290042047c0698108823f18bc010c03f290e00a44b180770be619ec33c80212eae18b41e6828d07f21824289807323e20c4c19d825f08a9008600083af021253e40938133009e00840e34109836a01de38c80770052189c598939e80ef03ec4b1807681f707ec18b82c500561c6409480fb03ae13a4135811f021103ee3e281fb062e0b0c015802912c61c6417d81290be61a6c30c97570c5a0cc41fc860906765e643a085730cce28340fc81f503ee0fec58680fb163507ee38c85f32a3217cc0158719064e046448f40778e3217cc3fb81fd00ee18a20d2c63b1f75059e2a38fb8825306940948717051a047c22a808102cd07e66f38d871ad63ff45d041f78dfe5bfc47b8d811b062e1c45d8f4283eb1a0437f88f910c207d4b7f81fb15d907d65c58d8282cf0b2c09487170be618bc4d683cd0056059c13541298f061c5c3fb871703ea18bc3c187170c0a1754bab85d106b619ec09441f58f0617542e887172eae1ce42f9862f11da0cec27741eba82a1dc493041b581b2138c0d2d3770456005c303417f8da61bb43bd416792c6165cbab87c50be601dc189873907f20cec22a93f71355056e194832682930c5421441418c1200141358685033d04fe12684ba825b258c12683ae82534cc41a2401b80364c5208fc771066103feaf18dcb1b9a121458a40fd86f2328a07cc1cb076a217c405817913ed03c6355817b034a03d499e8063284d03b6031881281d700a47f340e580521d5a071c001254903260008134818b04f4bcc40b78a5605a2059c05501d502be00a826a814b267c69e4095805609aa03ccbab000a596a03bc67b080901860308f7304e901864b1806100a21f0c311862502fd018602897950cc607cc315405783c6146ca13403398362bdc23e8c24805f4b4c94787cb050e08c42d0402b802a00040f080290251005613283bf0fa60c7c18c81e1006600ac30c802f00f2005433e96af0cba54c4b144015805e00ac02b8265077e078400a814900c22cca00ac02f0056186402b8015077e0c94014812d2da201dc1e88b3280ef006428240618c320c940f0811b025a07ac4318758805f00ac02b8033002a09941df87d3063207840a2813126ee18643388e3d0cfa197412082390426218c43385b91336187a015c061005e01dc02b8033063e09941df87d306320c940f08963005601e45b188532eae4a3c33c8691062644dc11b82131e4616a40da4079805211740768073269900ae03b805700660c7c00a8265077e1f4c18c832503c200a40a2813126ee00ac5b1908720ee3f2422e921706f60094855809b097e03946e8402b8052258cbab928f0cf21a4498a83130c1212f4015809a80c300bc019831f064a01e2017c07700660c7c1df87d3064a01840178b6280f3308c0148af70fa611ec1368c1a80ef0c7c5fa8325063e340c019869b04ca0c6417d8ce519a61b3c0fc80770df623e440f822080ef0c7c1928d0300521ebc3dc8d0519fe56f402c80a080af015c3e992750066015c18f801503c200a409883a12b7a1baa030c265063e0c6419281e100521174076844d2b820b1cbbb405780520c9418f803300ae19844da405780224c5428a4035841e015c0ad403380660c7c00a8265077e0c6419281e10052018401a899501420e2ca9e94270166206c633824b166500d60308033063e005413283bf06320c940f0802900ee0aec0e49441140a478416c855b006901de014896317be069c24681b902c202cc2cf881b18ce2ccc064809480c300cc18f801504ca0efc3e98319064a07840148131097a1bac04d8077037227c431984530b12018403c975d18ce206c90b8bdb1102316c814407995d241ec9ba903e80ef00a425e809b0dd6258c4ec81c70dda02cc2cf81631036319c06496651e4500ce00a802900b2026c502807b0b46492a00ac039002900be33c8672802b00bc01f83ff0a36010400b801304ca0efc3e9831f06320c940148061002a01dc0508455006652ac33c80a5273e14fc5f1403384ca083c3e996af0cfa497401986c30f3a01e2052d4ab273e29e203bc0170fa6026430182a500ee206c136834480ef157c7918c66802b0c943e9826500c200bc01f83ff0a36046c02083190026005c1df831f03c200a400a8099088a180c330826d249e059c67c8881289a14fc23440158fa609940308041007e0284228801480c353acb0387de802b0994009820f002e1f4c4b1801517ea00cc4d8867d2eae52ac1ad807700c235dc20683e080ef) (ReplayFast.packedGroup 6 0x56f42c540e181462e7c6f580271b9a1ebc350856f01c249841ab8029163a072c0d58d690702340407b81f91f7103866f58dcd0d42028c5cf8de50a22073c764928709f255b43658d011ad2176c69f40a39bd6009c6e6802900b200040eb8b1d1bca5b540e9851108f6370407080fd1e9a028c6f6956d1a7d03f66f28dcd040615842a582491bda4db46ef40e19bd60384078cd3f060e3092070c0270002075c02c96d50147016401381d7000204640a594fb17e1009e6e682fb0146379407e8d85244a075442f88bb01c22e7c0138deb0ff624346f6854b0492377c9b68122804f009c1918d00804f03845cf82fb0146379407e8d85244a216446e885f117600a401380611bd9038617d80a31bca03f46c2922510be202c45d80e106ae37342b1897b1bd60c8c062c17d1a01028e02c80c506462e7c07080c5077e361417d8dcd12c634041cf8395032a377c2bc835902da4cac0ef85671b42028a062c0e101e2031402c92e4818b4c345cf80f11a020bec6e680fd1b0a06546ef8579018a04145148b1c820b37ac17d80e106ae36141f4885f0ffa202c6e680f11a0203dc1cc93071bae018c02b40fd877e0382078c0e11b9a0b0c18f8d852cb203c41c9838906b22e7c6ef8d651946155c0ce40f180b203846f58dcd1bda0bec1ab831f1b0a0fa442c88dd10be202c42d88f32cb22e7c2b7808f0052142428681e3163a03c46eb40e181c20c7c075c0eb1b0903860708b9f1a020bec6e6802900b22c746f281d3042e30ec18c8deb1a7e1a94288956d0d9e37b437e87c911ee48b445d8f451bbd009e0148b1d00b237940e98dcd06e2009c3fd87351bd600346b440e19a0203f468081711b9a03dc09a8fba81a3000495940cf8a62166205acabb108502c6068819a812f41e40589073012e3eeca39948708a641ec05a9074812f02c483985b320f61334abf90750ef6025a05ac77b07a502c69b4845320ea02d47dd85b320f6134c83c87530162374205ad36908a641d483c844f086e01040908f89287e41dc05a865326ee41c483d80b10972025a05ac6750bce41bc83689d5082e315a04dc60f190101fe12880cf01690176002805c80e700140d08005002600f44da4071a98e038202ec0610d91013e19c826e805b08ec0cf40138026121c0908005005a234401c803d04f65e441104013809e00b40388005002647c49f24013890e075c0a68073000a04ac0168193007a004c03f821b00ba5e5c1a0407f8c0603a4226979500b9004e0c9814d005a08b40094073800a04ac01c804f005a064c8f0807f2a7a05340838b470b8e190c00c84552f2a1f9c909819713860172027c193005a0eac33e97950fa6001a016c00500e647c4a1d819312c600e409594fb090e2654a7c83b701360f6c46886f1009e075c3d186ed032204a4343802d02c6017408287cb00da189438584a708aa23ac12f827c8327001401c896323e2121c4ca94f907b6026c428804f0f461bb408385c728be4e744284107800a041a0c7c66100720edc477403dabc606f401e8193000a068ca5580730b7a04ec28d81291f724a6c0c78f7d1b5506f605395e3000d00f601e91c30bea068e3e880a71669064e0c985bc8343198401c96e8832710dc002872900b25a320c7c34d0cb6238c23f411d878e0c7c18c89b080b7016c08e836483030014a7e8b5f177105e624380d882af258c51293392881053600283ec8257000424493e4821b00041b7410780e60602076c29b2eb9031e1b98ca2804b055c1b5856f0f66142c0d0401f89ce007c3d78d87014e37aa00fcd89014e37b2009c217000f0c2c4b18d4105f6001c6c38013025609ac2e285f5000a007c0f180590b7a146c5c38d7d0a9a35fc9fb86351af20d349cd8d811b12274c4be401f8cc617142fa85f3000a2c3408c89631b06262c24093f7018247546bc854d083e108c41886e304f20b4c0c785cf1af9004e0028007161a361c6a0830b0032176c6aa826b04ce1e1c0098d8315b6362439a894b1af9004eb8f8bda800f350417d80070052258c185822b018e05346f393e9090219846da80250026007c41880bf1496376497a83f71bc2068c6e7402580524fa433080ed002e009403981070efe0a14106892123e612d2076c02927d219846f382d9021a03b40bc846f0a420f7a0bcced50816184490940ed81da35ac9c6811926b21b8c2a983631bc2103c6e784ab0a96140c9f58509114e22d486b414d800e00a40638d410616046417d830f1846268403c80ed02f247cc9ac8831050a0b640868553184200e4071814d16a23564adc4179983e05e42ac8ed50006484c96f801882f303b46038d77083e30849138c1c81db04642ed95bf05e2166c00c40c7801e0c3c5db400780b200a41178d4105f60c2c1158007061e30a45a888a12676217c40587fd032630642b8817902f6031c07a80ec832701645a8933b10b2237432d856f037a14a43998c071842176cadf82830aee0b340c9400783a201646f7831b17421ed4601885f10b2202c42a88dd000e36d432d856f046e13046f0423780520d347508b44800f37bc3da81d100b20c6c601885f10162e84241857108ee25846f5942f1b8602340bd8d6b0fa2493c0a9874b01ea0a0c010800706a108be6a082fb0f8e4c3401481192e76078c99894190af208ac1178db5090611dc6f58dc3249e)))) (q (q (ReplayFast.packedGroup 6 0x21ac10b4233878608ba05bc0b7003508be12c833c845b1d0c0914035a36600d2115d08b055a3ef204bc09720d505a621d83b0818b074406240db8e2a195205bc0b702d211d406d41d983b209820c5c4c3169e198c1df818b08960c8c119418b84562d3c2ec83bf0b16060c000818b045a03041a2422d8b46242c3ad8387008a0d12115c4c31072162a016c67f0de900a6014802c80c700a403140478052011a012c0290049082e014820a844300a44d3421f805208820abc02902ad003e014800e814b00a4052421d80522b4205bc029016d00ce014803280c300a4030421980524fba106c02927d1080e01489d683f300a426e41f38052193a0f8c0290c25077e01485ec83ab00a411a41d392c6165a0e7c96313b1072e014874e8393258c1a441bd8052262a0b4c02902d106ae0148478834700a4b2241a180520fc20cfc963050106760148304833700a449c4195805226220c9c029110906460148904831b00a44c74181805207220bfc0290a7505f6014843882f7258c5ef41758052260a0b6c029134105ae4b188ec82b3258c4ef414d92c620020a5c029140904fe4b189988273258c359413592c6256a095c02912d10486014845e8237258c4944119805252ba08bc9631245041e014955a820b00a4a8940fd92c6178a04fc029013d030e01480c281f700a458040f980522c2207ac029161903c60148b2081d700a458240e180522bf206ec0291631036e0148b1281a700a458b40c780522c7a062c02915dd02d60148aec81473ddc10c8fb28143389431e8a80812b496401080d31f3501ce36983950e820e7a036c005093d018e32d8dcd104636aa023cd791b061204586400580c6011c3e28005014251042c1845300da493c9a087e7136a2d1ca7c89a101aa218c5a7800280db018c0028047014215f42288583288215244b194f900da198c13291d5136a262c105951306e60564355813f092501b60028063008e02842298005288253e499f80950005018e023858900c61764039406380c600ac03187c5008e065c916930d0b12258c1358663268209a41a2975724564752031c0470b123d3413593690cc6000c12b86ed1bee1f9a023c047255a028c3bd4047808e00140508005008e01b43e28963031a04e40f9818b03060e4ca578663018e133c485811904ae0be403190d880db01cc02387c5000a02840f993690006095c3698df72681011e0368117261201b43bd80b5077e03245a782fb11ae1d243e28965008e115406093f70e862ebc30a82e5038a05fc28485cb0892031205ac06d0ef6235c4b1824d090e1f144b280d90a1202d41c9838f2612001c0c08a35018b196c50640b580da235c3bd8741090e03643e289652612000c023868905ba03043748b590da60e52036c06d01b601ca036c0b50ece001406d80c500da1f142d98003288205aa06dc0fb00da2d3c2c640c780560c9a062c06d03e602d6010858c814700843f3406d80421e1a031c7c501f64d045a7404d823201cc0714025804a2c82023cb9b08a9009e18b860c804b001401387cb2bc60094568924f0042011c97a841f07ae22340ba4047804e1f2c00295e315a2493c31183b3008e00340f891d527ee4a24024861c808f009caf1801f008e378a013c1d10766001c1de885f1176009c026806d00c62e8a036c3b3000a4e64568932f04d5018e6f7834d1bd225ec6e8404d83a20ecc00383bd10be22ec6f78de3009a37a4031890d1ba1018e6f1843d009b009c9cc8ba3009a155c6e8404d804e4e64023cba302b20c02013c005004e016401240279b6e2e8c013856d1ba1009e0e88db70766001c1de885f174611dc6e2880b1bde001406e80f902f6018c01280f52eee015c30c8ddb009a3742012cb211b6e12046f4401f816a37746e585551bd1006e00f95e3003e009c6e689631bca011c01480251b0a50cc0368ded0f8601845cf84190a12142c6eb811b0b56036c4468a45003501b60238de5004a3614912885f10aa202c45d8029003e50cc4a38b1d1b9a009c4b1856107aa14242858dd700da100c10f8b9f0146031c06240259bca00a458e801f004e373461d80eb01ce03c41ab8dd7173e158c0708ded07aa009445b8d6910120d1c06240e19bca37340788b9f0ac6009c00f80e71bae011c7aa928d1ad2328c0248d011a7e4c4c42393ca808f379400f80271b9a00a4070800d000201846b48ded0ac203c46c2835f28664af4284850b008e14f43108dd681e3373400f802900c237b42b0800d1ad21cd458e81d318760c8407583572d3e3402070cde5003e009c6e68b9f01c2039c6eb80f11a024a341a38ded004a35a2078c01f184a0bfc0248d3e81cf078428e80e681d7078400f80271b9a14242858dd701cf1b5c07340e19bca37345cf856300522c740e98d850f82251ca1980a3257a300c284850b10be375c42a80c71a020c2461240c792c6009c00f8df90746123c10e89171bda46c4b538dde814736140638b9e803f03ac6f580e1003e03f4680401f81462e7c0788029163a072c013926106ae0ecc6f58dcd251a23646f6801f1ad21a8413840f19b9a37ac0518b9f1bca144407081051a024a346f686a109f235a430b80f0820b37ac07080fd861a3092070c0a3173e37ac0138dcd01c237b407e8de512f622dc40488c5251a0e1468084111ad103f60708ded0146) (q (ReplayFast.packedGroup 6 0x26006858a800f000c0158459000e000c0158005001a002445083230d5d0026002800300560034b57800900320104229952303f2055c0a5843b152241d200cc003001a08040648005000e0c8c0048437062e0a6c71e801920f22db47dd807f006a08548168097041a08742e285fb03da18dc088940120f651748384019800600ac13580c9000a001c191800d2d5e002400c8317056a0b0c1cd801f24ee04cc1aa80cb0cce4f4c0be91d50802071200fc0c905f6142400f802f0e86030451c85a2805f07c4106821d037a029410583e904321b3c5d481132b62216c42f8dbf108a1ff405481c11205007e28484c70762081c44084eb27ee08340de80a514d2082a004c005000600ac00689d2800f000c0068003005600140668005000600ac1cf801f064e0b54004813d000e19c47dd8f8920ee17a406f802f202e53fc40d8bf4805f2db4a7f907b012e012c821401f8012000c01580050f960c7428f844b2f2a493c120800d019a2d3c0224009800e34ac001802b003e162c00480030056007c93b934d000e5abc00184fd05f60014066802f08a6113c210854508760172017cae9098e42f4170813302f900260648002800f001436182130007001c3e595e30006112c33e924f0cbe05b492c8df501aa038c1004003800e578c06c851d0f961894311810d02521c2c98489210006166c6fa814701c607840048679068216fc03982aa80131894004879b0cc600ba004c005027e3322003c007009a001c00480e302f64da4001803506890026004826b000e099c9db81dd261206141ae80028013001c1328aff0306020a003c0a704d6001c10080d906de001407c800304a2002413380212e9a2da451688510ddd0026053826b01f2000c1288007000a00245ed816d10a21d0c9fb839f073656fc2384009814e09ac07c800304a203641b780071f72162c2848005001211442639062801310dc8ea8455037a083410f821d01561524427905910a2216c42f8859073e23cc40588dd041607c414d9745011e055400440f9814e09ac33181810402162c002804122c203e40ef82d909c2099cb57816d02ae0ee2053c0070b16060410080050fa6099405380d50006010407c82d9043a05b404a8c390ea6418a003c58b0302080400387d304ca029c06a800300820b64195816c810701340eb80e30c6605ec04140f988a6162a07ad399040103be17991b281d7328c64c847d01c1004e00980aa81bb161461340d38036064424180b501a6037424884d7112a226444d88a7101a109447e836101d603e417e80f481cf4de4317409d813a02ea01ec14500790146011962501ce01440d940e79876008c4fc873d0e76067c10b405183a61f9a011c02101ce041407380511606008a028c0510252042c3f380ee82171adc358823101df014409487070045014602880ef00a21ac435b823106cd0146002802100a20416384802280a31ae435886b702e649fc35b811700a200e4a9783cf153503be0108e3e81cf1ac435b8231025a1f9a05fc00101dd02be19280e6815b1e840f2409d80020272049c1af093501c6157814e80db082413e40618c623e1a02dc0a706d9007e000875a802b085c006c00d032e00340eb81cb003e0c8c00680610a92000400a82fb00b2016c1a28341037a08742bf8371020a1ccc26c86a702f9016e3e5800107ae1984927846f0e4649dc108401f83ae007c00681cb030a016402d8345062e000400a807904d603043a193f70422168c31086670195016e00f805b00023eec006857f0b1210dc14d8549002a0bec02c81d7012202642298029039604d42848093040e09ac12e869f018205942dc80d7037a02b4038405b801a162400f8001002a01640eb8185013211440bd8029149a087c05f91d50215007e0068001002a0bec00f805b0afe16242a4805908a235dc10f805d868208340de81051082087202dc00d003e1624000801500b2075c228802903962514135825d0182050410f804596da05b2014c17b0dd9007e0008015263201641a2800d000200541e586ec801b000400a8059001a007c159800500b60c74022815f02c600144f8975729561d341f282e70051016e000801f13e20acc006805903ae016c3e5832305ea017403b8723103649dc1a083b724bd017600f800500b2011202dc05b0002005400f82b302ba001400680590cc6011403b867b02b5016e00080ae803f017402c801f000a016a00fc05d00b20e4c00f818b090e05ec0d3405d801a075c036831706465d5c712818b0306121c9848091013205ec1ae81a72af60c8cbab82b5062e000400a805904d61834171805d086901b60068001002a00141cb400d800200540eb800d02c24d7c0cc818b012202640bd81cf064e09ac12e8257156a1a7a00fc001002a016c0a28131008a0ad40eb82270646062c03680990776017400f826b04ae0304aeb816c80bb045429040458002005402d81d7044e0c8c18b82fb056627c40a98a4d00022cd41358793008a0d1410680ab037a08740528221109e0264367873510ae046c16d884d04ee0cdc16882250d3609840da80530a1249da02dc001002a016c1ab81ff0565016e09c818b02f61b4c04c8001002a0e5c02e83272d5e2cd4135805b0bc21a7a09cc2b302c6007c83a41218e6204e2062c121018907ce61d8520818b154406281f2846b) (ReplayFast.packedGroup 6 0x41e4101837f08fa2e52016c02907060604100803d016200b40178041002a011c9fb8032808f0f0c1e08381070a011c5d78bf70811011e19f82d70445010600a8381070a015c0208097024d01061c08232805f0e041c28029070602c401681290d3600f402b818106ae496402280150466049c543805b194e327c070801b08d62d82016c0c30702015c01e801507060e1403881810786053c1178baf02a2091c2c5843704021694017804118724924812809523da4a44156902b202a219482d8637106e070c016820480830544020905920d247b44329015106e1394a6a905b25224192020c22b055a40a429284e521824a4484c402f8b4a3ee411580a31f66149427280cb25223efa014c02902c206b40db817f00fa54bc93b4029805200bc02083a50f1e02fc1a94041805e00a406c83ad03c24d541a9402f82f200a601481f503020c7c0f083190192015c017803d1036156c5a3811c805f0c7c06380b68053031c00c81db07060d3c0008047063e015c02c8319078e026c5a380ab080e169c01484130e4e01dc6a388530b9a2d8c03c9593005e017c1b4861b008102ae1298014808f0c7c06383831ce21e3c0ed879b2306091400c91dd002a030402b86c3008e02ac10e837b20f5031e19287cf074a036410094f881771b0c05cc2ab05a6015a05bc6c3003300941c2874124ba00543e48775003202d68ea8034815305841c180010451015e02b801b0152578c68140a981f6015c24187b70dce009405b971319ea003467d8ea10d9a33f405a8cef249625742848b6f19f22ba497c817711565cfc47980a8816f1b9cb89848319ea3a8467e80b51cd233ba05ac025001a0ecc02c80cd16de157457483ee815319d437c404b8a3e492a012d4190176578c012804b0036120c063404b8f8e4cc42bc8549054202e40128509016e4c3400d8483009602d435280f7015102e604680250906195a012c1e30f8e16ec2bc80b7261a578c150809d004e36ac06a802519ea02e46da40d5adea36ac00d80251b5e36b4248854e81973f2415690c08187004c9b48453282a00d422780c2818b12c4372405b801a192400d400d8026006c614800d064a37bc30d81f700b634140628de900b22e8c1df80cb20ed0036062800d1bd1016e0628de9063e003602d800d01a739a408740cb86f2329a062c01b090a03c2061d1d5002902de94680128033114400c804c804b2e4c6d580f719e9006600c81eb0025006603b85830af21d943b580bb0b62006435e86b5004a10bc0978015062a191a001c00301d502a600180d2814f000c11a40a5800608b2031c00300c5025e0018b7e8037000c00d408f8006047a007c003001d02360018dcc8113000c07f4033800600ca042c00301c9020e0018b5c80bf000c02f407f8006328a03dc0030db901ce00181d480df000c0924069800602da032c00303550176001806e80af000c0cd404d80060dda025c0030321011e001818c808b000c33740418006381a01ec003098500d60018122805f000c655402b800618a2013c0030c5d00960018cf3010a02240e383fd03b20db200cc0030ed615e42c18023017616c43b293a31c6610b44ce81c707fa09fa00ac00306d9004e0018216801b000c0c9400980060a22003c46d2185000e0018007007a16f2003c003000e00340fa4007800e004c0014007831e000a002c6c70291000e0039309000600ac0048003001a000c00c8143002a00bc0128019021a001c33c867b000601dc20387232956142430c80050302009c073865b03f60112013c341043e0c5c0134015805e0094003800300321c8ca55810d00ee00140d8803501ce010400a80570b1615dc32d84a5008b274c107404180f606fc13280c301ea068201ac007005e006400187230a12001410e820d0f5e186417d802b002a03140de83bd2d26216c35188f306820ccc18b80a4805f00d400180190056001c00a802f001219e4086850900ee0bec002842108de46c422885cf02d100d6001802b079500be00480070cf60064086933100ae114403240098012000a013c0c5037a0834b3d80a4804b000c0068003077e009415a8b4f000e19ec33c818b06ae0064391810d0a1201dc30c82fb000a0e6c0c08027037206c40df842b04ae030439b8b8906aa1e6453585c10a0e00bc01a8069037900d601a81cd03a202d201ac3b510b623ccab783330d9a34ea017c0690419009e00180070cf619e400c80050b4608041df839b169e28e41a1801f81b6098200cc0190056000a00cc5bd0032007c012c003000a00341cf401f8006001c03b801926120b04099817d000e000c5a793f723aa18240e24019800600142de80150032007c0128027005d00966c48de90f820092017c003000e00142de80150032040483c807720f641cc00f80c50ea641d40178047006a29da017c00305f60ed442f880b2d8a00bc05a8b6f09021a8c5c98ba1006b1144231402f895e5ce46b1401f800a0404001800700ee08740de820b044241ec83c87b50ea6467a00cc003000e16f400a801f0cf2053433d8327167a00140668003000e01dc00c808d1fba119a00fc003019216f40028003000e005403b9309003e00bc9a68e310b1605f497a8430805f000c0038323002a031430c82fb000a0c6cacf81e713cd007e00183230b7a001400cc493004a3622003c003000e))) (q (ReplayFast.packedGroup 6 0x9c00cc00905d1004609b8001006e116a006c09d0099002e0378009802a002c0068013000a00cc0048baf23aa4fdc92587d503d24984944808b09e207f2005c00d002600141df803300122ebc005924a801b004c00e800d004a001401a8baf23aa0064944400d80b60044006401d8036003c30d86e7004e001400e8baf006a009402d851722410076009802100160072010c487001e1b9c013800524b1002e0058253001e1b9c002801303c2008418c8e8312164e5cb6c402180260954129800f0dce00842d183c7063e04f40f7856500ae206c258800700da01ea010c01304a607840868019007202f405c400b84a604ec34381b7035a002c0a28005007215ec17b87910792004a005c659028a094c00786e70042008c11d800103ae1a1c0c3800b00260f0c1c68057009e39540a7402380420e0c00940218cb24f840a2825504a60014009810907861a1c09d80b3067e05bc039928900d200d4012851b0f1a01ac1ce401f8d5a4162007c00f003e004c025802500b6001401380dc803f003c012800d00b6004c008c3bf20f20c7c010400f801e00440098051077e0e3c01185dd003e0f04024802900562484388401f804604240478049052200aa008c05b002a004c01a800927ee004400f402186f6015a00fc0052b2607dc61c4011802600141928055015e512c2c2400b800a004c00a80850ba60acc956873d010d001e012851f0d85001600280c30016004419a801300320efc00381190b1615a42ca8f4d071a007c02b8fb920b2418c09384d10105001e002800b00260f0c1df801900220cd4061800708aa55ec3b88181040202c41ce85950042005412c91d5096203bc02086bb0a01008600580130032030c00280072af611543b8839d00220efc299803a8023002ca7d803d01b1002e0058013063e002c0028013000e00845538325005e08040088214805f016401a402180160c64009400b802600644f78005002600a401c868d29f600840618e3d00320ecc2dc8851034a00bc21b8867117a21bc425803f0536002c0b8818105320b542328310807f0064a309455030212645aa40398592086c02b402f80260014a7d858b03b600a400c892101a21fc401780bd00cd00160038013002a0114014801904b2095c002803d07860f0401580ad04fa03a42ba82eb092a060c25e80390b16068c22a40398a6a041a015c2cf029e015a002c0b9078e0f140024007800e020401580532a5e00e400a81d702f6046c12b81c68057001c009801508a2505446480290fe20292002c407000a015a00fc2fb071a00aa003c8c90026005412c8257008e001c1e380810b1605d4501801f007e1b52003c04700ba005412b8013000e232442897930b1600a400c802b03b60b2447480bc808f011c00a82570026001c2c586d3071a021446f8df480bb004c02e83bf2f26036202ec01504ae096400988c901025e4c2c58175005203640ed8a03078e007c03a8dbd0331011e00a825704b2004c00380210b26011c02e83bf0c9a0f1438480c900ea02042c581c71b7a4ac202ec0d900a6115a023c0130096164c0038023002a095c12c871b0e0e033c03a8acb0782071c049871b1596008c08c858b22c200a400c85950642015c015812702ce0172003c0810b1605d48b08047004e17e40038013077e0f1c50180150da21b5412c81c9007f36f415240078026020404f803f0172162c1c68006808f020404f803f02ea162c08c805f0cd6004c61d8497008d017e040809f007e162c08c88c9014e019402b81bb0102027c01f81190256062c02f40658b160c84009405f8536053c14a82430865011e1e1838d00ae0cf40a74041825605ac01a403b8052078400c80b11242474405e82c90352104c1e1803b0312028409080c48077078401480b123a2080410a8015025249645d780328057001c0178f4d005200643618089032e015c01d924d0082030c023812702523f2402d802a808f0a7c268904480833f1c14f904e8077065c06192d6805719d403f4007805e065c0c18f4d00ae030c0148019029e4934224802b0076011c0208006808f4d144ae817c808300a402b8f4d005e065c0618019029e4934224802b00760fd40468f4d12ba06540798485178900ee04180068057030c01781970052006402b814f249a11240c1802b023206746d591eb0bae2c9a015c02f0122026400c81db1e9a015c014814f032e030c9268449007603f4369802b006f095c00a402b80ae00a40a7801903b63d340178197018649342248fb90076026404880fd0da6010414b80d7086e416401b808d0112060c0b889010f32150c01585e50c020faa015c091013224043708f4d002a00ac060895d00ca137a020c5d10bae1724147883d02b100ee046808905262af438882b107860f8c815906704b619245e4402f9e9a00a456f80ba80530324000836f0076036200cc029021a0062016c31f00ad006600a802d005200640ed8161020600bc020866d01824fdc8ea97810dda0b5c38684f303e5010600c810300d200be054845101690066023858b005e4cbc01480b1005a010400c91d508a2505421d806f2bae011479140478b1600bc8ea8451282a0022020cc3b004d00be0198029005e0804baf802d252202c492c83c5078e19dc020886300050106055834b0d8100be016801927ee000c02d800d0036) (q (ReplayFast.packedGroup 3 0x18a001c013005a00240058013000a000a000c29b0001001e14d8006800b034c00a4001801a0004922813b027a001400480e100360064a25848526de3282002c00d027a001476a8c9b0a3a008c013400d800249140068437027604f402b800f0062010c00e80050042326c00b802300c2007c44e83e710de1fe40088ca50d4a41a4186920d2131008e003806e802f00740028c9b000249140078017027a008c0098027296e0cbc361402780ae001465286a5004e0c348344027800a2f6a011c0491a460a52010d74d0092009a00ec009027a04ec00e80118a3e01ba007c0110dce147c007806e8023004409d813d003b) (ReplayFast.packedGroup 0 0x24009806f249601bc00180130002012c0128059000e2d840768fcd01ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39525 : (runProg 6 (evenMask 217) (s39525,get4 s39525 0) p39525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h70 h76 h82 h84 h86 h88 h100 h104 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,Z7160,(R u1 Z3 1)⟩,⟨Z940,(R (R Z4430 u36 36) u100 100),Z940,Z940⟩,⟨Z1808,(R Z5238 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2607 49),(R Z5800 u106 106),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3668,(R (R Z7251 u18 18) u82 82),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1261,(R (R Z4582 u36 36) u100 100),Z1261,Z1261⟩,⟨(R u40 Z2045 40),(R Z5354 u86 86),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u49 Z2920 49),Z5931,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z484,Z3874,Z7642,Z484⟩,⟨Z1398,(R (R Z4816 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2237,(R (R Z5548 u36 36) u100 100),Z2237,Z2237⟩,⟨Z3096,(R (R Z6230 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨Z703,(R Z4232 u84 84),(R Z7817 u118 118),Z703⟩,⟨Z1527,Z5134,Z1527,Z1527⟩,⟨Z2384,(R (R Z5712 u36 36) u100 100),Z2384,Z2384⟩,⟨(R u63 Z3233 63),(R (R Z6748 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,(R (R Z7183 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z4470,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1900,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1900,Z1900⟩,⟨(R Z2671 u36 36),(R Z5822 u106 106),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3722,(R (R Z7269 u18 18) u82 82),(R (R u70 Z297 70) u86 86)⟩,⟨Z1292,(R Z4624 u106 106),Z1292,Z1292⟩,⟨Z2122,(R (R (R Z5378 u36 36) u86 86) u100 100),Z2122,Z2122⟩,⟨Z2977,(R Z6024 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),Z4016,(R Z7685 u118 118),(R u79 Z555 79)⟩,⟨Z1433,(R (R Z4867 u36 36) u100 100),Z1433,Z1433⟩,⟨(R (R Z2289 u100 100) u106 106),Z5587,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3116,Z6536,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1553,(R (R Z5155 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5740,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6827 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3566,(R (R Z7215 u18 18) u82 82),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R (R Z1097 u6 6) u18 18) u24 24),Z4506,(R (R (R Z1097 u6 6) u18 18) u24 24),(R (R (R Z1097 u6 6) u18 18) u24 24)⟩,⟨Z1930,(R (R Z5296 u84 84) u106 106),Z1930,Z1930⟩,⟨(R u113 Z2744 113),(R Z5839 u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3765,(R (R Z7291 u18 18) u82 82),(R u79 Z346 79)⟩,⟨Z1326,(R Z4668 u106 106),Z1326,Z1326⟩,⟨Z2146,(R Z5406 u86 86),Z2146,Z2146⟩,⟨Z3013,(R (R Z6170 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u76 Z609 76),Z4134,Z7724,(R u76 Z609 76)⟩,⟨Z1482,Z4899,Z1482,Z1482⟩,⟨Z2343,(R (R Z5615 u36 36) u100 100),Z2343,Z2343⟩,⟨(R u127 Z3154 127),Z6611,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4320,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u88 Z1646 88),Z5178,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2518 49),(R (R Z5765 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R (R Z7045 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z139,Z3619,(R (R Z7233 u18 18) u82 82),Z139⟩,⟨Z1181,Z4550,Z1181,Z1181⟩,⟨Z2015,(R Z5327 u86 86),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z5858,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3832,Z7413,(R u65 Z434 65)⟩,⟨Z1370,Z4720,Z1370,Z1370⟩,⟨Z2204,Z5509,Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R (R Z6204 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4178,Z7756,(R u79 Z647 79)⟩,⟨Z1505,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1505,Z1505⟩,⟨Z2360,(R (R Z5664 u36 36) u100 100),Z2360,Z2360⟩,⟨Z3202,Z6675,Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4384 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1730,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1730,Z1730⟩,⟨(R u113 Z2539 113),(R (R Z5781 u36 36) u100 100),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3322,Z7118,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3452,Z7164,(R u1 Z8 1)⟩,⟨Z961,(R Z4444 u106 106),Z961,Z961⟩,⟨(R Z1814 u100 100),(R (R Z5251 u84 84) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),Z5805,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3692,(R (R (R Z7255 u18 18) u82 82) u118 118),(R u65 Z238 65)⟩,⟨Z1267,Z4592,Z1267,Z1267⟩,⟨(R u40 (R Z2052 u36 36) 40),(R Z5362 u86 86),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R u113 Z2943 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3879,Z7649,(R u76 Z496 76)⟩,⟨Z1405,(R (R Z4839 u36 36) u100 100),Z1405,Z1405⟩,⟨Z2242,Z5554,Z2242,Z2242⟩,⟨Z3101,Z6292,Z3101,Z3101⟩⟩,⟨⟨(R u70 Z708 70),(R Z4242 u84 84),Z7839,(R u70 Z708 70)⟩,⟨Z1533,(R Z5141 u106 106),Z1533,Z1533⟩,⟨Z2394,(R (R Z5716 u36 36) u100 100),Z2394,Z2394⟩,⟨(R u63 Z3242 63),(R (R Z6753 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3534,(R (R Z7187 u18 18) u82 82),(R u65 Z30 65)⟩,⟨Z1027,Z4480,Z1027,Z1027⟩,⟨Z1911,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1911,Z1911⟩,⟨(R Z2695 u84 84),Z5827,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R (R Z7279 u18 18) u82 82),(R u15 Z309 15)⟩,⟨Z1300,Z4634,Z1300,Z1300⟩,⟨(R Z2133 u106 106),(R (R Z5383 u86 86) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2986,Z6131,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z594 76),Z4028,Z7691,(R u76 Z594 76)⟩,⟨Z1447,Z4881,Z1447,Z1447⟩,⟨Z2319,Z5596,Z2319,Z2319⟩,⟨Z3120,Z6548,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4288 u86 86) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5160,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u40 Z2465 40),(R (R Z5753 u36 36) u100 100),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3261 127),Z6838,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,(R (R Z7219 u18 18) u82 82),(R u1 Z92 1)⟩,⟨Z1141,(R (R Z4516 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u40 Z1938 40),(R Z5302 u84 84),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2768,(R Z5843 u106 106),Z2768,Z2768⟩⟩,⟨⟨(R u70 Z380 70),Z3774,Z7328,(R u70 Z380 70)⟩,⟨(R Z1335 u82 82),Z4684,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2150,(R Z5412 u86 86),Z2150,Z2150⟩,⟨(R Z3017 u106 106),(R (R Z6182 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u76 Z613 76),Z4142,(R Z7730 u118 118),(R u76 Z613 76)⟩,⟨Z1492,(R (R Z5057 u84 84) u86 86),Z1492,Z1492⟩,⟨Z2348,(R Z5633 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R Z6624 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z758,Z4340,Z758,Z758⟩,⟨Z1655,Z5186,Z1655,Z1655⟩,⟨(R u113 Z2527 113),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3294 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3635,(R (R Z7237 u18 18) u82 82),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1228 88),(R (R Z4560 u36 36) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2024 u104 104),(R (R Z5333 u86 86) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2849 127),Z5862,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R Z7442 u118 118),(R u65 Z446 65)⟩,⟨Z1377,Z4732,Z1377,Z1377⟩,⟨Z2214,(R Z5514 u106 106),Z2214,Z2214⟩,⟨Z3075,(R (R Z6214 u18 18) u82 82),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z658 79),Z4188,Z7762,(R u79 Z658 79)⟩,⟨Z1509,(R Z5086 u86 86),Z1509,Z1509⟩,⟨Z2364,(R (R Z5669 u36 36) u100 100),Z2364,Z2364⟩,⟨Z3213,Z6688,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z794 79),Z4392,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1736 u36 36),(R (R Z5207 u84 84) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2543 49),(R (R Z5785 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z7128,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R (R Z7173 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),Z4454,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1873,(R Z5259 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2634 113),Z5811,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u70 Z282 70),Z3703,(R (R Z7260 u18 18) u82 82),(R u70 Z282 70)⟩,⟨Z1282,Z4604,Z1282,Z1282⟩,⟨Z2084,(R Z5369 u86 86),Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z5995,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,Z3883,(R Z7665 u118 118),Z512⟩,⟨(R Z1415 u12 12),(R (R Z4859 u36 36) u100 100),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2254,Z5560,Z2254,Z2254⟩,⟨Z3108,Z6456,Z3108,Z3108⟩⟩,⟨⟨(R u70 Z714 70),(R Z4258 u86 86),Z7847,(R u70 Z714 70)⟩,⟨Z1542,Z5147,Z1542,Z1542⟩,⟨(R Z2399 u106 106),(R Z5725 u106 106),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3249 127),(R (R Z6758 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R (R Z7193 u18 18) u82 82),Z35⟩,⟨Z1064,(R Z4488 u106 106),Z1064,Z1064⟩,⟨Z1920,(R Z5282 u84 84),Z1920,Z1920⟩,⟨(R (R Z2699 u84 84) u100 100),Z5831,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3746,(R (R Z7283 u18 18) u82 82),(R u79 Z328 79)⟩,⟨(R Z1310 u18 18),Z4646,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2138,(R Z5394 u86 86),Z2138,Z2138⟩,⟨Z2992,Z6147,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z601 76),Z4038,(R Z7695 u118 118),(R u76 Z601 76)⟩,⟨Z1464,(R Z4885 u106 106),Z1464,Z1464⟩,⟨Z2329,(R Z5601 u106 106),Z2329,Z2329⟩,⟨Z3124,Z6559,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z744 79),(R Z4298 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5168,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2493,(R (R Z5757 u36 36) u100 100),Z2493,Z2493⟩,⟨(R u63 Z3266 63),Z6873,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,(R (R Z7224 u18 18) u82 82),(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),Z4524,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u70 Z1959 70),(R Z5309 u84 84),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2776,(R Z5848 u106 106),Z2776,Z2776⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3800,Z7342,(R u88 (R u70 Z391 70) 88)⟩,⟨(R Z1339 u82 82),Z4698,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2154,(R Z5417 u86 86),Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R (R Z6190 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z617 76),Z4158,Z7737,(R u76 Z617 76)⟩,⟨Z1496,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1496,Z1496⟩,⟨Z2352,Z5638,Z2352,Z2352⟩,⟨Z3187,Z6659,Z3187,Z3187⟩⟩,⟨⟨(R u15 Z766 15),Z4356,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),Z7062,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3642,(R (R Z7242 u18 18) u82 82),(R u76 Z178 76)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4566 u36 36) u100 100),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2029,(R Z5340 u86 86),Z2029,Z2029⟩,⟨Z2859,Z5869,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z452 65),Z3859,(R Z7586 u118 118),(R u65 Z452 65)⟩,⟨Z1388,(R (R Z4768 u84 84) u86 86),Z1388,Z1388⟩,⟨Z2223,Z5533,Z2223,Z2223⟩,⟨Z3086,(R (R Z6219 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨Z671,(R Z4202 u84 84),Z7783,Z671⟩,⟨Z1513,Z5115,Z1513,Z1513⟩,⟨Z2368,(R Z5692 u106 106),Z2368,Z2368⟩,⟨Z3222,Z6700,Z3222,Z3222⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4404,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1761 u100 100),(R Z5223 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2549 49),(R Z5789 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7133,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R (R Z7178 u18 18) u82 82),(R u65 Z22 65)⟩,⟨Z978,Z4462,Z978,Z978⟩,⟨Z1894,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1894,Z1894⟩,⟨Z2647,(R Z5817 u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u70 Z291 70),Z3715,(R (R Z7264 u18 18) u82 82),(R u70 Z291 70)⟩,⟨Z1287,Z4612,Z1287,Z1287⟩,⟨Z2104,(R (R (R Z5374 u36 36) u86 86) u100 100),Z2104,Z2104⟩,⟨Z2961,Z6008,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4006,Z7677,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1426 76),(R (R Z4863 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2274,(R Z5568 u106 106),Z2274,Z2274⟩,⟨Z3112,Z6495,Z3112,Z3112⟩⟩,⟨⟨Z720,(R Z4266 u86 86),Z720,Z720⟩,⟨Z1549,(R (R Z5151 u36 36) u100 100),Z1549,Z1549⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5734 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R Z6762 u18 18) u82 82) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3559,(R (R Z7198 u18 18) u82 82),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1072 u86 86),Z4498,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1925 40),(R Z5289 u84 84),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2719 49),Z5835,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3760,(R (R Z7287 u18 18) u82 82),(R u79 Z340 79)⟩,⟨Z1318,(R Z4656 u106 106),Z1318,Z1318⟩,⟨Z2142,(R (R Z5399 u86 86) u106 106),Z2142,Z2142⟩,⟨Z3004,Z6155,Z3004,Z3004⟩⟩,⟨⟨(R u76 Z605 76),(R Z4124 u84 84),Z7711,(R u76 Z605 76)⟩,⟨Z1478,Z4892,Z1478,Z1478⟩,⟨Z2339,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z6587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4306 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1629,(R Z5173 u106 106),Z1629,Z1629⟩,⟨Z2503,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2503,Z2503⟩,⟨(R u63 Z3270 63),(R (R Z7041 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R (R Z7228 u18 18) u82 82),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),Z4538,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1978 40),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2815 63),Z5853,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3814,Z7361,(R u1 Z414 1)⟩,⟨Z1356,Z4710,Z1356,Z1356⟩,⟨Z2162,(R (R Z5464 u36 36) u100 100),Z2162,Z2162⟩,⟨(R u127 Z3051 127),(R (R Z6196 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4170,Z7745,(R u15 Z622 15)⟩,⟨Z1501,(R Z5071 u84 84),Z1501,Z1501⟩,⟨Z2356,Z5659,Z2356,Z2356⟩,⟨Z3197,(R Z6668 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z786 79),Z4372,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5197 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z5777 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z7114,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),Z3651,(R (R (R Z7246 u18 18) u82 82) u118 118),(R Z218 u6 6)⟩,⟨Z1236,(R (R Z4574 u36 36) u100 100),Z1236,Z1236⟩,⟨(R u40 Z2038 40),(R Z5348 u86 86),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u88 Z2892 88),Z5875,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z480 u12 12),Z3864,Z7633,(R Z480 u12 12)⟩,⟨Z1393,(R (R Z4777 u84 84) u106 106),Z1393,Z1393⟩,⟨Z2230,(R (R (R Z5544 u36 36) u100 100) u106 106),Z2230,Z2230⟩,⟨Z3092,(R (R Z6224 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨(R Z695 u6 6),(R (R (R Z4214 u36 36) u84 84) u100 100),Z7807,(R Z695 u6 6)⟩,⟨Z1517,(R Z5120 u106 106),Z1517,Z1517⟩,⟨Z2377,(R (R Z5708 u36 36) u100 100),Z2377,Z2377⟩,⟨(R Z3227 u118 118),Z6736,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z922,Z4418,Z922,Z922⟩,⟨(R Z1786 u36 36),(R Z5232 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z5796 u106 106),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,(R Z7161 u118 118),(R u1 Z4 1)⟩,⟨Z941,(R (R Z4432 u36 36) u100 100),Z941,Z941⟩,⟨Z1809,(R Z5245 u84 84),Z1809,Z1809⟩,⟨(R u49 Z2610 49),(R Z5801 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R (R Z7252 u18 18) u82 82),(R u65 Z232 65)⟩,⟨Z1262,(R (R Z4584 u36 36) u100 100),Z1262,Z1262⟩,⟨(R u40 Z2046 40),(R (R Z5356 u86 86) u106 106),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u49 Z2921 49),Z5943,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3875,Z7644,(R Z485 u12 12)⟩,⟨Z1399,(R Z4819 u106 106),Z1399,Z1399⟩,⟨Z2238,(R (R Z5549 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3097,(R (R Z6231 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u70 Z705 70),(R Z4234 u84 84),Z7833,(R u70 Z705 70)⟩,⟨Z1529,Z5136,Z1529,Z1529⟩,⟨Z2388,(R (R Z5713 u36 36) u100 100),Z2388,Z2388⟩,⟨(R u63 Z3235 63),(R (R Z6749 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R (R Z7184 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R Z995 u24 24),(R (R Z4474 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1901,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1901,Z1901⟩,⟨Z2678,Z5824,Z2678,Z2678⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3726,(R (R (R Z7270 u18 18) u82 82) u118 118),(R (R u70 Z298 70) u86 86)⟩,⟨Z1294,Z4628,Z1294,Z1294⟩,⟨Z2125,(R (R (R Z5379 u36 36) u86 86) u100 100),Z2125,Z2125⟩,⟨Z2978,(R (R Z6102 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z556 79),Z4018,Z7686,(R u79 Z556 79)⟩,⟨(R u76 Z1436 76),(R Z4869 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2295,Z5589,Z2295,Z2295⟩,⟨Z3117,Z6539,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z731 15),(R Z4278 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5156 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5743,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z6828,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R (R Z7216 u18 18) u82 82),(R u65 Z70 65)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4510,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z1932,(R (R Z5297 u84 84) u106 106),Z1932,Z1932⟩,⟨(R u113 Z2745 113),(R Z5840 u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z349,Z3767,(R (R (R Z7292 u18 18) u82 82) u118 118),Z349⟩,⟨Z1327,(R Z4672 u106 106),Z1327,Z1327⟩,⟨Z2147,(R Z5408 u86 86),Z2147,Z2147⟩,⟨(R Z3014 u106 106),(R (R Z6172 u18 18) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 Z610 76),Z4136,Z7726,(R u76 Z610 76)⟩,⟨Z1483,Z4900,Z1483,Z1483⟩,⟨Z2344,Z5619,Z2344,Z2344⟩,⟨(R u127 Z3162 127),Z6616,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4330 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u88 Z1647 88),Z5179,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2524 49),(R (R Z5766 u36 36) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3291 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z141,Z3620,(R (R Z7234 u18 18) u82 82),Z141⟩,⟨(R u88 Z1216 88),(R (R Z4554 u36 36) u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2016,(R Z5328 u86 86),Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z5859,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,Z7417,(R u65 Z437 65)⟩,⟨Z1371,Z4724,Z1371,Z1371⟩,⟨Z2210,Z5510,Z2210,Z2210⟩,⟨(R u127 Z3063 127),(R (R Z6210 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4180,Z7758,(R u79 Z648 79)⟩,⟨Z1506,(R (R Z5081 u86 86) u106 106),Z1506,Z1506⟩,⟨Z2361,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2361,Z2361⟩,⟨Z3203,Z6679,Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4386,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1733 u36 36),(R (R Z5204 u84 84) u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2540 113),(R (R Z5782 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3323,Z7123,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,Z7166,(R u1 Z9 1)⟩,⟨Z962,Z4448,Z962,Z962⟩,⟨(R Z1815 u100 100),(R Z5255 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),Z5806,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3696,(R (R Z7256 u18 18) u82 82),(R u65 Z239 65)⟩,⟨Z1273,(R Z4594 u106 106),Z1273,Z1273⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u113 Z2946 113),(R (R Z5964 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z497 76),Z3880,(R Z7650 u118 118),(R u76 Z497 76)⟩,⟨Z1407,(R Z4842 u106 106),Z1407,Z1407⟩,⟨Z2243,Z5555,Z2243,Z2243⟩,⟨Z3105,Z6328,Z3105,Z3105⟩⟩,⟨⟨(R u70 Z711 70),(R Z4246 u84 84),Z7841,(R u70 Z711 70)⟩,⟨Z1536,Z5143,Z1536,Z1536⟩,⟨(R Z2395 u106 106),(R Z5718 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3244 63),(R (R Z6754 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R (R Z7190 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z1048,Z4482,Z1048,Z1048⟩,⟨Z1912,(R Z5277 u84 84),Z1912,Z1912⟩,⟨(R (R Z2696 u84 84) u100 100),Z5828,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z315 15),Z3737,(R (R Z7280 u18 18) u82 82),(R u15 Z315 15)⟩,⟨Z1301,Z4636,Z1301,Z1301⟩,⟨(R Z2134 u106 106),(R Z5386 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2987,Z6132,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z595 76),Z4032,Z7692,(R u76 Z595 76)⟩,⟨Z1452,Z4882,Z1452,Z1452⟩,⟨Z2326,Z5597,Z2326,Z2326⟩,⟨Z3121,Z6551,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z741 15),(R Z4292 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5161,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u40 Z2469 40),(R (R (R Z5754 u36 36) u100 100) u106 106),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3263 127),Z6842,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3587,(R (R Z7221 u18 18) u82 82),(R u1 Z103 1)⟩,⟨Z1142,Z4518,Z1142,Z1142⟩,⟨Z1941,(R Z5303 u84 84),Z1941,Z1941⟩,⟨Z2769,(R Z5844 u106 106),Z2769,Z2769⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3793,Z7332,(R u88 (R u70 Z382 70) 88)⟩,⟨(R Z1336 u82 82),Z4692,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2151,(R Z5413 u86 86),Z2151,Z2151⟩,⟨Z3018,(R (R Z6184 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z614 76),Z4146,Z7731,(R u76 Z614 76)⟩,⟨Z1493,(R Z5059 u84 84),Z1493,Z1493⟩,⟨Z2349,(R Z5634 u106 106),Z2349,Z2349⟩,⟨(R u127 Z3166 127),Z6628,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4344 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1659,Z5187,Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3637,(R (R Z7238 u18 18) u82 82),(R (R Z166 u12 12) u36 36)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5334 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2850 127),Z5863,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,Z7478,(R u65 Z447 65)⟩,⟨Z1381,Z4757,Z1381,Z1381⟩,⟨Z2217,(R (R Z5522 u36 36) u100 100),Z2217,Z2217⟩,⟨Z3079,(R (R Z6215 u18 18) u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4190 u84 84) u86 86),(R Z7764 u118 118),(R u79 Z659 79)⟩,⟨Z1510,(R Z5087 u86 86),Z1510,Z1510⟩,⟨Z2365,(R (R Z5670 u36 36) u100 100),Z2365,Z2365⟩,⟨Z3215,Z6691,Z3215,Z3215⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4396 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1737,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1737,Z1737⟩,⟨(R u49 Z2544 49),(R (R Z5786 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,Z7129,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R (R Z7175 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),Z4456,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1885,(R (R Z5261 u84 84) u106 106),Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z5813,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3704,(R (R Z7261 u18 18) u82 82),(R u70 Z284 70)⟩,⟨Z1283,Z4606,Z1283,Z1283⟩,⟨Z2086,(R Z5371 u86 86),Z2086,Z2086⟩,⟨(R u113 Z2955 113),Z5999,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3885,Z7674,(R u15 Z531 15)⟩,⟨(R Z1418 u12 12),(R (R Z4860 u36 36) u100 100),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2263 u36 36),Z5561,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3109,Z6460,Z3109,Z3109⟩⟩,⟨⟨(R u70 Z715 70),(R Z4260 u86 86),(R Z7851 u118 118),(R u70 Z715 70)⟩,⟨Z1545,(R (R Z5148 u36 36) u100 100),Z1545,Z1545⟩,⟨(R Z2400 u106 106),Z5726,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3250 127),(R (R Z6759 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R (R Z7194 u18 18) u82 82),(R u1 Z37 1)⟩,⟨Z1065,Z4492,Z1065,Z1065⟩,⟨Z1922,(R Z5283 u84 84),Z1922,Z1922⟩,⟨Z2700,Z5832,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z331 79),Z3756,(R (R Z7284 u18 18) u82 82),(R u79 Z331 79)⟩,⟨(R Z1314 u18 18),Z4648,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2139,(R Z5396 u86 86),Z2139,Z2139⟩,⟨Z2995,Z6148,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z602 76),Z4040,Z7696,(R u76 Z602 76)⟩,⟨Z1465,(R Z4886 u106 106),Z1465,Z1465⟩,⟨Z2330,Z5606,Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R Z6563 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4300 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1606,Z5169,Z1606,Z1606⟩,⟨Z2496,(R (R Z5758 u36 36) u100 100),Z2496,Z2496⟩,⟨(R u63 Z3267 63),(R (R Z7037 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R (R (R Z7225 u18 18) u82 82) u118 118),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R Z4526 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u70 Z1968 70),(R Z5310 u84 84),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2778,(R Z5849 u106 106),Z2778,Z2778⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3810,(R Z7351 u118 118),(R u88 (R u70 Z393 70) 88)⟩,⟨(R Z1340 u82 82),Z4700,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2155,(R (R Z5421 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u127 Z3045 127),(R (R Z6192 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,Z4160,Z7740,Z618⟩,⟨Z1497,(R Z5064 u84 84),Z1497,Z1497⟩,⟨Z2353,Z5640,Z2353,Z2353⟩,⟨Z3194,Z6660,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z767 15),Z4360,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5194 u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z5774 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),Z7067,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3644,(R (R Z7243 u18 18) u82 82),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4568 u36 36) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z2032 40),(R Z5341 u86 86),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u40 Z2865 40),Z5870,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z455,Z3860,Z7601,Z455⟩,⟨Z1389,(R Z4769 u84 84),Z1389,Z1389⟩,⟨Z2224,Z5541,Z2224,Z2224⟩,⟨Z3087,(R (R Z6220 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨(R Z692 u6 6),(R Z4204 u84 84),Z7786,(R Z692 u6 6)⟩,⟨Z1514,Z5116,Z1514,Z1514⟩,⟨Z2369,Z5693,Z2369,Z2369⟩,⟨(R Z3224 u118 118),(R Z6703 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4406,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5224 u84 84),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2569 113),Z5792,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3353,Z7136,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R (R Z7179 u18 18) u82 82),(R u65 Z23 65)⟩,⟨Z979,Z4464,Z979,Z979⟩,⟨Z1896,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1896,Z1896⟩,⟨Z2665,(R Z5818 u106 106),Z2665,Z2665⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3716,(R (R Z7266 u18 18) u82 82),(R (R u70 Z294 70) u86 86)⟩,⟨Z1288,Z4618,Z1288,Z1288⟩,⟨Z2107,(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),Z2107,Z2107⟩,⟨Z2965,Z6015,Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4008,Z7682,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1427,(R (R Z4864 u36 36) u100 100),Z1427,Z1427⟩,⟨(R u76 Z2275 76),(R Z5571 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3113,Z6511,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z726 15),(R Z4268 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1550 u86 86),(R (R Z5152 u36 36) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z6763 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,(R (R Z7199 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R Z1074 u86 86),Z4500,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1926 40),(R Z5291 u84 84),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2738 113),Z5836,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3762,(R (R (R Z7288 u18 18) u82 82) u118 118),(R u79 Z341 79)⟩,⟨Z1320,(R Z4658 u106 106),Z1320,Z1320⟩,⟨Z2143,(R (R Z5401 u86 86) u106 106),Z2143,Z2143⟩,⟨Z3006,Z6159,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z606 76),(R Z4126 u86 86),Z7718,(R u76 Z606 76)⟩,⟨Z1479,Z4893,Z1479,Z1479⟩,⟨Z2340,(R (R Z5611 u36 36) u100 100),Z2340,Z2340⟩,⟨(R u127 Z3151 127),(R Z6595 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4310 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),(R Z5174 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2504 u104 104),(R (R Z5762 u36 36) u100 100),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3271 63),(R (R Z7042 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R (R Z7229 u18 18) u82 82),(R u65 Z128 65)⟩,⟨(R u88 Z1165 88),Z4540,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z1980 40),(R (R Z5320 u86 86) u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z2826 63),Z5854,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,Z7387,(R u1 Z415 1)⟩,⟨Z1364,Z4712,Z1364,Z1364⟩,⟨Z2189,(R (R (R Z5466 u36 36) u100 100) u106 106),Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R (R Z6200 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4172,Z7747,(R u15 Z634 15)⟩,⟨Z1502,(R Z5072 u84 84),Z1502,Z1502⟩,⟨Z2357,Z5661,Z2357,Z2357⟩,⟨Z3198,Z6669,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z787 79),Z4374,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z5778 u36 36) u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z7115,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3661,(R (R Z7247 u18 18) u82 82),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1257,(R (R Z4576 u36 36) u100 100),Z1257,Z1257⟩,⟨(R u40 Z2039 40),(R Z5350 u86 86),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u88 Z2903 88),(R (R Z5886 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z481 u12 12),Z3866,Z7638,(R Z481 u12 12)⟩,⟨Z1394,(R Z4783 u84 84),Z1394,Z1394⟩,⟨Z2231,(R (R Z5545 u36 36) u100 100),Z2231,Z2231⟩,⟨Z3093,(R (R (R Z6226 u18 18) u82 82) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z696 u6 6),(R (R (R Z4216 u36 36) u84 84) u100 100),(R Z7813 u118 118),(R Z696 u6 6)⟩,⟨Z1518,Z5125,Z1518,Z1518⟩,⟨Z2378,(R (R Z5709 u36 36) u100 100),Z2378,Z2378⟩,⟨(R Z3228 u118 118),Z6738,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z924,Z4420,Z924,Z924⟩,⟨(R Z1787 u36 36),(R Z5234 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,(R Z5797 u106 106),Z2594,Z2594⟩,⟨Z3366,Z7151,Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,Z7162,(R u1 Z5 1)⟩,⟨Z943,Z4436,Z943,Z943⟩,⟨(R Z1812 u100 100),(R Z5246 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),Z5802,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3690,(R (R Z7253 u18 18) u82 82),(R u65 Z233 65)⟩,⟨Z1264,(R (R Z4588 u36 36) u100 100),Z1264,Z1264⟩,⟨(R u40 Z2050 40),(R Z5359 u86 86),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2932 49),(R Z5947 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3876,Z7646,(R u76 Z486 76)⟩,⟨Z1401,(R (R Z4828 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2240,(R (R Z5550 u36 36) u100 100),Z2240,Z2240⟩,⟨Z3099,(R (R Z6232 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u70 Z706 70),(R Z4238 u84 84),Z7836,(R u70 Z706 70)⟩,⟨Z1530,Z5137,Z1530,Z1530⟩,⟨Z2389,(R (R Z5714 u36 36) u100 100),Z2389,Z2389⟩,⟨(R u63 Z3237 63),(R (R Z6751 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,(R (R Z7185 u18 18) u82 82),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4476 u36 36) u100 100),Z1023,Z1023⟩,⟨Z1905,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1905,Z1905⟩,⟨Z2684,Z5825,Z2684,Z2684⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3729,(R (R Z7271 u18 18) u82 82),(R (R u70 Z299 70) u86 86)⟩,⟨Z1295,Z4630,Z1295,Z1295⟩,⟨(R Z2130 u106 106),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2981,(R (R Z6103 u18 18) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z557 79),Z4020,(R Z7687 u118 118),(R u79 Z557 79)⟩,⟨(R u76 Z1439 76),Z4875,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2300,(R Z5591 u106 106),Z2300,Z2300⟩,⟨Z3118,Z6540,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z732 15),(R Z4280 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5158 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5747,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z6836,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R (R Z7217 u18 18) u82 82),Z88⟩,⟨(R (R (R Z1102 u6 6) u18 18) u24 24),Z4512,(R (R (R Z1102 u6 6) u18 18) u24 24),(R (R (R Z1102 u6 6) u18 18) u24 24)⟩,⟨(R u40 Z1935 40),(R Z5298 u84 84),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2750 u118 118),(R Z5841 u106 106),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z353,Z3771,Z7296,Z353⟩,⟨Z1330,Z4676,Z1330,Z1330⟩,⟨Z2148,(R Z5410 u86 86),Z2148,Z2148⟩,⟨(R Z3015 u106 106),(R (R Z6174 u18 18) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z611 76),Z4138,Z7727,(R u76 Z611 76)⟩,⟨Z1490,Z4901,Z1490,Z1490⟩,⟨Z2345,Z5623,Z2345,Z2345⟩,⟨(R u127 Z3163 127),Z6619,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4332 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u88 Z1649 88),Z5180,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2525 113),(R (R Z5767 u36 36) u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R (R Z7048 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3632,(R (R Z7235 u18 18) u82 82),(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1217 88),(R (R Z4556 u36 36) u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2019,(R Z5329 u86 86),Z2019,Z2019⟩,⟨(R u127 Z2846 127),Z5860,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3845,Z7422,(R u65 Z440 65)⟩,⟨Z1375,Z4726,Z1375,Z1375⟩,⟨Z2211,(R (R Z5511 u36 36) u100 100),Z2211,Z2211⟩,⟨Z3068,(R (R Z6211 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),Z4184,Z7759,(R u79 Z656 79)⟩,⟨Z1507,(R Z5083 u86 86),Z1507,Z1507⟩,⟨Z2362,(R (R Z5667 u36 36) u100 100),Z2362,Z2362⟩,⟨Z3209,(R Z6683 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z792 79),Z4388,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1734 u36 36),(R (R Z5205 u84 84) u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2541,(R (R Z5783 u36 36) u100 100),Z2541,Z2541⟩,⟨Z3324,(R Z7126 u118 118),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3458,Z7169,(R u1 Z10 1)⟩,⟨Z963,Z4450,Z963,Z963⟩,⟨Z1817,(R Z5257 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z5807,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3697,(R (R Z7257 u18 18) u82 82),(R u70 Z275 70)⟩,⟨Z1274,(R Z4596 u106 106),Z1274,Z1274⟩,⟨(R u40 (R Z2056 u36 36) 40),(R (R Z5366 u86 86) u106 106),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R u113 Z2947 113),Z5980,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3881,Z7651,(R u76 Z499 76)⟩,⟨Z1409,(R (R Z4849 u36 36) u100 100),Z1409,Z1409⟩,⟨Z2245,Z5558,Z2245,Z2245⟩,⟨Z3106,Z6428,Z3106,Z3106⟩⟩,⟨⟨(R u70 Z712 70),(R Z4250 u84 84),(R Z7842 u118 118),(R u70 Z712 70)⟩,⟨Z1538,Z5144,Z1538,Z1538⟩,⟨(R Z2396 u106 106),Z5719,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z6755 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3538,(R (R Z7191 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z1049,Z4484,Z1049,Z1049⟩,⟨Z1918,(R (R Z5278 u84 84) u106 106),Z1918,Z1918⟩,⟨(R (R Z2697 u84 84) u100 100),Z5829,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z318 15),Z3739,(R (R (R Z7281 u18 18) u82 82) u118 118),(R u15 Z318 15)⟩,⟨Z1304,Z4638,Z1304,Z1304⟩,⟨Z2135,(R Z5388 u86 86),Z2135,Z2135⟩,⟨Z2989,Z6135,Z2989,Z2989⟩⟩,⟨⟨(R u76 Z599 76),Z4034,Z7693,(R u76 Z599 76)⟩,⟨Z1454,(R Z4883 u106 106),Z1454,Z1454⟩,⟨Z2327,(R (R Z5598 u36 36) u100 100),Z2327,Z2327⟩,⟨Z3122,Z6552,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z742 79),(R Z4294 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5165 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2477,(R (R Z5755 u36 36) u100 100),Z2477,Z2477⟩,⟨Z3264,Z6847,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R (R Z7222 u18 18) u82 82),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),Z4520,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1955,(R Z5307 u84 84),Z1955,Z1955⟩,⟨Z2773,(R Z5846 u106 106),Z2773,Z2773⟩⟩,⟨⟨(R u88 Z385 88),Z3794,Z7333,(R u88 Z385 88)⟩,⟨Z1337,Z4694,Z1337,Z1337⟩,⟨Z2152,(R Z5414 u86 86),Z2152,Z2152⟩,⟨(R u63 Z3024 63),(R (R Z6186 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4150 u36 36) u100 100),(R Z7732 u118 118),(R u76 Z615 76)⟩,⟨Z1494,(R Z5060 u84 84),Z1494,Z1494⟩,⟨Z2350,(R Z5636 u106 106),Z2350,Z2350⟩,⟨Z3175,Z6655,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z761 15),Z4348,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5188,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3296 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3639,(R (R Z7239 u18 18) u82 82),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),(R Z5336 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2852 127),Z5864,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,Z7485,(R u65 Z449 65)⟩,⟨Z1382,(R (R Z4758 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2218,Z5531,Z2218,Z2218⟩,⟨Z3084,(R (R Z6216 u18 18) u82 82),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z660 79),(R Z4198 u84 84),Z7765,(R u79 Z660 79)⟩,⟨Z1511,(R (R Z5092 u36 36) u100 100),Z1511,Z1511⟩,⟨Z2366,(R (R Z5671 u36 36) u100 100),Z2366,Z2366⟩,⟨Z3216,(R Z6695 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4400,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5221 u84 84),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2546 49),(R (R Z5787 u36 36) u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z7131,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R (R Z7176 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z4458,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1891,(R Z5266 u84 84),Z1891,Z1891⟩,⟨(R u113 Z2636 113),Z5814,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u70 Z286 70),Z3707,(R (R Z7262 u18 18) u82 82),(R u70 Z286 70)⟩,⟨Z1285,Z4608,Z1285,Z1285⟩,⟨Z2089,(R Z5372 u86 86),Z2089,Z2089⟩,⟨(R u113 Z2956 113),Z6000,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3978,Z7675,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1421,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1421,Z1421⟩,⟨(R (R Z2264 u12 12) u36 36),Z5562,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3110,Z6472,Z3110,Z3110⟩⟩,⟨⟨Z716,(R Z4262 u86 86),(R Z7852 u118 118),Z716⟩,⟨(R Z1547 u86 86),(R (R Z5149 u36 36) u100 100),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2401,Z5730,Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R (R Z6760 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R (R Z7196 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),Z4494,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1923,(R Z5284 u84 84),Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z5833,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3758,(R (R (R Z7285 u18 18) u82 82) u118 118),(R u79 Z334 79)⟩,⟨Z1315,(R Z4652 u106 106),Z1315,Z1315⟩,⟨Z2140,(R (R Z5397 u86 86) u106 106),Z2140,Z2140⟩,⟨Z2998,Z6151,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z603 76),Z4048,Z7702,(R u76 Z603 76)⟩,⟨Z1470,(R Z4887 u106 106),Z1470,Z1470⟩,⟨Z2331,(R (R Z5608 u36 36) u100 100),Z2331,Z2331⟩,⟨(R u63 Z3128 63),Z6568,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4302 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1627 u24 24),Z5170,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2501 u104 104),(R (R Z5759 u36 36) u100 100),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3268 63),(R (R Z7038 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R (R Z7226 u18 18) u82 82),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R Z4528 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5312 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2806,(R Z5851 u106 106),Z2806,Z2806⟩⟩,⟨⟨(R u88 Z396 88),Z3811,Z7352,(R u88 Z396 88)⟩,⟨Z1341,Z4706,Z1341,Z1341⟩,⟨Z2156,Z5431,Z2156,Z2156⟩,⟨(R u127 Z3049 127),(R (R Z6194 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4162 u106 106),Z7742,(R u15 Z619 15)⟩,⟨Z1499,(R (R Z5066 u84 84) u106 106),Z1499,Z1499⟩,⟨Z2354,(R (R Z5653 u36 36) u100 100),Z2354,Z2354⟩,⟨Z3195,Z6663,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z768 15),Z4368,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5195 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z5775 u36 36) u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),Z7108,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z194,Z3645,(R (R Z7244 u18 18) u82 82),Z194⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4570 u36 36) u100 100),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u40 Z2033 40),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u40 Z2871 40),Z5871,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z459,Z3861,(R Z7628 u118 118),Z459⟩,⟨Z1390,(R Z4772 u84 84),Z1390,Z1390⟩,⟨Z2225,(R (R Z5542 u36 36) u100 100),Z2225,Z2225⟩,⟨Z3088,(R (R Z6222 u18 18) u82 82),Z3088,Z3088⟩⟩,⟨⟨(R Z693 u6 6),(R Z4206 u84 84),Z7793,(R Z693 u6 6)⟩,⟨Z1515,(R (R Z5117 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2374,Z5698,Z2374,Z2374⟩,⟨(R Z3225 u118 118),(R Z6712 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4410,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1763 u106 106),(R (R (R Z5225 u36 36) u84 84) u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2570 113),Z5794,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3355,Z7139,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R (R Z7180 u18 18) u82 82),(R u65 Z24 65)⟩,⟨Z980,Z4466,Z980,Z980⟩,⟨Z1897,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1897,Z1897⟩,⟨(R Z2668 u36 36),(R Z5819 u106 106),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u70 Z295 70),Z3718,(R (R Z7267 u18 18) u82 82),(R u70 Z295 70)⟩,⟨Z1289,Z4620,Z1289,Z1289⟩,⟨Z2108,(R (R (R Z5376 u36 36) u86 86) u100 100),Z2108,Z2108⟩,⟨Z2966,Z6016,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4010 u36 36) u100 100),(R Z7683 u118 118),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),(R (R Z4865 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2278 76),Z5572,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3114,Z6512,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z727 15),(R Z4270 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1551 u86 86),(R (R Z5153 u36 36) u100 100),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5738,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),Z6818,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,(R (R (R Z7200 u18 18) u82 82) u118 118),(R u65 Z65 65)⟩,⟨Z1075,Z4502,Z1075,Z1075⟩,⟨(R u40 Z1927 40),(R (R Z5293 u84 84) u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2739 113),Z5837,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3763,(R (R Z7289 u18 18) u82 82),(R u79 Z343 79)⟩,⟨Z1321,(R Z4660 u106 106),Z1321,Z1321⟩,⟨Z2144,(R (R Z5402 u86 86) u106 106),Z2144,Z2144⟩,⟨Z3009,(R Z6163 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z607 76),(R Z4128 u86 86),Z7722,(R u76 Z607 76)⟩,⟨Z1480,Z4894,Z1480,Z1480⟩,⟨Z2341,(R (R Z5613 u36 36) u100 100),Z2341,Z2341⟩,⟨(R u127 Z3152 127),Z6600,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4312 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1631 u24 24),(R Z5176 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2505 u104 104),(R (R Z5763 u36 36) u100 100),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3272 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R (R Z7230 u18 18) u82 82),(R u65 Z129 65)⟩,⟨Z1171,Z4542,Z1171,Z1171⟩,⟨(R u40 Z1983 40),(R Z5323 u86 86),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2834 127),Z5855,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3823,Z7394,(R u1 Z420 1)⟩,⟨Z1366,Z4716,Z1366,Z1366⟩,⟨Z2191,(R (R Z5469 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u127 Z3057 127),(R (R Z6202 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4174,Z7754,(R u79 Z645 79)⟩,⟨Z1503,(R Z5075 u86 86),Z1503,Z1503⟩,⟨Z2358,Z5662,Z2358,Z2358⟩,⟨Z3200,Z6670,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z788 79),Z4378,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1712,(R (R Z5199 u84 84) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2537 113),(R (R Z5779 u36 36) u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R Z7116 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3663,(R (R Z7248 u18 18) u82 82),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1259,(R (R Z4578 u36 36) u100 100),Z1259,Z1259⟩,⟨(R u40 Z2040 40),(R Z5352 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z5887 u18 18) u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z482 u12 12),Z3868,Z7640,(R Z482 u12 12)⟩,⟨Z1395,(R (R (R Z4789 u36 36) u86 86) u100 100),Z1395,Z1395⟩,⟨Z2235,(R (R Z5546 u36 36) u100 100),Z2235,Z2235⟩,⟨Z3094,(R (R (R Z6227 u18 18) u82 82) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R Z697 u6 6),(R Z4222 u84 84),Z7814,(R Z697 u6 6)⟩,⟨Z1519,Z5127,Z1519,Z1519⟩,⟨Z2382,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2382,Z2382⟩,⟨(R Z3229 u118 118),Z6742,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z936,Z4422,Z936,Z936⟩,⟨(R Z1788 u36 36),(R Z5236 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2597 49),(R Z5798 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,Z7158,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3451,Z7163,(R u1 Z7 1)⟩,⟨Z960,Z4440,Z960,Z960⟩,⟨(R Z1813 u100 100),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),Z5804,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3691,(R (R Z7254 u18 18) u82 82),(R u65 Z237 65)⟩,⟨Z1265,Z4590,Z1265,Z1265⟩,⟨(R u40 (R Z2051 u36 36) 40),(R Z5361 u86 86),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R u113 Z2940 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z488 76),Z3878,Z7648,(R u76 Z488 76)⟩,⟨Z1403,(R Z4831 u106 106),Z1403,Z1403⟩,⟨Z2241,(R Z5552 u106 106),Z2241,Z2241⟩,⟨Z3100,Z6272,Z3100,Z3100⟩⟩,⟨⟨Z707,(R Z4240 u84 84),(R Z7838 u118 118),Z707⟩,⟨Z1532,(R (R Z5138 u36 36) u100 100),Z1532,Z1532⟩,⟨Z2390,(R (R Z5715 u36 36) u100 100),Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R (R Z6752 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R (R (R Z7186 u18 18) u82 82) u118 118),(R u65 Z29 65)⟩,⟨Z1025,Z4478,Z1025,Z1025⟩,⟨Z1906,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1906,Z1906⟩,⟨(R Z2694 u100 100),Z5826,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,(R (R Z7278 u18 18) u82 82),(R u15 Z308 15)⟩,⟨Z1298,Z4632,Z1298,Z1298⟩,⟨(R Z2131 u106 106),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2984,(R (R Z6104 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z593 76),(R Z4024 u106 106),Z7689,(R u76 Z593 76)⟩,⟨(R Z1442 u84 84),(R Z4876 u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2318,Z5595,Z2318,Z2318⟩,⟨Z3119,Z6547,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z734 15),(R Z4282 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5159,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z5749,Z2454,Z2454⟩,⟨(R u127 Z3260 127),(R Z6837 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R (R Z7218 u18 18) u82 82),(R u1 Z91 1)⟩,⟨Z1129,(R (R Z4514 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u40 Z1936 40),(R Z5299 u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2767,(R Z5842 u106 106),Z2767,Z2767⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3773,Z7321,(R (R Z374 u6 6) u24 24)⟩,⟨Z1333,Z4680,Z1333,Z1333⟩,⟨Z2149,(R Z5411 u86 86),Z2149,Z2149⟩,⟨(R Z3016 u106 106),(R (R Z6176 u18 18) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 Z612 76),Z4140,Z7729,(R u76 Z612 76)⟩,⟨Z1491,Z4902,Z1491,Z1491⟩,⟨Z2347,Z5626,Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R Z6623 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4336,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u88 Z1650 88),Z5183,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2526 113),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3293 127),(R (R Z7049 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3633,(R (R (R Z7236 u18 18) u82 82) u118 118),(R Z164 u36 36)⟩,⟨(R u88 Z1218 88),(R (R Z4558 u36 36) u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2022,(R (R (R Z5330 u36 36) u86 86) u100 100),Z2022,Z2022⟩,⟨(R u127 Z2847 127),Z5861,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z7440,(R u65 Z441 65)⟩,⟨Z1376,Z4728,Z1376,Z1376⟩,⟨Z2212,Z5512,Z2212,Z2212⟩,⟨Z3071,(R (R Z6212 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),Z4186,Z7760,(R u79 Z657 79)⟩,⟨Z1508,(R Z5084 u86 86),Z1508,Z1508⟩,⟨Z2363,(R (R Z5668 u36 36) u100 100),Z2363,Z2363⟩,⟨Z3210,(R Z6684 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z793 79),Z4390,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1735 u36 36),(R (R Z5206 u84 84) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2542 49),(R (R Z5784 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,Z7127,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,Z7171,(R u1 Z12 1)⟩,⟨(R Z964 u84 84),Z4452,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,(R (R (R Z5258 u36 36) u84 84) u100 100),Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z5810,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3699,(R (R Z7259 u18 18) u82 82),(R u70 Z277 70)⟩,⟨Z1277,Z4600,Z1277,Z1277⟩,⟨Z2083,(R Z5368 u86 86),Z2083,Z2083⟩,⟨(R u113 Z2952 113),Z5984,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3882,Z7663,(R Z510 u106 106)⟩,⟨Z1412,Z4855,Z1412,Z1412⟩,⟨Z2248,(R Z5559 u106 106),Z2248,Z2248⟩,⟨Z3107,Z6448,Z3107,Z3107⟩⟩,⟨⟨Z713,(R Z4252 u84 84),Z7845,Z713⟩,⟨Z1539,Z5146,Z1539,Z1539⟩,⟨(R Z2397 u106 106),Z5723,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3248 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,(R (R Z7192 u18 18) u82 82),(R u65 Z34 65)⟩,⟨Z1063,(R Z4486 u106 106),Z1063,Z1063⟩,⟨Z1919,(R Z5281 u84 84),Z1919,Z1919⟩,⟨(R (R Z2698 u84 84) u100 100),Z5830,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3741,(R (R Z7282 u18 18) u82 82),(R u15 Z320 15)⟩,⟨Z1307,Z4640,Z1307,Z1307⟩,⟨Z2137,(R Z5389 u86 86),Z2137,Z2137⟩,⟨Z2990,Z6139,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z600 76),Z4036,Z7694,(R u76 Z600 76)⟩,⟨Z1456,(R Z4884 u106 106),Z1456,Z1456⟩,⟨Z2328,Z5599,Z2328,Z2328⟩,⟨Z3123,Z6555,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z743 79),(R Z4296 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5166,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2492,(R (R Z5756 u36 36) u100 100),Z2492,Z2492⟩,⟨(R u63 Z3265 63),(R Z6861 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R (R Z7223 u18 18) u82 82),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),Z4522,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u70 Z1957 70),(R Z5308 u84 84),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2774,(R Z5847 u106 106),Z2774,Z2774⟩⟩,⟨⟨(R u70 Z390 70),Z3799,(R Z7341 u118 118),(R u70 Z390 70)⟩,⟨(R Z1338 u82 82),Z4696,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2153,(R Z5415 u86 86),Z2153,Z2153⟩,⟨(R u63 Z3025 63),(R (R Z6188 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z4152 u36 36) u100 100),Z7735,(R u76 Z616 76)⟩,⟨Z1495,(R Z5062 u84 84),Z1495,Z1495⟩,⟨Z2351,(R Z5637 u106 106),Z2351,Z2351⟩,⟨Z3177,Z6656,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z762 15),Z4352,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5189,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),Z7058,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3641,(R (R Z7240 u18 18) u82 82),(R u76 Z172 76)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4565 u36 36) u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5339 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2855,Z5865,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),Z3858,Z7487,(R u65 Z450 65)⟩,⟨Z1383,Z4764,Z1383,Z1383⟩,⟨Z2219,(R (R Z5532 u36 36) u100 100),Z2219,Z2219⟩,⟨Z3085,(R (R Z6218 u18 18) u82 82),Z3085,Z3085⟩⟩,⟨⟨Z669,(R Z4200 u84 84),(R Z7768 u118 118),Z669⟩,⟨Z1512,(R (R Z5105 u36 36) u100 100),Z1512,Z1512⟩,⟨Z2367,Z5679,Z2367,Z2367⟩,⟨Z3219,(R Z6696 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4401,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5222 u84 84),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2547 49),(R (R Z5788 u36 36) u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,Z7132,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R Z7177 u18 18) u82 82),(R u65 Z21 65)⟩,⟨Z969,Z4460,Z969,Z969⟩,⟨Z1892,(R Z5267 u84 84),Z1892,Z1892⟩,⟨Z2645,Z5816,Z2645,Z2645⟩⟩,⟨⟨(R u70 Z288 70),Z3713,(R (R (R Z7263 u18 18) u82 82) u118 118),(R u70 Z288 70)⟩,⟨Z1286,Z4610,Z1286,Z1286⟩,⟨Z2095,(R (R (R Z5373 u36 36) u86 86) u100 100),Z2095,Z2095⟩,⟨(R u113 Z2958 113),Z6007,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4004,(R Z7676 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1423 76),(R (R Z4862 u36 36) u100 100),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5567 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3111,(R Z6488 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R u70 Z717 70),(R Z4264 u86 86),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1548 u86 86),(R (R (R Z5150 u36 36) u100 100) u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5731,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z6761 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R (R Z7197 u18 18) u82 82),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),Z4496,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1924,(R Z5288 u84 84),Z1924,Z1924⟩,⟨(R u49 Z2707 49),Z5834,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3759,(R (R Z7286 u18 18) u82 82),(R u79 Z335 79)⟩,⟨Z1317,(R Z4654 u106 106),Z1317,Z1317⟩,⟨Z2141,(R (R Z5398 u86 86) u106 106),Z2141,Z2141⟩,⟨Z3002,Z6152,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z604 76),(R Z4122 u84 84),Z7708,(R u76 Z604 76)⟩,⟨Z1471,(R Z4888 u106 106),Z1471,Z1471⟩,⟨Z2338,(R (R Z5609 u36 36) u100 100),Z2338,Z2338⟩,⟨(R u63 Z3136 63),Z6580,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4304 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),Z5171,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2502 u104 104),(R (R Z5760 u36 36) u100 100),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3269 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R (R Z7227 u18 18) u82 82),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),Z4534,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1977,(R Z5315 u86 86),Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z5852 u106 106),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z406,Z3813,Z7356,Z406⟩,⟨Z1343,Z4708,Z1343,Z1343⟩,⟨Z2159,(R (R Z5454 u36 36) u100 100),Z2159,Z2159⟩,⟨(R u127 Z3050 127),(R (R Z6195 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4164 u106 106),Z7744,(R u15 Z621 15)⟩,⟨Z1500,(R Z5069 u84 84),Z1500,Z1500⟩,⟨Z2355,(R Z5656 u106 106),Z2355,Z2355⟩,⟨Z3196,(R Z6667 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4370,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5196 u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z5776 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3316,Z7112,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3647,(R (R Z7245 u18 18) u82 82),(R u1 Z213 1)⟩,⟨Z1235,(R (R Z4572 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u40 Z2034 40),(R (R Z5345 u86 86) u106 106),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2881 u24 24),Z5872,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z478,Z3863,Z7629,Z478⟩,⟨Z1392,(R (R (R Z4774 u36 36) u84 84) u100 100),Z1392,Z1392⟩,⟨Z2229,(R (R Z5543 u36 36) u100 100),Z2229,Z2229⟩,⟨Z3091,(R (R Z6223 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z694,(R Z4210 u84 84),Z7804,Z694⟩,⟨Z1516,Z5118,Z1516,Z1516⟩,⟨Z2376,Z5704,Z2376,Z2376⟩,⟨Z3226,(R (R Z6731 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨Z917,Z4412,Z917,Z917⟩,⟨Z1765,(R (R Z5228 u84 84) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2575 113),Z5795,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z7144,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3515,(R (R Z7182 u18 18) u82 82),(R u65 Z25 65)⟩,⟨Z990,Z4468,Z990,Z990⟩,⟨Z1899,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1899,Z1899⟩,⟨(R Z2670 u36 36),(R Z5820 u106 106),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3719,(R (R Z7268 u18 18) u82 82),(R (R u70 Z296 70) u86 86)⟩,⟨Z1291,(R Z4621 u106 106),Z1291,Z1291⟩,⟨Z2121,(R (R (R Z5377 u36 36) u86 86) u100 100),Z2121,Z2121⟩,⟨Z2976,(R Z6023 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4012 u36 36) u100 100),Z7684,(R u79 Z551 79)⟩,⟨(R u76 Z1432 76),(R (R Z4866 u36 36) u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u76 Z2287 76),Z5577,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3115,(R Z6527 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1552 u86 86),(R (R Z5154 u36 36) u100 100),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5739,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),Z6819,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3563,(R (R Z7201 u18 18) u82 82),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1085,Z4504,Z1085,Z1085⟩,⟨Z1929,(R (R Z5294 u84 84) u106 106),Z1929,Z1929⟩,⟨(R u113 Z2743 113),(R Z5838 u106 106),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3764,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u79 Z344 79)⟩,⟨Z1324,(R Z4664 u106 106),Z1324,Z1324⟩,⟨Z2145,(R Z5404 u86 86),Z2145,Z2145⟩,⟨(R Z3012 u106 106),Z6168,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z608 76),Z4132,Z7723,(R u76 Z608 76)⟩,⟨Z1481,Z4897,Z1481,Z1481⟩,⟨Z2342,(R (R Z5614 u36 36) u100 100),Z2342,Z2342⟩,⟨(R u127 Z3153 127),Z6608,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4316,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u88 Z1643 88),(R Z5177 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2515 49),(R (R Z5764 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),(R (R Z7044 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,(R (R Z7232 u18 18) u82 82),(R u65 Z130 65)⟩,⟨Z1174,Z4544,Z1174,Z1174⟩,⟨Z1989,(R Z5325 u86 86),Z1989,Z1989⟩,⟨(R u127 Z2837 127),Z5856,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,Z7412,(R u1 Z426 1)⟩,⟨Z1369,Z4718,Z1369,Z1369⟩,⟨Z2203,(R Z5493 u106 106),Z2203,Z2203⟩,⟨(R u127 Z3061 127),(R (R Z6203 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4176,Z7755,(R u79 Z646 79)⟩,⟨Z1504,(R Z5077 u86 86),Z1504,Z1504⟩,⟨Z2359,(R (R Z5663 u36 36) u100 100),Z2359,Z2359⟩,⟨Z3201,Z6672,Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4382 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1729,(R (R Z5200 u84 84) u86 86),Z1729,Z1729⟩,⟨(R u113 Z2538 113),(R (R Z5780 u36 36) u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z7117,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3665,(R (R Z7249 u18 18) u82 82),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1260,(R (R Z4580 u36 36) u100 100),Z1260,Z1260⟩,⟨(R u40 Z2044 40),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2912,Z5915,Z2912,Z2912⟩⟩,⟨⟨(R Z483 u12 12),Z3873,(R Z7641 u118 118),(R Z483 u12 12)⟩,⟨Z1396,(R Z4796 u86 86),Z1396,Z1396⟩,⟨Z2236,(R (R Z5547 u36 36) u100 100),Z2236,Z2236⟩,⟨Z3095,(R (R (R Z6228 u18 18) u82 82) u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4228 u84 84) u106 106),Z7816,(R u70 Z702 70)⟩,⟨Z1520,(R (R Z5128 u36 36) u100 100),Z1520,Z1520⟩,⟨Z2383,(R (R Z5711 u36 36) u100 100),Z2383,Z2383⟩,⟨(R u63 Z3232 63),Z6747,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z938,Z4426,Z938,Z938⟩,⟨(R Z1789 u36 36),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2598 49),(R Z5799 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,Z7159,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39525 ok39525)
